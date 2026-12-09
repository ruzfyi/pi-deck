/*
 * Linux Media Controller - ECE 525 Final Project
 *
 * Monitors audio volumes and media playback using PulseAudio and MPRIS,
 * and talks to the encoder controller (Raspberry Pi) over a USB serial port.
 *
 * Protocol (newline-terminated lines, 115200 baud):
 *
 *   TX (this program -> device), sent once per snapshot:
 *       [1,100],[2,75],[3,N]
 *   RX (device -> this program), one relative change per line:
 *       2,5      encoder 2 turned up by 5
 *       2,-5     encoder 2 turned down by 5
 *
 *   Encoder 1 = master volume.
 *   Encoders 2 and 3 = dynamically assigned application streams.
 *   N = no active audio source on that encoder.
 *
 * Program layout:
 *   1. Configuration, types and global state
 *   2. Small utilities
 *   3. Local display (dashboard / log output)
 *   4. PulseAudio: master volume, application streams, volume changes
 *   5. Encoder assignment and TX packet
 *   6. MPRIS media players
 *   7. USB serial port (VID/PID filter, auto-reconnect)
 *   8. Snapshot (refresh + transmit)
 *   9. Command handling (USB and keyboard)
 *  10. Input reading
 *  11. Startup, main loop, shutdown
 */

#define _DEFAULT_SOURCE

#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

#include <gio/gio.h>
#include <libudev.h>
#include <pulse/pulseaudio.h>


/* ======================================================================
 * 1. Configuration, types and global state
 * ====================================================================== */

#define NUM_APP_ENCODERS      2      /* encoders 2 and 3 */
#define MAX_AUDIO_APPS        128    /* audio streams tracked per snapshot */
#define MAX_MEDIA             32     /* MPRIS players shown on the dashboard */
#define MAX_DISPLAY_APPS      32     /* audio apps shown on the dashboard */
#define MAX_DELTA             100    /* largest accepted volume change */

#define SNAPSHOT_INTERVAL_MS  1000
#define POLL_TIMEOUT_MS       100
#define DBUS_TIMEOUT_MS       500

#define MPRIS_PREFIX          "org.mpris.MediaPlayer2."
#define MPRIS_PATH            "/org/mpris/MediaPlayer2"
#define MPRIS_PLAYER_IFACE    "org.mpris.MediaPlayer2.Player"

#define NO_MEDIA_PREFIX       "MEDIA|None|Unknown|"

/* Auto-detection only accepts this USB device (hex, as udev reports it). */
#define USB_VID               "1117"
#define USB_PID               "0008"
#define USB_RETRY_INTERVAL_MS 3000

/* One audio stream (PulseAudio sink input). */
struct audio_app {
    unsigned id;
    char     name[256];
    int      vol;        /* percent */
    int      active;     /* playing and volume is writable */
};

/* Maps an application encoder to an audio stream ID. */
struct encoder_slot {
    int      assigned;
    unsigned app_id;
};

/* One MPRIS player, for the dashboard. */
struct media_entry {
    char name[256];
    char status[64];
    char title[768];
};

/* Accumulates bytes until a complete newline-delimited line arrives. */
struct line_reader {
    char   line[512];
    size_t used;
    int    dropping;     /* line overflowed; discard until newline */
};

/* PulseAudio */
static pa_mainloop *pa_loop;
static pa_context  *pa_ctx;
static char         default_sink[256];
static pa_cvolume   query_volume;     /* result of the last volume query */
static int          query_found;
static int          op_success;

/* Audio streams and encoder assignments */
static struct audio_app    audio_apps[MAX_AUDIO_APPS];
static unsigned            audio_app_count;
static int                 audio_list_ok;
static int                 master_vol = -1;
static struct encoder_slot encoders[NUM_APP_ENCODERS];
static char                encoder_packet[64] = "[1,N],[2,N],[3,N]";

/* MPRIS */
static GDBusConnection *bus;
static char             primary_player[256];   /* target of PLAY_PAUSE etc. */

/* USB serial */
static int  usb_fd = -1;
static char usb_path_arg[256];   /* explicit device path from argv, if any */
static long long usb_retry_at;   /* earliest time of the next reconnect attempt */

/* Process and terminal state */
static volatile sig_atomic_t running = 1;
static int                   input_open = 1;
static int                   dashboard;
static int                   terminal_changed;
static struct termios        original_terminal;

/* Dashboard contents */
static struct media_entry media[MAX_MEDIA];
static unsigned           media_count;
static char               app_lines[MAX_DISPLAY_APPS][320];
static unsigned           app_line_count;
static char               master_display[32] = "Unknown";
static char               feedback[256] = "Ready";
static char               typing[512];


/* ======================================================================
 * 2. Small utilities
 * ====================================================================== */

/* Signal handler requests a clean exit from the main loop. */
static void on_signal(int sig)
{
    (void)sig;
    running = 0;
}

/* Monotonic time keeps refresh intervals independent of wall-clock changes. */
static long long now_ms(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (long long)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

/* Convert PulseAudio volume units to a percentage. */
static int percent(const pa_cvolume *v)
{
    return (int)(100.0 * pa_cvolume_avg(v) / PA_VOLUME_NORM + 0.5);
}

/* Replace separators and control characters in external text fields. */
static void clean(char *out, size_t size, const char *in)
{
    size_t i = 0;

    if (!in)
        in = "Unknown";

    for (; i + 1 < size && in[i]; i++) {
        unsigned char c = (unsigned char)in[i];
        out[i] = (c == '|' || c < 32 || c == 127) ? ' ' : (char)c;
    }
    out[i] = 0;
}


/* ======================================================================
 * 3. Local display
 * ====================================================================== */

/* Restore normal terminal input and leave the alternate screen. */
static void restore_terminal(void)
{
    if (!terminal_changed)
        return;

    tcsetattr(STDIN_FILENO, TCSANOW, &original_terminal);
    printf("\033[?25h\033[?1049l");
    fflush(stdout);
    terminal_changed = 0;
}

/* Switch to unbuffered, no-echo input on an alternate screen (if a TTY). */
static void setup_terminal(void)
{
    struct termios t;

    if (!isatty(STDIN_FILENO) || !isatty(STDOUT_FILENO))
        return;
    if (tcgetattr(STDIN_FILENO, &original_terminal) != 0)
        return;

    t = original_terminal;
    t.c_lflag &= ~(ICANON | ECHO);
    t.c_cc[VMIN] = 1;
    t.c_cc[VTIME] = 0;
    if (tcsetattr(STDIN_FILENO, TCSANOW, &t) != 0)
        return;

    dashboard = terminal_changed = 1;
    atexit(restore_terminal);
    printf("\033[?1049h");
    fflush(stdout);
}

/* Redraw in place rather than printing a new dashboard every second. */
static void draw_dashboard(void)
{
    if (!dashboard)
        return;

    printf("\033[H\033[2J=== NOW PLAYING ===\n");
    if (!media_count)
        puts("No media detected");
    for (unsigned i = 0; i < media_count; i++) {
        printf("[%s] %s\n%s\n", media[i].status, media[i].name, media[i].title);
        if (i + 1 < media_count)
            putchar('\n');
    }

    printf("\n=== VOLUME ===\nMaster: %s\n", master_display);
    if (!app_line_count)
        puts("No audio applications detected");
    for (unsigned i = 0; i < app_line_count; i++)
        puts(app_lines[i]);

    printf("\n=== USB ===\n%s\n",
           usb_fd >= 0 ? "Connected" : "Not connected (retrying)");
    printf("\n%s\n"
           "USB RX Debug: %s\n"
           "Ctrl+C to stop\n> %s",
           feedback, feedback, typing);
    fflush(stdout);
}

/* Parse "APP|id|name|vol" into a dashboard line. */
static void display_app_line(const char *line)
{
    unsigned id;
    int vol;
    char name[256];

    if (app_line_count < MAX_DISPLAY_APPS &&
        sscanf(line, "APP|%u|%255[^|]|%d", &id, name, &vol) == 3) {
        snprintf(app_lines[app_line_count++], sizeof app_lines[0],
                 "%-30.30s %3d%%  (ID: %u)", name, vol, id);
    }
}

/* Parse "MEDIA|name|status|title" into a dashboard entry. */
static void display_media_line(const char *line)
{
    struct media_entry *m;
    int fields;

    if (media_count >= MAX_MEDIA ||
        !strncmp(line, NO_MEDIA_PREFIX, sizeof NO_MEDIA_PREFIX - 1))
        return;

    m = &media[media_count];
    memset(m, 0, sizeof *m);
    fields = sscanf(line, "MEDIA|%255[^|]|%63[^|]|%767[^\n]",
                    m->name, m->status, m->title);
    if (fields >= 2) {
        if (fields < 3)
            strcpy(m->title, "Unknown");
        media_count++;
    }
}

/* Interpret a protocol record for the dashboard. BEGIN resets each snapshot,
 * END triggers a redraw, anything unrecognized is shown as feedback. */
static void display_line(const char *line)
{
    if (!strcmp(line, "BEGIN")) {
        app_line_count = 0;
        media_count = 0;
        snprintf(master_display, sizeof master_display, "Unknown");
    } else if (!strncmp(line, "MASTER|", 7)) {
        snprintf(master_display, sizeof master_display, "%.20s%%", line + 7);
    } else if (!strncmp(line, "APP|", 4)) {
        display_app_line(line);
    } else if (!strncmp(line, "MEDIA|", 6)) {
        display_media_line(line);
    } else if (!strcmp(line, "END")) {
        draw_dashboard();
    } else {
        snprintf(feedback, sizeof feedback, "%.255s", line);
        draw_dashboard();
    }
}

/* Emit one protocol record locally: to the dashboard if active, else stdout.
 * (USB output is a separate path: see write_usb_packet().) */
static void emit_line(const char *fmt, ...)
{
    char line[2048];
    va_list args;

    va_start(args, fmt);
    vsnprintf(line, sizeof line, fmt, args);
    va_end(args);

    if (dashboard) {
        display_line(line);
    } else {
        // Suppress stdout output when interface is disabled or dashboard is off
    }
}


/* ======================================================================
 * 4. PulseAudio
 * ====================================================================== */

/* Drive the PulseAudio event loop until an asynchronous request finishes. */
static int wait_op(pa_operation *op)
{
    int ok;

    if (!op)
        return 0;

    while (running && pa_operation_get_state(op) == PA_OPERATION_RUNNING) {
        if (!PA_CONTEXT_IS_GOOD(pa_context_get_state(pa_ctx)) ||
            pa_mainloop_iterate(pa_loop, 1, NULL) < 0)
            break;
    }

    ok = pa_operation_get_state(op) == PA_OPERATION_DONE;
    if (!ok)
        pa_operation_cancel(op);
    pa_operation_unref(op);
    return ok;
}

/* Callbacks: default output device and its volume. */
static void server_cb(pa_context *c, const pa_server_info *i, void *data)
{
    (void)c; (void)data;
    if (i && i->default_sink_name)
        snprintf(default_sink, sizeof default_sink, "%s", i->default_sink_name);
}

static void sink_cb(pa_context *c, const pa_sink_info *i, int eol, void *data)
{
    (void)c; (void)data;
    if (!eol && i) {
        query_volume = i->volume;
        query_found = 1;
    }
}

/* Query the default sink rather than assuming a fixed audio device.
 * On success the master volume is left in query_volume. */
static int master_info(void)
{
    default_sink[0] = 0;
    query_found = 0;

    if (!wait_op(pa_context_get_server_info(pa_ctx, server_cb, NULL)) ||
        !default_sink[0])
        return 0;

    return wait_op(pa_context_get_sink_info_by_name(
               pa_ctx, default_sink, sink_cb, NULL)) && query_found;
}

/* Callback: enumerate audio streams, record them and report each locally. */
static void list_cb(pa_context *c, const pa_sink_input_info *i,
                    int eol, void *data)
{
    const char *name;
    char app[256];

    (void)c; (void)data;

    if (eol || !i || !i->has_volume)
        return;

    name = pa_proplist_gets(i->proplist, PA_PROP_APPLICATION_NAME);
    clean(app, sizeof app, name ? name : i->name);

    if (audio_app_count < MAX_AUDIO_APPS) {
        struct audio_app *a = &audio_apps[audio_app_count++];

        a->id = i->index;
        snprintf(a->name, sizeof a->name, "%s", app);
        a->vol = percent(&i->volume);
        a->active = !i->corked && i->volume_writable;
    }

    emit_line("APP|%u|%s|%d", i->index, app, percent(&i->volume));
}

/* Find an audio stream using its PulseAudio ID. */
static struct audio_app *find_audio_app(unsigned id)
{
    for (unsigned i = 0; i < audio_app_count; i++) {
        if (audio_apps[i].id == id)
            return &audio_apps[i];
    }
    return NULL;
}

/* Callbacks: single stream volume query and volume-set completion. */
static void input_cb(pa_context *c, const pa_sink_input_info *i,
                     int eol, void *data)
{
    (void)c; (void)data;
    if (!eol && i && i->has_volume && i->volume_writable) {
        query_volume = i->volume;
        query_found = 1;
    }
}

static void done_cb(pa_context *c, int ok, void *data)
{
    (void)c; (void)data;
    op_success = ok;
}

/* Apply a relative change to query_volume, limited to 0-100 percent. */
static void apply_delta(int delta)
{
    int target = percent(&query_volume) + delta;

    if (target < 0)
        target = 0;
    if (target > 100)
        target = 100;

    pa_cvolume_scale(&query_volume,
                     (pa_volume_t)(target * (double)PA_VOLUME_NORM / 100.0));
}

static int adjust_master(int delta)
{
    if (!master_info())
        return 0;

    apply_delta(delta);
    op_success = 0;
    return wait_op(pa_context_set_sink_volume_by_name(
               pa_ctx, default_sink, &query_volume, done_cb, NULL))
           && op_success;
}

static int adjust_app(unsigned id, int delta)
{
    query_found = 0;
    if (!wait_op(pa_context_get_sink_input_info(pa_ctx, id, input_cb, NULL)) ||
        !query_found)
        return 0;

    apply_delta(delta);
    op_success = 0;
    return wait_op(pa_context_set_sink_input_volume(
               pa_ctx, id, &query_volume, done_cb, NULL))
           && op_success;
}

static void set_volume_percent(int target)
{
    if (target < 0)
        target = 0;
    if (target > 100)
        target = 100;

    pa_cvolume_scale(&query_volume,
                     (pa_volume_t)(target * (double)PA_VOLUME_NORM / 100.0));
}

static int set_master(int vol)
{
    if (!master_info())
        return 0;

    set_volume_percent(vol);
    op_success = 0;
    return wait_op(pa_context_set_sink_volume_by_name(
               pa_ctx, default_sink, &query_volume, done_cb, NULL))
           && op_success;
}

static int set_app(unsigned id, int vol)
{
    query_found = 0;
    if (!wait_op(pa_context_get_sink_input_info(pa_ctx, id, input_cb, NULL)) ||
        !query_found)
        return 0;

    set_volume_percent(vol);
    op_success = 0;
    return wait_op(pa_context_set_sink_input_volume(
               pa_ctx, id, &query_volume, done_cb, NULL))
           && op_success;
}


/* ======================================================================
 * 5. Encoder assignment and TX packet
 * ====================================================================== */

/* Return the active audio stream assigned to an app encoder, or NULL. */
static struct audio_app *encoder_app(int e)
{
    struct audio_app *app;

    if (!audio_list_ok || !encoders[e].assigned)
        return NULL;

    app = find_audio_app(encoders[e].app_id);
    return (app && app->active) ? app : NULL;
}

static int app_is_assigned(unsigned id)
{
    for (int e = 0; e < NUM_APP_ENCODERS; e++) {
        if (encoders[e].assigned && encoders[e].app_id == id)
            return 1;
    }
    return 0;
}

/* Keep assignments stable: drop streams that went away, then hand any
 * unassigned active streams to empty encoders. */
static void update_encoders(void)
{
    for (int e = 0; e < NUM_APP_ENCODERS; e++) {
        if (encoders[e].assigned && !encoder_app(e))
            encoders[e].assigned = 0;
    }

    for (int e = 0; e < NUM_APP_ENCODERS; e++) {
        if (encoders[e].assigned)
            continue;

        for (unsigned i = 0; i < audio_app_count; i++) {
            if (!audio_apps[i].active || app_is_assigned(audio_apps[i].id))
                continue;

            encoders[e].assigned = 1;
            encoders[e].app_id = audio_apps[i].id;
            break;
        }
    }
}

/* Convert a volume to text, using N when unavailable. */
static void format_volume(int vol, char *out, size_t size)
{
    if (vol < 0) {
        snprintf(out, size, "N");
    } else {
        if (vol > 100)
            vol = 100;
        snprintf(out, size, "%d", vol);
    }
}

/* Build the complete three-encoder USB packet. */
static void build_encoder_packet(void)
{
    char values[NUM_APP_ENCODERS + 1][8];

    format_volume(master_vol, values[0], sizeof values[0]);

    for (int e = 0; e < NUM_APP_ENCODERS; e++) {
        struct audio_app *app = encoder_app(e);
        format_volume(app ? app->vol : -1, values[e + 1], sizeof values[0]);
    }

    snprintf(encoder_packet, sizeof encoder_packet,
             "[1,%s],[2,%s],[3,%s]", values[0], values[1], values[2]);
}


/* ======================================================================
 * 6. MPRIS media players
 * ====================================================================== */

/* Send a synchronous D-Bus request with a bounded timeout. */
static GVariant *dbus_call(const char *dest, const char *path,
                           const char *iface, const char *method,
                           GVariant *args, const GVariantType *type)
{
    if (!bus)
        return NULL;

    return g_dbus_connection_call_sync(bus, dest, path, iface, method, args,
                                       type, G_DBUS_CALL_FLAGS_NONE,
                                       DBUS_TIMEOUT_MS, NULL, NULL);
}

/* Read one player's name, status and title. Returns 0 if it didn't answer. */
static int query_player(const char *service, struct media_entry *m,
                        int *is_playing)
{
    GVariant *reply, *props, *meta;
    const char *status = "Unknown", *title = "Unknown";

    reply = dbus_call(service, MPRIS_PATH, "org.freedesktop.DBus.Properties",
                      "GetAll", g_variant_new("(s)", MPRIS_PLAYER_IFACE),
                      G_VARIANT_TYPE("(a{sv})"));
    if (!reply)
        return 0;

    props = g_variant_get_child_value(reply, 0);
    g_variant_lookup(props, "PlaybackStatus", "&s", &status);
    meta = g_variant_lookup_value(props, "Metadata", G_VARIANT_TYPE("a{sv}"));
    if (meta)
        g_variant_lookup(meta, "xesam:title", "&s", &title);

    clean(m->name, sizeof m->name, service + strlen(MPRIS_PREFIX));
    clean(m->status, sizeof m->status, status);
    clean(m->title, sizeof m->title, title);
    *is_playing = !strcmp(status, "Playing");

    if (!strncmp(m->name, "firefox", 7))
        snprintf(m->name, sizeof m->name, "Firefox");
    else if (!strcmp(m->name, "spotify"))
        snprintf(m->name, sizeof m->name, "Spotify");

    if (meta)
        g_variant_unref(meta);
    g_variant_unref(props);
    g_variant_unref(reply);
    return 1;
}

/* Discover MPRIS services. On the dashboard every player is listed; the
 * "primary" player (first one playing, else first found) is the target of
 * PLAY_PAUSE/NEXT/PREVIOUS and the only one logged in non-dashboard mode. */
static void media_info(void)
{
    GVariant *names;
    GVariantIter *it;
    const char *service;
    struct media_entry best = { "", "", "" };
    int have_best = 0, best_playing = 0;

    primary_player[0] = 0;

    names = dbus_call("org.freedesktop.DBus", "/org/freedesktop/DBus",
                      "org.freedesktop.DBus", "ListNames", NULL,
                      G_VARIANT_TYPE("(as)"));
    if (!names)
        return;

    g_variant_get(names, "(as)", &it);
    while (g_variant_iter_next(it, "&s", &service)) {
        struct media_entry m;
        int playing;

        if (!g_str_has_prefix(service, MPRIS_PREFIX))
            continue;
        if (!query_player(service, &m, &playing))
            continue;

        if (dashboard)
            emit_line("MEDIA|%s|%s|%s", m.name, m.status, m.title);

        if (!have_best || (playing && !best_playing)) {
            snprintf(primary_player, sizeof primary_player, "%s", service);
            best = m;
            best_playing = playing;
            have_best = 1;
        }
    }
    g_variant_iter_free(it);
    g_variant_unref(names);

    if (have_best && !dashboard)
        emit_line("MEDIA|%s|%s|%s", best.name, best.status, best.title);
}

/* Call a Player method (PlayPause, Next, Previous) on the primary player. */
static void playback_control(const char *method)
{
    GVariant *reply;

    if (!primary_player[0]) {
        emit_line("ERROR|NO_PLAYER");
        return;
    }

    reply = dbus_call(primary_player, MPRIS_PATH, MPRIS_PLAYER_IFACE,
                      method, NULL, NULL);
    emit_line(reply ? "OK|%s" : "ERROR|%s", method);
    if (reply)
        g_variant_unref(reply);
}


/* ======================================================================
 * 7. USB serial port
 * ====================================================================== */

/* Close the port and note why; the program keeps running in local mode. */
static void usb_disconnect(const char *reason)
{
    if (usb_fd >= 0) {
        close(usb_fd);
        usb_fd = -1;
    }
    usb_retry_at = now_ms() + USB_RETRY_INTERVAL_MS;
    snprintf(feedback, sizeof feedback, "%s", reason);
    if (!dashboard)
        fprintf(stderr, "%s\n", reason);
}

/* Open an existing serial interface in raw, nonblocking mode at 115200 baud. */
static int open_usb(const char *path)
{
    struct termios t;
    int fd = open(path, O_RDWR | O_NOCTTY | O_NONBLOCK);

    if (fd < 0)
        return -1;
    if (tcgetattr(fd, &t) < 0) {
        close(fd);
        return -1;
    }

    cfmakeraw(&t);
    cfsetispeed(&t, B115200);
    cfsetospeed(&t, B115200);
    t.c_cflag |= CLOCAL | CREAD;
    t.c_cflag &= ~CRTSCTS;

    if (tcsetattr(fd, TCSANOW, &t) < 0) {
        close(fd);
        return -1;
    }
    tcflush(fd, TCIOFLUSH);     /* drop stale bytes from before we opened it */
    return fd;
}

/* Find the tty node of the USB serial device whose VID/PID match
 * USB_VID/USB_PID. Other USB serial devices are ignored. With 'verbose'
 * (startup) every USB serial device seen is listed on stderr; retries stay
 * quiet so they don't spam the log or corrupt the dashboard. */
static int find_usb_device(char *path, size_t size, int verbose)
{
    struct udev *udev;
    struct udev_enumerate *scan;
    struct udev_list_entry *entry;
    int matched = 0;

    udev = udev_new();
    if (!udev)
        return 0;

    scan = udev_enumerate_new(udev);
    if (!scan) {
        udev_unref(udev);
        return 0;
    }

    udev_enumerate_add_match_subsystem(scan, "tty");
    udev_enumerate_scan_devices(scan);

    udev_list_entry_foreach(entry, udev_enumerate_get_list_entry(scan)) {
        struct udev_device *dev, *parent;
        const char *vid, *pid, *node;

        dev = udev_device_new_from_syspath(udev,
                                           udev_list_entry_get_name(entry));
        if (!dev)
            continue;

        parent = udev_device_get_parent_with_subsystem_devtype(
                     dev, "usb", "usb_device");
        if (parent) {
            vid  = udev_device_get_sysattr_value(parent, "idVendor");
            pid  = udev_device_get_sysattr_value(parent, "idProduct");
            node = udev_device_get_devnode(dev);

            if (vid && pid && node) {
                int is_ours = !strcasecmp(vid, USB_VID) &&
                              !strcasecmp(pid, USB_PID);

                if (verbose)
                    fprintf(stderr, "USB serial device: %s (VID %s, PID %s)%s\n",
                            node, vid, pid, is_ours ? " <- match" : "");
                if (is_ours && !matched && strlen(node) < size) {
                    snprintf(path, size, "%s", node);
                    matched = 1;
                }
            }
        }
        udev_device_unref(dev);
    }

    udev_enumerate_unref(scan);
    udev_unref(udev);
    return matched;
}

/* Try to (re)connect to the controller: the path given on the command line
 * if there was one, else the VID/PID match. Returns 1 if connected. */
static int usb_connect(int verbose)
{
    char path[256] = "";

    if (usb_path_arg[0])
        snprintf(path, sizeof path, "%s", usb_path_arg);
    else if (!find_usb_device(path, sizeof path, verbose)) {
        if (verbose)
            fprintf(stderr, "No USB device %s:%s found; will keep looking\n",
                    USB_VID, USB_PID);
        return 0;
    }

    usb_fd = open_usb(path);
    if (usb_fd < 0) {
        if (verbose)
            perror("USB open (will keep retrying)");
        return 0;
    }

    snprintf(feedback, sizeof feedback, "USB connected: %s", path);
    if (!dashboard)
        fprintf(stderr, "%s\n", feedback);
    return 1;
}

/* Send one packet (plus newline) to the device. A device that disconnects
 * or stops accepting data for 200 ms is dropped. */
static void write_usb_packet(const char *packet)
{
    char line[128];
    int length;
    size_t len, sent = 0;

    if (usb_fd < 0)
        return;

    length = snprintf(line, sizeof line, "%s\n", packet);
    if (length < 0 || (size_t)length >= sizeof line)
        return;
    len = (size_t)length;

    while (sent < len && running) {
        ssize_t n = write(usb_fd, line + sent, len - sent);

        if (n > 0) {
            sent += (size_t)n;
            continue;
        }
        if (n < 0 && errno == EINTR)
            continue;
        if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
            struct pollfd p = { usb_fd, POLLOUT, 0 };

            if (poll(&p, 1, 200) > 0 && (p.revents & POLLOUT))
                continue;
        }

        usb_disconnect("USB disconnected or write timed out");
        return;
    }
}


/* ======================================================================
 * 8. Snapshot: refresh audio/media state, transmit to the device
 * ====================================================================== */

static void snapshot(void)
{
    audio_app_count = 0;
    audio_list_ok = 0;
    master_vol = -1;

    emit_line("BEGIN");

    if (master_info()) {
        master_vol = percent(&query_volume);
        emit_line("MASTER|%d", master_vol);
    }

    audio_list_ok = wait_op(
        pa_context_get_sink_input_info_list(pa_ctx, list_cb, NULL));
    if (audio_list_ok)
        update_encoders();

    build_encoder_packet();
    write_usb_packet(encoder_packet);

    media_info();
    if (!primary_player[0])
        emit_line(NO_MEDIA_PREFIX "No media detected");

    emit_line("END");
}


/* ======================================================================
 * 9. Command handling (shared by USB and keyboard)
 * ====================================================================== */

static void report_app_volume(unsigned id, int delta)
{
    emit_line(adjust_app(id, delta) ? "OK|VOL" : "ERROR|VOL");
}

/* Encoder 1 = master; 2 and 3 = whatever stream they are assigned to. */
static void handle_encoder(unsigned id, int delta)
{
    struct audio_app *app;

    if (id == 1) {
        emit_line(adjust_master(delta) ? "OK|MASTER" : "ERROR|MASTER");
        return;
    }

    app = encoder_app((int)id - 2);
    if (!app) {
        emit_line("ERROR|ENCODER_UNASSIGNED");
        return;
    }
    report_app_volume(app->id, delta);
}

static int delta_ok(int delta)
{
    return delta >= -MAX_DELTA && delta <= MAX_DELTA;
}

static void set_encoder_volume(unsigned id, int vol)
{
    if (vol < 0 || vol > 100)
        return;

    if (id == 1) {
        if (master_vol != vol) {
            if (set_master(vol)) {
                master_vol = vol;
                snprintf(master_display, sizeof master_display, "%d%%", master_vol);
                draw_dashboard();
            }
        }
    } else if (id >= 2 && id <= NUM_APP_ENCODERS + 1) {
        struct audio_app *app = encoder_app((int)id - 2);
        if (app && app->vol != vol) {
            if (set_app(app->id, vol)) {
                app->vol = vol;
                for (unsigned i = 0; i < app_line_count; i++) {
                    if (strstr(app_lines[i], app->name)) {
                        snprintf(app_lines[i], sizeof app_lines[0],
                                 "%-30.30s %3d%%  (ID: %u)", app->name, vol, app->id);
                        break;
                    }
                }
                draw_dashboard();
            }
        }
    }
}

static void handle_device_packet(const char *line)
{
    const char *p = line;
    while (*p) {
        if (*p == '[') {
            p++;
            unsigned slot = 0;
            while (*p >= '0' && *p <= '9') {
                slot = slot * 10 + (*p - '0');
                p++;
            }
            if (*p == ',') {
                p++;
                if (*p == 'N' || *p == 'n') {
                    p++;
                } else {
                    int vol = 0;
                    int neg = 0;
                    if (*p == '-') {
                        neg = 1;
                        p++;
                    }
                    while (*p >= '0' && *p <= '9') {
                        vol = vol * 10 + (*p - '0');
                        p++;
                    }
                    if (neg) vol = -vol;

                    if (vol >= 0 && vol <= 100 && slot >= 1 && slot <= NUM_APP_ENCODERS + 1) {
                        set_encoder_volume(slot, vol);
                    }
                }
            }
        } else {
            p++;
        }
    }
}

/* Accepted lines:
 *   [1,<vol>],[2,<vol>],[3,<vol>] from the USB device (absolute volumes or 'N')
 *   <encoder>,<delta>             from the USB device, e.g. "2,-5"
 *   MASTER|<delta>                keyboard
 *   VOL|<id>|<delta>      keyboard (id as shown on the dashboard)
 *   PLAY_PAUSE | NEXT | PREVIOUS | LIST | QUIT
 */
static void command(const char *line)
{
    unsigned id;
    int delta, used = 0;

    if (line[0] == '[') {
        handle_device_packet(line);
        return;
    }

    if (sscanf(line, "%u,%d%n", &id, &delta, &used) == 2 && !line[used]) {
        if (id >= 1 && id <= NUM_APP_ENCODERS + 1 && delta_ok(delta))
            handle_encoder(id, delta);
        else
            emit_line("ERROR|BAD_ENCODER_COMMAND");
    } else if (sscanf(line, "MASTER|%d%n", &delta, &used) == 1 && !line[used]) {
        if (delta_ok(delta))
            handle_encoder(1, delta);
        else
            emit_line("ERROR|BAD_DELTA");
    } else if (sscanf(line, "VOL|%u|%d%n", &id, &delta, &used) == 2 && !line[used]) {
        struct audio_app *app = audio_list_ok ? find_audio_app(id) : NULL;

        if (!delta_ok(delta))
            emit_line("ERROR|BAD_DELTA");
        else if (!app || !app->active)
            emit_line("ERROR|NO_SUCH_APP");
        else
            report_app_volume(id, delta);
    } else if (!strcmp(line, "PLAY_PAUSE")) {
        playback_control("PlayPause");
    } else if (!strcmp(line, "NEXT")) {
        playback_control("Next");
    } else if (!strcmp(line, "PREVIOUS")) {
        playback_control("Previous");
    } else if (!strcmp(line, "LIST")) {
        snapshot();
    } else if (!strcmp(line, "QUIT")) {
        running = 0;
    } else {
        emit_line("ERROR|UNKNOWN_COMMAND");
    }
}


/* ======================================================================
 * 10. Input reading (keyboard and USB share the same line reader)
 * ====================================================================== */

static void show_typing(const struct line_reader *r)
{
    snprintf(typing, sizeof typing, "%s", r->line);
    draw_dashboard();
}

/* Feed one byte to a reader. With 'editing' (dashboard keyboard) the line
 * is echoed on the prompt, backspace works and control characters are
 * ignored. */
static void reader_feed(struct line_reader *r, char c, int editing)
{
    if (c == '\r')
        return;

    if (c == '\n') {
        if (!r->dropping && r->used) {
            r->line[r->used] = 0;
            command(r->line);
        }
        r->used = 0;
        r->dropping = 0;
        if (editing) {
            typing[0] = 0;
            draw_dashboard();
        }
        return;
    }

    if (editing && (c == 127 || c == 8)) {
        if (r->used)
            r->used--;
        r->dropping = 0;
        r->line[r->used] = 0;
        show_typing(r);
        return;
    }

    if (r->dropping || (editing && (unsigned char)c < 32))
        return;

    if (r->used + 1 < sizeof r->line)
        r->line[r->used++] = c;
    else
        r->dropping = 1;

    if (editing) {
        r->line[r->used] = 0;
        show_typing(r);
    }
}

static void receive(int fd, struct line_reader *r)
{
    char buf[256];
    ssize_t n = read(fd, buf, sizeof buf);
    int editing;

    if (n <= 0) {
        if (n < 0 && (errno == EAGAIN || errno == EINTR ||
                      errno == EWOULDBLOCK))
            return;
        if (fd == usb_fd)
            usb_disconnect("USB disconnected");
        else
            input_open = 0;
        return;
    }

    if (fd == usb_fd) {
        // Null-terminate received chunk to print it safely as a debug string
        char dbg_buf[256];
        size_t copy_len = (n < (ssize_t)sizeof(dbg_buf) - 1) ? (size_t)n : sizeof(dbg_buf) - 1;
        memcpy(dbg_buf, buf, copy_len);
        dbg_buf[copy_len] = '\0';
        
        // Strip trailing newlines/returns for clean feedback display
        for (int i = strlen(dbg_buf) - 1; i >= 0; i--) {
            if (dbg_buf[i] == '\r' || dbg_buf[i] == '\n') {
                dbg_buf[i] = '\0';
            } else {
                break;
            }
        }
        snprintf(feedback, sizeof feedback, "RX: %s", dbg_buf);
        draw_dashboard();
    }

    editing = dashboard && fd == STDIN_FILENO;
    for (ssize_t i = 0; i < n; i++)
        reader_feed(r, buf[i], editing);
}


/* ======================================================================
 * 11. Startup, main loop, shutdown
 * ====================================================================== */

static void install_signal_handlers(void)
{
    struct sigaction sa;

    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_signal;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGINT, &sa, NULL);
    sigaction(SIGTERM, &sa, NULL);
}

/* Connect to PulseAudio (or PipeWire's pulse server) and wait until ready. */
static int connect_audio(void)
{
    pa_loop = pa_mainloop_new();
    if (!pa_loop)
        return 0;

    pa_ctx = pa_context_new(pa_mainloop_get_api(pa_loop),
                            "Linux Media Controller");
    if (!pa_ctx || pa_context_connect(pa_ctx, NULL, PA_CONTEXT_NOFLAGS, NULL) < 0)
        return 0;

    while (running && pa_context_get_state(pa_ctx) != PA_CONTEXT_READY) {
        if (!PA_CONTEXT_IS_GOOD(pa_context_get_state(pa_ctx)) ||
            pa_mainloop_iterate(pa_loop, 1, NULL) < 0)
            return 0;
    }
    return running;
}

/* Remember an explicit device path (argv[1]) and make the first attempt.
 * Failure is not fatal: run() keeps retrying while in local mode. */
static void setup_usb(const char *path_arg)
{
    if (path_arg)
        snprintf(usb_path_arg, sizeof usb_path_arg, "%s", path_arg);
    usb_connect(1);
}

/* Snapshot once a second; in between, wait for keyboard/USB input. */
static void run(void)
{
    struct line_reader keyboard = { 0 }, serial = { 0 };
    long long next_snapshot = 0;

    while (running && PA_CONTEXT_IS_GOOD(pa_context_get_state(pa_ctx))) {
        struct pollfd fds[2];

        /* Device unplugged or never found: look for it again. */
        if (usb_fd < 0 && now_ms() >= usb_retry_at) {
            usb_retry_at = now_ms() + USB_RETRY_INTERVAL_MS;
            if (usb_connect(0)) {
                memset(&serial, 0, sizeof serial);  /* drop any partial line */
                next_snapshot = 0;                  /* send current state now */
            }
        }

        if (now_ms() >= next_snapshot) {
            snapshot();
            next_snapshot = now_ms() + SNAPSHOT_INTERVAL_MS;
        }

        fds[0] = (struct pollfd){ input_open ? STDIN_FILENO : -1, POLLIN, 0 };
        fds[1] = (struct pollfd){ usb_fd, POLLIN, 0 };

        if (poll(fds, 2, POLL_TIMEOUT_MS) > 0) {
            if (fds[0].revents & (POLLIN | POLLHUP | POLLERR))
                receive(STDIN_FILENO, &keyboard);
            if (usb_fd >= 0 &&
                (fds[1].revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL)))
                receive(usb_fd, &serial);
        }

        pa_mainloop_iterate(pa_loop, 0, NULL);
    }
}

static void shutdown_all(void)
{
    restore_terminal();

    if (usb_fd >= 0) {
        close(usb_fd);
        usb_fd = -1;
    }
    if (bus)
        g_object_unref(bus);
    if (pa_ctx) {
        if (PA_CONTEXT_IS_GOOD(pa_context_get_state(pa_ctx)))
            pa_context_disconnect(pa_ctx);
        pa_context_unref(pa_ctx);
    }
    if (pa_loop)
        pa_mainloop_free(pa_loop);
}

int main(int argc, char **argv)
{
    int status = 1;
    int no_interface = 0;
    const char *usb_path = NULL;

    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--no-interface") || !strcmp(argv[i], "-n")) {
            no_interface = 1;
        } else if (!usb_path) {
            usb_path = argv[i];
        }
    }

    install_signal_handlers();

    if (!connect_audio()) {
        if (running)
            fprintf(stderr, "Cannot connect to PulseAudio/PipeWire\n");
        goto done;
    }

    bus = g_bus_get_sync(G_BUS_TYPE_SESSION, NULL, NULL);
    if (!bus)
        fprintf(stderr, "No session D-Bus; media metadata unavailable\n");

    setup_usb(usb_path);
    if (!no_interface) {
        setup_terminal();
    } else {
        printf("started\n");
        fflush(stdout);
    }

    if (!dashboard && !no_interface)
        fprintf(stderr, "Commands: LIST, VOL|id|delta, MASTER|delta, "
                        "PLAY_PAUSE, NEXT, PREVIOUS, QUIT\n");

    run();

    /* Loop ended: either a requested exit, or the audio server went away. */
    if (running)
        fprintf(stderr, "Lost connection to the audio server\n");
    else
        status = 0;

done:
    shutdown_all();
    return status;
}
