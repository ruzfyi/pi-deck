CC = gcc
CFLAGS = -std=c11 -O2 -Wall -Wextra
PKGS = libpulse gio-2.0 libudev
media_monitor_linux: media_monitor_linux.c
	$(CC) $(CFLAGS) $(shell pkg-config --cflags $(PKGS)) $< -o $@ $(shell pkg-config --libs $(PKGS))
clean:
	rm -f media_monitor_linux
.PHONY: clean
