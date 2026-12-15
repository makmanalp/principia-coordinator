#!/bin/sh
# usage: shot.sh <html file> <out.png> <profile dir> [height]; headless Chrome often never exits, so kill our own pid once the file exists
"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome" --headless=new --user-data-dir="$3" --window-size=1100,${4:-8600} --virtual-time-budget=3000 --hide-scrollbars --screenshot="$2" "file://$1" >/dev/null 2>&1 &
pid=$!; i=0
while [ $i -lt 60 ]; do [ -s "$2" ] && break; sleep 1; i=$((i+1)); done
sleep 1; kill $pid 2>/dev/null; wait $pid 2>/dev/null; ls -la "$2" | awk '{print $5, $9}'
