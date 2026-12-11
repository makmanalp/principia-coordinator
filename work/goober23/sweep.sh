#!/bin/sh
# usage: sweep.sh J  -> b92_J.log
J=$1
perl -e 'alarm 280; exec @ARGV' ./bfs3b 90 24 34 12000000 240 598616 12 5387516 14 472978 419904 3 $J > b92_$J.log 2>/dev/null
if grep -q FOUND b92_$J.log; then python3 -I mk.py b92_$J.log 472978 419904 3 1 > r92_$J.txt 2>&1; echo "$J $(head -1 r92_$J.txt) clocks $(grep -o 'clocks=[0-9]*' r92_$J.txt | cut -d= -f2 | sort -n | tr '\n' ' ')" >> sweep.out; else echo "$J no path ($(head -1 b92_$J.log))" >> sweep.out; fi
