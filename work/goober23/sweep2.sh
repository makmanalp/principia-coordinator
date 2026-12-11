#!/bin/sh
# usage: sweep2.sh J EMAX ESTORE NMAX
J=$1
perl -e 'alarm 400; exec @ARGV' ./bfs3b 95 $2 $3 $4 360 598616 12 5387516 14 472978 419904 3 $J > c92_$J.log 2>/dev/null
if grep -q FOUND c92_$J.log; then python3 -I mk.py c92_$J.log 472978 419904 3 1 > r92_$J.txt 2>&1; echo "$J $2 $3 $(head -1 r92_$J.txt) clocks $(grep -o 'clocks=[0-9]*' r92_$J.txt | cut -d= -f2 | sort -n | tr '\n' ' ')" >> sweep2.out; else echo "$J $2 $3 no path ($(head -1 c92_$J.log))" >> sweep2.out; fi
