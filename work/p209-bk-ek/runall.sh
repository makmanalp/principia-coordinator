#!/bin/sh
d=<repo>/work/p209-bk-ek
for b in 1 -1 5; do for k in 12 14 16 18 20 21 22 23 24 25 26; do $d/split $k $b 0 1000000000 0 1; done; done > $d/main.txt
