#!/bin/sh
d=<repo>/work/p209-bk-ek
{ for b in 1 -1 5; do for k in 12 16 20 22 24 26; do $d/split2 $k $b 0 1000000000 0 0; done; done
  for b in 1 -1; do for J in 120 192; do $d/split2 24 $b 0 1000000000 0 0 $J; done; done; } | grep '^k=' > $d/dtab.txt
