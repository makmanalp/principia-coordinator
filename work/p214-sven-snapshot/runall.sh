#!/bin/bash
# Pandoro214: snapshot vs repeat test, k = 8..28 (30 for 3x+1, 3x-1), five worlds.
cd "$(dirname "$0")"
out=<scratch>/p214_all.txt
: > $out
for k in 8 10 12 14 16 18 20 22 24 26 28; do
  for a in "1 0" "-1 0" "5 0" "1 7" "1 5"; do ./snap $k $a >> $out; done
done
for a in "1 0" "-1 0" "1 7"; do ./snap 30 $a >> $out; done
cp $out all.txt
