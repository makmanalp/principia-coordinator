#!/bin/bash
# Cross-check phc.c against phc_ref.py on N=20000, s=0..6
cd "$(dirname "$0")" && cc -O2 -o phc phc.c
for w in "3 1" "3 -1" "3 5" "3 7" "3 11" "3 13" "3 -5" "3 -7" "3 -11" "3 -13" "5 1"; do
  set -- $w; q=3; cap=100000; if [ $1 = 5 ]; then q=5; cap=3000; fi
  a=$(python3 -I phc_ref.py $1 $2 $q 1 1 20000 6 $cap)
  b=$(./phc $1 $2 $q 1 1 20000 6 8388608 $cap | grep '^s=' | sed -E 's/^(s=[0-9]+).*up: str ([0-9]+) res ([0-9]+).*down: str ([0-9]+) res ([0-9]+).*/\1 up str \2 res \3 down str \4 res \5/')
  if [ -n "$a" ] && [ "$a" = "$b" ]; then echo "${1}x${2}: MATCH ($(echo "$a" | head -1))"; else echo "${1}x${2}: DIFF"; fi
done
