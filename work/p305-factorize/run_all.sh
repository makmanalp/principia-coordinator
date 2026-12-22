#!/bin/sh
# usage: run_all.sh <c-list> <outfile>   (scaled U=10, k=24..44, sample 2^20, default seeds 1000k + c mod 1000)
OUT=$2
for c in $1; do for k in $(seq 24 44); do
  python3 -I "$(dirname "$0")/tables.py" --c $c --k $k --U 10 --sample 1048576 >> $OUT
done; done
