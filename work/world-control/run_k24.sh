#!/bin/sh
# usage: run_k24.sh WHOLE_RAY_DIR OUTDIR   (k24-gate-ray/whole_ray, read as data; our scripts only)
D=$1; O=$2; mkdir -p $O
W=$(dirname "$0")/world_reclose.py
for dn in "1 30" "-1 150" "5 150" "13 60"; do set -- $dn
  python3 -I $W $D/leaves_rd.txt.gz $D/used_helpers.tsv 2366899515154 7044820107264 0 0 $1 $2 --label k24_whole --json $O/k24_whole_d$1.json; done
