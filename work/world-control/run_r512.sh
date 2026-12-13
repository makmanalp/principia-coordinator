#!/bin/sh
# usage: run_r512.sh DOWNLOAD_DIR OUTDIR   (data dir with the four r512 packages; our script only)
D=$1; O=$2; mkdir -p $O
W=$(dirname "$0")/world_replay.py
for p in lean-2147063d1c54 lean-9e4f7177dc4f; do for r in BA BAplus; do
  n=${p#lean-}_$r
  python3 -I $W $D/$p/$r 1 300 --json $O/${n}_d1.json
  python3 -I $W $D/$p/$r -1 4000 --json $O/${n}_dm1.json
  for d in 5 7 11 13 17; do python3 -I $W $D/$p/$r $d 4000 --json $O/${n}_d$d.json; done
  python3 -I $W $D/$p/$r 5 40 --neg --json $O/${n}_d5neg.json
done; done
