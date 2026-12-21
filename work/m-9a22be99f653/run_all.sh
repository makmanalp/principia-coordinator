#!/bin/sh
# Regenerates out/counts.txt (first test).  Stdlib CPython; each process well under 1 GB.
cd "$(dirname "$0")"
for S in band8 const14 const10 band24 short8; do
  python3 -I count.py tm $S 12 1
  python3 -I count.py tm $S 12 2
done
for S in band8 const14 const10 short8; do python3 -I count.py dfs $S 4; done
python3 -I count.py dfs band24 3
for S in band8 const14 band24; do python3 -I count.py sample $S 12 1 300 1; done
