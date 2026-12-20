#!/bin/sh
# four-lists and pair baselines, three worlds (Pandoro207)
cd "$(dirname "$0")"
J=32768; N=4000
for spec in "1 3 0,1,2,7 4" "-1 3 0,3,5,6 4" "1 3 0,3,5,6 3" "-1 3 0,3,5,6 3" "1 3 0,5 2" "-1 3 0,5 2" "1 3 0,1,2,7 3" "1 3 0,1,2,7 2"; do
  set -- $spec
  python3 -I survive.py pop $1 $2 $3 $4 $J $N 207
done
