#!/bin/sh
# Pandoro307: C_k / merger / block tables, 3x+1, 3x-1, 3x+1091 at U=17
cd "$(dirname "$0")"
for k in 26 30 34; do for c in 1 -1 1091; do python3 -I ctab.py --c $c --k $k --U 17 --sample 1048576; done; done
python3 -I ctab.py --c 1091 --k 30 --U 17 --sample 4194304 --seed 3071091
