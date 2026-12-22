#!/bin/sh
# Pandoro307: transported pair (n, 3n+2c) for c = -1, 1091 (c = 1 coincides with the shape pair)
cd "$(dirname "$0")"
for k in 26 30 34; do for c in -1 1091; do python3 -I ctab.py --c $c --k $k --U 17 --sample 1048576 --pair transport; done; done
python3 -I ctab.py --c 1091 --k 30 --U 17 --sample 4194304 --seed 3071091 --pair transport
