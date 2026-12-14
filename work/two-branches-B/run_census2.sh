#!/bin/sh
# world 3x+5, persistent m=23 (cycle 23,37,58,29,46), entrances b=29 (e=2), c=121 (e=4); stride 13122 (shifts not all fusing) and 65610 (all fuse)
cd "$(dirname "$0")"
for j in 32 36 40; do ./shift2 5 23 2 10021 13122 $j 64 0 187 347 > out_d5_m23_S13122_j$j.txt; done
for j in 32 36 40 42; do ./shift2 5 23 2 10021 65610 $j 64 0 187 347 > out_d5_m23_S65610_j$j.txt; done
