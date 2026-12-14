#!/bin/sh
# census runs (exact integers). args of shift: d m e0 p0 S j H band [stop minima]
cd "$(dirname "$0")"
for j in 32 36 40; do ./shift 1 5 3 10021 13122 $j 64 0 > out_d1_m5_j$j.txt; done
for j in 32 36 40; do ./shift -1 17 2 3101 13122 $j 64 0 > out_dm1_m17_j$j.txt; done
for j in 32 36 40; do ./shift -1 5 6 3101 13122 $j 64 0 17 > out_dm1_m5_j$j.txt; done
for j in 32 36 40; do ./shift 5 19 1 10021 13122 $j 64 0 23 187 347 > out_d5_m19_S13122_j$j.txt; done
for j in 32 36 40; do ./shift 5 19 1 10021 65610 $j 64 0 23 187 347 > out_d5_m19_S65610_j$j.txt; done
