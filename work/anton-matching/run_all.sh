#!/bin/bash
# usage: run_all.sh q lg   (greedy-exact families only; HK families via run_hk.sh)
q=$1; lg=$2; F=./fast
$F $q $lg plain | head -1
for nd in "1 1" "100 101" "20 21" "10 11" "4 5" "3 4" "2 3" "1 2" "1 3" "1 4" "1 8" "1 16"; do $F $q $lg drop $nd; done
for r in "1 1" "5 4" "4 3" "3 2" "2 1" "3 1" "4 1" "8 1" "16 1" "64 1"; do $F $q $lg filt $r; done
for M in 600 1500 5000 20000 100000; do $F $q $lg cap $M; done
for m in 3 9 27 5 7 15 4 8 16; do $F $q $lg res 0 $m; done
for m in 3 9 4 8; do $F $q $lg res 1 $m; $F $q $lg res 3 $m; done
