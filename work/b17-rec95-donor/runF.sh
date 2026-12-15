#!/bin/sh
# runF.sh R F OUTDIR : FAM 1 (D = 82 mod 288) whole-line searches, both orientations, price bound D1 < 2^F S1.  Pandoro107.
P=${P:-./pair95}; R=$1; F=$2; O=$3
if [ "$R" = 0 ]; then X=13091596224496118; else X=46445959623829256; fi
for M in 0 1; do $P $M 0 129 $F $X 35 44 4 31 12 0 1 > $O/rawF${F}_r${R}_m${M}.txt 2> $O/logF${F}_r${R}_m${M}.txt; done
