#!/bin/sh
# run95.sh R OUTDIR : the four whole-line searches on the line k = 3w+R (R = 0 or 2).  Pandoro107.
# FAM 1 (D = 82 mod 288): clock bound 129;  FAM 0 (every caller): clock bound 132.  F = 65: D1 < 2^65 S1.
P=${P:-./pair95}; R=$1; O=$2
if [ "$R" = 0 ]; then X=13091596224496118; else X=46445959623829256; fi
for FM in 1 0; do for M in 0 1; do
  K=129; [ $FM = 0 ] && K=132
  $P $M 0 $K 65 $X 35 44 4 31 12 0 $FM > $O/raw_r${R}_m${M}_f${FM}.txt 2> $O/log_r${R}_m${M}_f${FM}.txt
done; done
