#!/bin/sh
# Pandoro212: run replay in three worlds plus the cross-sheet 3x+5 control pair
cd "$(dirname "$0")"
for k in 14 16 18 20 22 24 26 28; do
  ./phase212 1 2 2 $k > out_p1_$k.txt
  ./phase212 -1 1 -2 $k > out_m1_$k.txt
  ./phase212 5 1 10 $k > out_p5_$k.txt
  [ $k -le 24 ] && ./phase212 5 4 -2 $k > out_x5_$k.txt
done
echo done
