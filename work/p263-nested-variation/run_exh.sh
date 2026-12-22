#!/bin/sh
# Exhaustive profiles (all x in the octave), worlds c p5 e20 m. QNV = compiled qnv.c.
QNV=${QNV:-<scratch>/P263/qnv}
cd "$(dirname "$0")"
for k in 16 20 24 28 30; do for w in c p5 e20 m; do
  $QNV $w $k 16 0 1 > out/exh_${w}_k$k.txt
done; done
python3 -I qref.py cp 20 > out/ref_cp_N20.txt
