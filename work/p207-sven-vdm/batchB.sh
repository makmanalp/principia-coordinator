#!/bin/sh
# 3x+5 controls, second seeds, and B-uniformity triples (Pandoro207)
cd "$(dirname "$0")"
J=32768; N=4000
for spec in "5 3 0,3,5,6 4" "5 3 0,3,5,6 3" "5 3 0,3,5,6 2" "5 3 0,1,2,7 4"; do
  set -- $spec
  python3 -I survive.py pop $1 $2 $3 $4 4096 $N 207
done
python3 -I survive.py pop 1 3 0,1,2,7 4 $J $N 7207
python3 -I survive.py pop -1 3 0,3,5,6 4 $J $N 7207
# B-uniformity: triples x, 3^g x + u, 3^(2g) x + v with growing B; n up to 64 B^2
for g in 2 4 8; do
  for d in 1 -1; do
    python3 -I survive.py popforms $d "0:0,$g:1,$((2*g)):3" 3 $((64*(2*g+2)*(2*g+2))) 3000 207
    python3 -I survive.py popforms $d "0:0,$g:1000001,$((2*g)):-999999999999" 3 $((64*(2*g+2)*(2*g+2))) 3000 207
  done
done
