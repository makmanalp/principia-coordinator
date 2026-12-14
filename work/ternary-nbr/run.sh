#!/bin/sh
# full ternary hop scan on the neighbour line b0 + 2^32*3^10; labels (2,-16),(0,0); both orientations; k 46..92; 532 classes in 4 slices
cd <repo>
for lab in "2 -16" "0 0"; do set -- $lab; j=$1; c=$2
 for up in "" "--upper"; do
  for s in 0 134 268 402; do
   n=$( [ -z "$up" ] && echo low || echo up )
   f=<repo>/work/ternary-nbr/pool_j${j}_${n}_s${s}.json
   [ -f $f ] && continue
   echo "== $(date -u +%FT%TZ) j=$j c=$c $n slice $s"
   PYTHONPATH=. python3 -I principia.py affine ternary-scan --j $j --c=$c $up --shift '2^32*3^10' --k 46,92 --class-from $s --classes 134 --budget 1e9 --procs 2 --out $f > $f.log 2>&1; head -1 $f.log; ls -la $f | cut -c1-80
  done
 done
done
echo "== ALL DONE $(date -u +%FT%TZ)"
