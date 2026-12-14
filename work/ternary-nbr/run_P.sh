#!/bin/sh
# paired (P) hop scan on the neighbour line b0 + 2^32*3^10; labels (2,-16),(0,0); both orientations; k 46..92;
# refined paired classes with 2-adic exponent a in [AMIN, AMAX] (hits live at small a).  Run from the repo root.
AMIN=${AMIN:-0}; AMAX=${AMAX:-36}
for lab in "0 0" "2 -16"; do set -- $lab; j=$1; c=$2
 for up in "" "--upper"; do
  n=$( [ -z "$up" ] && echo low || echo up )
  f=work/ternary-nbr/poolP_a${AMIN}_${AMAX}_j${j}_${n}.json
  [ -f $f ] && continue
  echo "== $(date -u +%FT%TZ) j=$j c=$c $n a=$AMIN..$AMAX"
  PYTHONPATH=. python3 -I principia.py affine ternary-scan --paired --a-min $AMIN --a-max $AMAX --j $j --c=$c $up --shift '2^32*3^10' --k 46,92 --budget 1e9 --maxnodes 500000 --procs 2 --out $f > $f.log 2>&1; head -1 $f.log
 done
done
echo "== ALL DONE $(date -u +%FT%TZ)"
