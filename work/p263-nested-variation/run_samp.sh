#!/bin/sh
# Sampled profiles: uniformly random aligned blocks of length 2^B, exact inside each block.
# usage: run_samp.sh WORLD B "k1:n1 k2:n2 ..."
QNV=${QNV:-<scratch>/P263/qnv}
cd "$(dirname "$0")"
w=$1; B=$2
for kn in $3; do k=${kn%%:*}; n=${kn##*:}
  $QNV $w $k $B $n $((k*1000+B)) 20 > out/samp_${w}_k${k}_B$B.txt
done
