#!/bin/sh
# usage: runall.sh "<worlds>" "<ks>"   (writes out/k<k>_b<b>.txt)
cd "$(dirname "$0")" || exit 1
for b in $1; do for k in $2; do ./atoms $k $b 5 > out/k${k}_b${b}.txt; echo "done k=$k b=$b"; done; done
