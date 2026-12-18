#!/bin/sh
# all root states of Sigma(3,20) (e >= 0 normalised; e = 0 needs D > 0), all x, to depth $1, world $2
K=${1:-15}; W=${2:-1}; OUT=${3:-all_roots_w$W.txt}
cd "$(dirname "$0")"; : > "$OUT"
for e in 0 1 2 3; do
  D=-20; while [ $D -le 20 ]; do
    if [ $e -gt 0 ] || [ $D -gt 0 ]; then
      echo "## state $e $D" >> "$OUT"
      ./joint $W $e $D 0 0 $K 3:20:m:f 3:20:p:f 3:20:M:f 3:20:m:q 3:20:p:q 3:20:M:q | grep -v '^#' >> "$OUT"
    fi
    D=$((D+1))
  done
done
echo done >> "$OUT"
