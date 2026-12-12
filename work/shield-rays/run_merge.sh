#!/bin/sh
# usage: run_merge.sh LEAN_DIR CHECK_BINARY LIMIT   -> table on stdout
cd "$(dirname "$0")"
for n in "ray40 itself" "off-ray (3,7,1): R in 1/3+Z" "off-ray (3,7,2): R in 2/3+Z" "off-ray (3,6,1): R in 1/9+Z/3" "off-ray (2,24): R in 1/2+Z (2-adic)" "DirectImages ray37" "DirectImages ray41" "DirectImages ray31" "DirectImages ray35" "DirectImages ray42"; do
  for tags in NONE IR IRPF; do
    echo "== $n tags=$tags limit=$3"
    python3 -I merge.py "$1" pool.b64 "$n" $tags 2>&1 > <scratch>/labels.$$.txt | cut -c1-200
    "$2" $3 < <scratch>/labels.$$.txt 2>&1 > /dev/null | cut -c1-300
  done
done
rm -f <scratch>/labels.$$.txt
