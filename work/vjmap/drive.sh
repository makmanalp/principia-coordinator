#!/bin/sh
# usage: drive.sh PARITY(0|1) DEPTH M CAP ; runs every second row of rows.txt
cd <repo>/work/vjmap
mkdir -p out
i=0
while read name A S; do
  i=$((i+1))
  if [ $((i % 2)) -eq "$1" ]; then
    f=out/$(echo "$name" | tr -d '(),').tsv
    python3 -I engine.py "$name" "$A" "$S" "$2" "$3" "$f" "$4"
  fi
done < rows.txt
