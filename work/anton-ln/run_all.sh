#!/bin/sh
# runs sequentially (one 570MB process at a time). usage: sh run_all.sh
cd "$(dirname "$0")" && cc -O2 -o ln ln.c || exit 1
for q in 1 -1 5 7 13; do for lg in 18 20 22 24 25; do
  [ -s out/q${q}_${lg}.txt ] || ./ln $q $lg 70 > out/q${q}_${lg}.txt
done; done
