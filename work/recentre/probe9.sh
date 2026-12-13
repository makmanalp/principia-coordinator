#!/bin/sh
# Sample of N evenly spaced depth-17 open classes of the transported tree (open17_T.txt); for each pool in POOLS run
# mycheck to LIMIT restricted to that class with a node budget.  Usage: probe9.sh N LIMIT MAXNODES "T A AT B0"
cd "$(dirname "$0")"
N=$1; LIM=$2; MX=$3; POOLS=$4
TOT=$(wc -l < open17_T.txt)
i=0
while [ $i -lt $N ]; do
  line=$(( i * TOT / N + 1 )); sed -n "${line}p" open17_T.txt > cls_$i.txt
  for p in $POOLS; do printf 'class %s (%s) pool %s: ' $i "$(cat cls_$i.txt)" $p; MAXNODES=$MX ./mycheck $LIM cls_$i.txt < lab_$p.txt; done
  rm -f cls_$i.txt; i=$((i+1))
done
