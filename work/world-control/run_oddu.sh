#!/bin/sh
# usage: run_oddu.sh DATA OUTDIR PART    (DATA = downloaded oddu-bprime/data, read as data; our scripts only)
# PART = top (LR 8 + OU 20 cylinders, per-cylinder used helpers), ou3 (16 children of 295/2^9), ou2 (sample of the 836)
D=$1; O=$2; P=$3; mkdir -p $O
W=$(dirname "$0")/world_reclose.py
A=275468545810; S=220150628352
if [ "$P" = top ]; then
  L=$(ls $D/l_*.txt.gz | tr '\n' ',' | sed 's/,$//')
  for u in $D/u_*.tsv.gz; do
    b=$(basename $u .tsv.gz); a=$(echo $b | cut -d_ -f2); r=$(echo $b | cut -d_ -f3)
    for dn in "1 20" "-1 100" "5 100" "11 40" "13 40" "17 40"; do set -- $dn
      [ -s $O/top_${r}_${a}_d$1.json ] || python3 -I $W $L $u $A $S $r $a $1 $2 --leafmod --label top_${r}_$a --json $O/top_${r}_${a}_d$1.json; done
  done
elif [ "$P" = ou3 ]; then
  L=$(ls $D/ou3/l_b*.txt.gz | tr '\n' ',' | sed 's/,$//')
  for u in $D/ou3/u_13_*.tsv.gz; do
    r=$(basename $u .tsv.gz | cut -d_ -f3)
    for dn in "1 20" "-1 100" "5 100" "13 40"; do set -- $dn
      python3 -I $W $L $u $A $S $r 13 $1 $2 --leafmod --label ou3_${r}_13 --json $O/ou3_${r}_13_d$1.json; done
  done
elif [ "$P" = ou2 ]; then
  # every 12th hull cylinder of cyl_ou2.tsv (sorted by a, r), union used helpers u_ou2.tsv (per-cylinder sets not shipped)
  L=$(ls $D/ou2/l_b*.txt.gz | tr '\n' ',' | sed 's/,$//')
  gunzip -c $D/ou2/cyl_ou2.tsv.gz | awk -F'\t' 'NR>1{print $2, $1}' | sort -n -k1,1 -k2,2 | awk 'NR%12==1' |
  while read a r; do
    for dn in "-1 3" "5 4"; do set -- $dn
      python3 -I $W $L $D/ou2/u_ou2.tsv.gz $A $S $r $a $1 $2 --leafmod --label ou2_${r}_$a --json $O/ou2_${r}_${a}_d$1.json; done
  done
fi
