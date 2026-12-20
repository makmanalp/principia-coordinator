#!/bin/sh
# compare ref.py and split on fields J strict F R B E
d=$(dirname "$0"); bad=0; n=0
for k in 8 9 10 11 12 13 14; do for b in 1 -1 5; do for zh in "0 1000000000 0" "0 3 0" "0 5 0" "0.7 1000000000 0" "-0.5 11 0" "0 1000000000 7" "0.3 4 25"; do
 set -- $zh
 r=$(python3 -I $d/ref.py $k $b $1 $2 $3)
 c=$($d/split $k $b $1 $2 $3 | head -1 | sed -E 's/.*J=([0-9]+).*strict=([0-9]+) F=([0-9]+) R=([0-9]+) outside=([0-9]+) B=([0-9]+) E=([0-9]+).*/\1 \2 \3 \4 \5 \6 \7/')
 rr=$(echo $r | awk '{print $3,$4,$5,$6,$7,$8,$9}')
 n=$((n+1)); if [ "$rr" != "$c" ]; then bad=$((bad+1)); echo "MISMATCH k=$k b=$b $zh ref=[$rr] c=[$c]"; fi
done; done; done
echo "cases=$n mismatches=$bad"
