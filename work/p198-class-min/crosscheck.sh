#!/bin/sh
# usage: crosscheck.sh d lo hi  -- compare ref.py and fate field by field
d=$1; lo=$2; hi=$3
python3 -I ref.py $d $lo $hi --cap 100000000 | python3 -I -c '
import json,sys
for l in sys.stdin:
    r=json.loads(l)
    if r["status"]=="ok": print(r["start"],"ok",r["cycle_min"],r["cycle_len"],r["mu"],r["max_exc"])
    else: print(r["start"],r["status"],"-","-","-",r["max_exc"])' > /tmp/xc_ref.$$
./fate $d $lo $hi 100000000 0 | awk '{print $1,$2,$3,$4,$5,$6}' > /tmp/xc_c.$$
n=$(wc -l < /tmp/xc_ref.$$); if cmp -s /tmp/xc_ref.$$ /tmp/xc_c.$$; then echo "MATCH d=$d [$lo,$hi] $n starts"; else echo "DIFF d=$d"; diff /tmp/xc_ref.$$ /tmp/xc_c.$$ | head; fi
awk '$2=="ok"{c[$3]++} $2!="ok"{c[$2]++} END{for(k in c) print "  cycle", k, c[k]}' /tmp/xc_c.$$ | sort -k3 -nr | head -12
rm -f /tmp/xc_ref.$$ /tmp/xc_c.$$
