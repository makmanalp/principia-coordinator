#!/bin/sh
# usage: crosscheck_dp.sh d lo hi K -- compare fate (plain Brent) and fate_dp on columns 1-6
./fate $1 $2 $3 100000000000 0 | awk '{print $1,$2,$3,$4,$5,$6}' > /tmp/xd_a.$$
./fate_dp $1 $2 $3 100000000000 0 $4 > /tmp/xd_raw.$$; awk '{print $1,$2,$3,$4,$5,$6}' /tmp/xd_raw.$$ > /tmp/xd_b.$$
n=$(wc -l < /tmp/xd_a.$$)
if cmp -s /tmp/xd_a.$$ /tmp/xd_b.$$; then echo "MATCH d=$1 [$2,$3] K=$4 $n starts"; else echo "DIFF d=$1 K=$4"; diff /tmp/xd_a.$$ /tmp/xd_b.$$ | head -6; fi
awk '{h[$8]++; s+=$7} END{for(k in h) printf " %s=%d", k, h[k]; print "  dp-steps", s}' /tmp/xd_raw.$$
rm -f /tmp/xd_a.$$ /tmp/xd_b.$$ /tmp/xd_raw.$$
