#!/bin/sh
# bottom tests: same class descending only ; top tests: all other classes below
cd <repo>/work/row314-goober11
for o in $1; do
  others=$(python3 -c "print(','.join(str(x) for x in (1,2,3,4,5) if x!=$o))")
  python3 r314.py $o - $o 20 2 9 30000 14 100 bot$o.out 2>>err.log
  python3 r314.py $o $others $o 20 2 9 30000 14 100 top$o.out 2>>err.log
done
echo done > runA_$2.flag
