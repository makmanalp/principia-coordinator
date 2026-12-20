#!/bin/sh
cd <repo>/work/anton-forced-climb
for w in 3x+1 3x-1 3x+5 5x+1; do
  for k in 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26; do
    python3 -I -B fc.py run --world $w --k $k --full-upto 20 --sample 262144 --hs 1,2,3,4,6,8,12 >> $1/census.jsonl || echo "FAIL $w $k" >&2
  done
done
python3 -I -B fc.py clock > $1/clock.jsonl
echo done
