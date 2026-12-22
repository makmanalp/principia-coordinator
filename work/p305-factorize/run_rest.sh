#!/bin/sh
# second batch (after the 2^20 batch was cut at k=36 for time): 3x-1 k=38..44 step 2 at 2^19; 3x+5 k=24..44 step 4 at 2^18
D=$(dirname "$0"); OUT=$1
for k in 38 40 42 44; do python3 -I "$D/tables.py" --c -1 --k $k --U 10 --sample 524288 >> $OUT/scaled_a2.jsonl; done
for k in 24 28 32 36 40 44; do python3 -I "$D/tables.py" --c 5 --k $k --U 10 --sample 262144 >> $OUT/scaled_a2.jsonl; done
