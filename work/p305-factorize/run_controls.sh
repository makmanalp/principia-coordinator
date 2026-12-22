#!/bin/sh
# literal U = floor(k^(1/4)) runs and the deliberately broken selection (3x+5, v % 5 != 0)
D=$(dirname "$0"); OUT=$1
for c in -1 1 5; do for k in 24 34 44; do python3 -I "$D/tables.py" --c $c --k $k --sample 65536 >> $OUT/literal.jsonl; done; done
python3 -I "$D/tables.py" --c 5 --k 30 --U 10 --sample 262144 --broken > $OUT/broken.jsonl
python3 -I "$D/tables.py" --c 5 --k 30 --U 10 --sample 262144 > $OUT/broken_ref.jsonl
for k in 20 22; do for c in -1 5 1; do python3 -I "$D/tables.py" --c $c --k $k --U 10 --full >> $OUT/full.jsonl; done; done
