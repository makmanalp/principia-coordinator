#!/bin/sh
# Tree search with capped helper weight (relay.c thresh mode), depth cap 40, node budget 120000 per run.
cd "$(dirname "$0")"
run() { LEAVES=leaves_$1.txt OPEN=open_$1.txt MAXNODES=120000 ./relay labels.txt edges.txt thresh $2 $3 $4 40; }
run lt2p30 1073741824 1 1
run le2p29 536870912 1 0
run le2p28 268435456 1 0
run le2p26 67108864 1 0
