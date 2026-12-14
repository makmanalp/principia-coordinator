#!/bin/sh
cd "$(dirname "$0")"
for k in 1 19683 39366 157464 1259712; do python3 -I chain.py mc $k 131072 3000 7; done > out_chain_mc.txt
python3 -I chain.py mc d=-1 19683 16384 3000 7 > out_chain_mc_dm1.txt
python3 -I chain.py mc d=5 98415 16384 3000 7 > out_chain_mc_d5_k5.txt
python3 -I chain.py mc d=5 19683 16384 300 7 > out_chain_mc_d5_k1.txt
