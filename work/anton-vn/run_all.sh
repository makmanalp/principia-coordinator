#!/bin/sh
# Sorbet117: reproduce everything (total < 1 min, peak RSS 570 MB for N=2^25).
cd "$(dirname "$0")"; mkdir -p out
cc -O2 -o fast fast.c
for L in 16 18 20 22 24 25; do ./fast 1 $L 60 > out/q1_$L.txt; ./fast 5 $L 60 > out/q5_$L.txt; ./fast -1 $L 60 > out/qm1_$L.txt; done
python3 tail.py 25 11 50 > out/tail_25.txt          # q=1 rigorous-style tails (anton method)
python3 tail.py 25 11 50 -1 > out/tailm1_25.txt     # q=-1 analogue (factor 3/4, v'=(2^e v+1)/3)
python3 test_tail.py 1; python3 test_tail.py -1     # brute-force check of the N_t tables and of p_t*y <= c^t N_t
python3 rig.py 25 1 10; python3 rig.py 25 m1 10     # enclosures
python3 final.py 1 all 40; python3 final.py m1 all 24; python3 final.py 5 term 24; python3 final.py 5 alive 14
# stdlib exact reference: python3 ref.py <q> <lgN> <NMAX>  (Fractions; compare first 7 columns with ./fast <q> <lgN> <NMAX>, rel err ~1e-15, done for q=1,5,-1, lgN=10, n<=6)
