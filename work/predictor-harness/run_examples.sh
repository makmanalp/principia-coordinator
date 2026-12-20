#!/bin/sh
# Example suite for the findings note (X = 2^24, Eric's pair k=3 (5,6), worlds 1,-1,5,7 + avoid5).
set -e
cd "$(dirname "$0")"
H="python3 -I harness.py --pair 5,6 --k 3 --X 2^24 --worlds 1,-1,5,7 --avoid5"
mkdir -p results
$H --rule rules/one.py > results/one.txt
$H --rule rules/oracle_f.py > results/oracle_f.txt
$H --rule rules/oracle_f.py --enforce --json results/oracle_f_enforced.json > results/oracle_f_enforced.txt
$H --rule rules/planted.py > results/planted.txt
$H --rule rules/descent.py > results/descent.txt
$H --rule rules/four_tap.py --param m=1 > results/four_tap.txt
python3 -I harness.py --pair 1,3 --k 2 --X 2^24 --worlds 1,-1 --rule rules/one.py > results/one_k2_1_3.txt
