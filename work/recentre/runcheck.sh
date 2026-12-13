#!/bin/sh
# merge-checker runs on line nine for each pool (own mycheck.c); depth LIMIT given as $1
cd "$(dirname "$0")"
python3 -I labels9.py recat_l9.tsv --rank 0 > lab_B0.txt
python3 -I labels9.py recat_l9.tsv --rank 1 > lab_B1.txt
for f in T A AT B0 B1; do printf '%s depth %s: ' $f $1; ./mycheck $1 < lab_$f.txt; done
