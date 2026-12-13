#!/bin/sh
cd "$(dirname "$0")"
python3 -I labels9.py recat_rand132k.tsv > lab_BR.txt
python3 -I labels9.py recat_far132k.tsv > lab_BF.txt
./probe9.sh 8 40 5000 "BR BF"
./probe9.sh 40 40 5000 "B0"
