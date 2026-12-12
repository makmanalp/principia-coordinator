#!/bin/sh
cd <repo>/work/transfer-scout
python3 -I zz_real.py 120 40 rowlt 24 1
python3 -I zz_real.py 120 40 row 24 1
python3 -I zz_real.py 100 40 rowlt 28 1
python3 -I zz_real.py 100 40 row 28 1
python3 -I zz_real.py 80 40 rowlt 32 1 80000000
python3 -I zz_real.py 80 40 row 32 1 80000000
python3 -I zz_real.py 60 40 rowlt 36 1 200000000
python3 -I zz_real.py 60 40 row 36 1 200000000
python3 -I zz_real.py 120 40 size 16 2
python3 -I zz_real.py 60 40 size 12 3
