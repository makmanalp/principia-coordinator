#!/bin/sh
cd <repo>/work/transfer-scout
python3 -I zz_real.py 120 40 rowlt 12 3
python3 -I zz_real.py 120 40 rowlt 16 3
python3 -I zz_real.py 120 40 rowlt 20 2
python3 -I zz_real.py 120 40 row 12 3
python3 -I zz_real.py 120 40 row 16 3
python3 -I zz_real.py 120 40 row 20 2
python3 -I zz_real.py 60 40 rowlt 24 2 60000000
python3 -I zz_real.py 40 40 row 24 2 60000000
