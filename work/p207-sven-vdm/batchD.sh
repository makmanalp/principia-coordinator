#!/bin/sh
cd "$(dirname "$0")"
J=16384; N=2000
python3 -I survive.py sis -1 3 0,3,5,6 4 $J $N 2
python3 -I survive.py sis -1 3 0,5 2 $J $N 1
python3 -I survive.py sis -1 3 0,3,5,6 3 $J $N 1
python3 -I survive.py sis 5 3 0,3,5,6 3 4096 $N 1
python3 -I survive.py sis 5 3 0,1,2,7 4 4096 $N 1
python3 -I survive.py sis 5 3 0,5 2 4096 $N 1
