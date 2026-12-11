#!/bin/sh
cd <repo>/work/think-7d4add211ef1
for B in $(cat c54.txt); do DISTINCT=1 W=420 python3 -I solve.py $B -0.001 8 | tr '\n' ' '; echo; done > batch54.out 2>&1
echo DONE >> batch54.out
