#!/bin/sh
cd <repo>/work/think-7d4add211ef1
for B in $(python3 -I -c "import json;print(' '.join(str(x[0]) for x in json.load(open('found_66.json'))))"); do
  for cap in 65 -0.001; do W=420 python3 -I solve.py $B $cap 4,8,12,24 ; done
done > batch66.out 2>&1
echo DONE >> batch66.out
