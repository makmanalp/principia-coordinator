#!/usr/bin/env python3
"""Cross-check: brute-force orbit census (reference) for odd c, |c|<=cmax, starts <= X -> reduced (gcd 1) cycles with S<3, k<=kmax;
print them in the same format as wordscan CYC lines (sorted) for diffing."""
import sys; sys.path.insert(0, __file__.rsplit('/',1)[0])
import ref
from math import gcd
cmax=int(sys.argv[1]); X=int(sys.argv[2]); kmax=int(sys.argv[3])
rows=[]
for c in range(-cmax,cmax+1):
    if c%2==0 or c%3==0: continue
    for cyc in ref.find_cycles(c,X):
        g=0
        for x in cyc: g=gcd(g,x)
        if g!=1 or len(cyc)>kmax or min(cyc)<=0: continue
        d=ref.cycle_data(cyc,c)
        if d['S_num']>=3*d['k']: continue
        r=ref.analyse(cyc,c)
        rows.append((c,d['k'],d['s'],d['S_num'],len(r['fails']),len(r['coll']),len(r['pat1114_dates']),min(d['xs'])))
rows.sort()
for r in rows: print(*r)
