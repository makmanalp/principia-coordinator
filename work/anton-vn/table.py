#!/usr/bin/env python3
"""table.py q  -> Delta_n (truncated-lower-bound parts) for N=2^16..2^25 from out/q{q}_{L}.txt.  cols of fast: n Y M E V Eh Vh Mn En Vn Ehn Vhn cnt cntn esc"""
import sys
q=sys.argv[1]; Ls=[int(x) for x in sys.argv[2].split(',')]; ns=[int(x) for x in sys.argv[3].split(',')]
def load(f):
    r={}
    for l in open(f):
        t=l.split(); r[int(t[0])]=[float(x) for x in t[1:]]
    return r
D={L:load(f'out/q{q}_{L}.txt') for L in Ls}
print('Delta_n^lo = (V_n-E_n)_trunc - V_{n+1,trunc}... NOTE: this is the plain truncated Delta (not a bound); ratio Delta/E')
print('n   '+'  '.join('N=2^%d'%L for L in Ls))
for n in ns:
    row=[]
    for L in Ls:
        r=D[L]
        if n+1 not in r or r[n][2]==0: row.append('   --   '); continue
        E,V,V1=r[n][2],r[n][3],r[n+1][3]
        row.append('%+.5e'%(V-V1-E))
    print('%-3d '%n+'  '.join(row))
