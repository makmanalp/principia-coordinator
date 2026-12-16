#!/usr/bin/env python3 -I
"""markdown rows: summary.py q part n1 n2 ...   (N=2^25; head sums over y<2^k, k=kmax(n), kmax-2, kmax-4)
STABLE: |L(kmax)-L(kmax-2)|<=0.05 and |L(kmax-2)-L(kmax-4)|<=0.10 ; else TRUNCATED."""
import sys, math, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from table import series
q=int(sys.argv[1]); part=sys.argv[2]; ns=[int(x) for x in sys.argv[3:]]
R={r['n']:r for r in series(q,25,part,(0,2,4))}
print('| n | kmax | L(kmax) | L(kmax-2) | L(kmax-4) | status | E_n(kmax) | sqrt(n)E | V/sqrt(n) | V/(nE) |'); print('|---|---|---|---|---|---|---|---|---|---|')
f=lambda x:'--' if x is None else f'{x:+.3f}'
for n in ns:
    r=R.get(n)
    if not r: continue
    L0,L2,L4=r['L0'],r['L2'],r['L4']; sn=math.sqrt(max(n,1))
    if L0 is None: st='TRUNCATED'
    else: st='stable' if (L2 is not None and abs(L0-L2)<=0.05 and (L4 is not None and abs(L2-L4)<=0.10)) else 'TRUNCATED'
    E,V=r.get('E0',0),r.get('V0',0)
    ex=f"{E:.2e} | {sn*E:.5f} | {V/sn:.5f} | {V/(max(n,1)*E):.2f}" if E>0 else '-- | -- | -- | --'
    print(f"| {n} | {r['kmax']} | {f(L0)} | {f(L2)} | {f(L4)} | {st} | {ex} |")
