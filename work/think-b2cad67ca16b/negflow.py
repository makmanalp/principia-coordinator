#!/usr/bin/env python3
"""Replay the one-family descent certificate (descent.tsv) on NEGATIVE members of its rows.
Exact integers. usage: negflow.py descent.tsv K   (k = -1..-K, n = 4k+3)"""
import sys
from collections import Counter, defaultdict
rows=defaultdict(dict); allrows=[]
def load(path):
    for line in open(path):
        r,h,w=line.split(); r=int(r);h=int(h); rows[h][r%h]=(r,h,w); allrows.append((r,h,w))
CYC={-1:-1,-5:-5,-7:-5,-10:-5}
for x in (-17,-25,-37,-55,-82,-41,-61,-91,-136,-68,-34): CYC[x]=-17
memo={}
def cyc(x):
    assert x<0
    path=[]
    while x not in CYC and x not in memo:
        path.append(x); x = x//2 if x%2==0 else (3*x+1)//2
    c=CYC.get(x) or memo[x]
    for y in path:
        if y>-5000000: memo[y]=c
    return c
def failing(c): return cyc(c)!=cyc(9*c-1)
def step(x,ch):
    """returns (y, guard_ok, compare_parent or None)"""
    if ch=='H': return x//2, x%2==0, None
    if ch=='D': return 2*x, True, None
    if ch=='O': return (3*x+1)//2, x%2==1, None
    if ch=='I': return (2*x-1)//3, (2*x-1)%3==0 and ((2*x-1)//3)%2==1, None
    if ch=='G': return 9*x-1, x%144==10, x
    if ch=='R': return (x+1)//9, (x+1)%9==0 and ((x+1)//9)%144==10, (x+1)//9
    if ch=='A': return 4*x+1, x%2==1, None
    if ch=='J': return (x-1)//4, (x-1)%4==0 and ((x-1)//4)%2==1, None
    raise ValueError(ch)
def main():
    load(sys.argv[1]); K=int(sys.argv[2]); hs=sorted(rows)
    st=Counter(); rowfail=Counter(); rowuse=Counter(); rowneg=Counter(); nfailhist=Counter()
    nondesc=[]; guardbad=[]; posparent=0; pairs=Counter(); ratio_max=0; firstfail_pos=Counter()
    uses_tot=0; uses_fail=0
    for k in range(-1,-K-1,-1):
        n=4*k+3
        row=None
        for h in hs:
            row=rows[h].get(k%h)
            if row: break
        if row is None: st['uncovered']+=1; continue
        r,h,w=row; x=n; nf=0; nu=0; ok=True
        for i,ch in enumerate(w):
            y,g,par=step(x,ch)
            if not g: ok=False; guardbad.append((k,r,h,i,ch)); break
            if y>=0: st['sign_change']+=1
            if par is not None:
                nu+=1
                if par>0: posparent+=1
                elif failing(par): nf+=1
                ratio_max=max(ratio_max, par/n)
            x=y
        if not ok: st['guard_fail']+=1; continue
        st['n']+=1; rowneg[(r,h)]+=1
        uses_tot+=nu; uses_fail+=nf
        cn,cm=cyc(n),cyc(x)
        desc = abs(x)<abs(n)
        if not desc: nondesc.append((n,x,r,h))
        if nu: st['with_compare']+=1
        changed = cn!=cm
        if changed:
            st['cycle_changed']+=1; pairs[(cn,cm)]+=1
            if nf==0: st['LEMMA_VIOLATION']+=1
        nfailhist[(nu,nf,changed)]+=1
        if nf: st['some_failing_use']+=1; rowfail[(r,h)]+=1
        if nu: rowuse[(r,h)]+=1
    print('K',K,dict(st))
    print('compare uses on negatives:',uses_tot,'failing:',uses_fail,'share %.4f'%(uses_fail/max(1,uses_tot)),'positive parents:',posparent,'max parent/n %.1f'%ratio_max)
    print('cycle pairs (n,endpoint) when changed:',dict(pairs))
    print('guard failures (first 10):',guardbad[:10],len(guardbad))
    print('non-descending negative n: count',len(nondesc),'min n',min([a for a,_,_,_ in nondesc],default=None))
    print(' list (n,endpoint,r,h) first 40:',sorted(nondesc,reverse=True)[:40])
    h2=Counter()
    for (nu,nf,ch),c in nfailhist.items(): h2[(min(nu,3),min(nf,3),ch)]+=c
    print('hist (uses(cap3), failing(cap3), cycle changed): count');
    for key in sorted(h2): print('  ',key,h2[key])
    cmp_rows=[(r,h) for r,h,w in allrows if 'G' in w or 'R' in w]
    seen=[x for x in cmp_rows if rowuse[x]]
    nofail=[x for x in seen if not rowfail[x]]
    print('rows total',len(allrows),'with compare letters',len(cmp_rows),'of those with a negative member in range',len(seen),'with no failing use in range',len(nofail))
    print(' sample no-fail rows (r,h,#neg members):',[(r,h,rowneg[(r,h)]) for r,h in nofail[:15]])
if __name__=='__main__': main()
