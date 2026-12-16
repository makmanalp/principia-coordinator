#!/usr/bin/env python3 -I
"""Sorbet118: tables of L_n=(V_n-V_{n+1})/E_n from out/q<q>_<lg>.txt (ln.c).
head L_n(k): sums over sites y<2^k; EXACT iff 2^k <= Y_{n+1}=iterated floor(N c^(n+1)), c=3/4 (q>=0: R(x)/x=(3+q/u)/4>=3/4) or c=7/10 (q=-1: R(x)/x=(3-1/u)/4>=0.7 because u=3 is never reached from an odd start >3 (3u-1=3*2^a impossible) and u=1 is dropped).
usage: table.py q lg [part]  part in all|term|alive"""
import sys, math
from fractions import Fraction
def load(path):
    D={}; M={}
    for line in open(path):
        t=line.split()
        if not t: continue
        if t[0]=='M': M[int(t[1])]=(float(t[2]),float(t[3]),float(t[4])); continue
        n,b=int(t[0]),int(t[1]); D.setdefault(n,{})[b]=tuple(float(x) for x in t[2:6])
    return D,M
def Ys(q,lg,nmax):
    Y=1<<lg; out=[Y]
    for _ in range(nmax+2):
        Y = Y*3//4 if q>=0 else Y*7//10; out.append(Y)
    return out
def cum(D,n,k,part):
    E=V=0.0
    for b in range(0,k):                  # y < 2^k
        e,v,ea,va=D[n].get(b,(0,0,0,0))
        if part=='all': E+=e;V+=v
        elif part=='alive': E+=ea;V+=va
        else: E+=e-ea;V+=v-va
    return E,V
def series(q,lg,part='all',dk=(0,)):
    D,M=load(f'out/q{q}_{lg}.txt'); nmax=max(D)
    Y=Ys(q,lg,nmax); rows=[]
    for n in range(0,nmax):
        kmax=int(math.log2(Y[n+1])) if Y[n+1]>0 else 0
        r={'n':n,'kmax':kmax,'Y1':Y[n+1]}
        for d in dk:
            k=kmax-d
            if k<3: r[f'L{d}']=None; continue
            E,V=cum(D,n,k,part); V1=cum(D,n+1,k,part)[1]
            r[f'L{d}']=(V-V1)/E if E>0 else None; r[f'E{d}']=E; r[f'V{d}']=V
        # full (N-truncated) sums, lower bounds, TRUNCATED
        E,V=cum(D,n,lg+1,part); V1=cum(D,n+1,lg+1,part)[1]
        r['Lfull']=(V-V1)/E if E>0 else None; r['Efull']=E; r['Vfull']=V
        rows.append(r)
    return rows
if __name__=='__main__':
    q=int(sys.argv[1]); lg=int(sys.argv[2]); part=sys.argv[3] if len(sys.argv)>3 else 'all'
    print(f'q={q} N=2^{lg} part={part}')
    print('n kmax  L(kmax)  L(kmax-2) L(kmax-4)  E(kmax)  sqrt(n)E  V/sqrt(n)  V/(nE)   Lfull(TRUNC)')
    for r in series(q,lg,part,(0,2,4)):
        n=r['n']
        f=lambda x:'   --   ' if x is None else f'{x:8.4f}'
        s=(math.sqrt(max(n,1))*r.get('E0',0),r.get('V0',0)/math.sqrt(max(n,1)),(r.get('V0',0)/(max(n,1)*r['E0'])) if r.get('E0') else 0)
        print(f"{n:3d} {r['kmax']:3d} {f(r['L0'])} {f(r['L2'])} {f(r['L4'])} {r.get('E0',0):.3e} {s[0]:.4f} {s[1]:.4f} {s[2]:.3f} {f(r['Lfull'])}")
