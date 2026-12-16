#!/usr/bin/env python3
"""final.py q mode : per-n table at N=2^25: trunc Delta, heuristic Delta^ (head+shell), Delta^/E^, extrapolated Delta_inf (fit d(N)=d_inf+c N^-a from N=2^20,22,24; check vs 2^25), stability."""
import sys, math
q=sys.argv[1]; mode=sys.argv[2] if len(sys.argv)>2 else 'all'; nmax=int(sys.argv[3]) if len(sys.argv)>3 else 40
def load(L):
    r={}
    for l in open(f'out/q{q}_{L}.txt'):
        t=l.split(); r[int(t[0])]=[float(x) for x in t[1:]]
    return r
D={L:load(L) for L in (20,22,24,25)}
def parts(r,n):
    t=r[n]; E,V,Eh,Vh,En,Vn,Ehn,Vhn=t[2],t[3],t[4],t[5],t[7],t[8],t[9],t[10]; Es,Vs,Esn,Vsn=t[14],t[15],t[16],t[17]
    if mode=='alive': E,V,Eh,Vh,Es,Vs=En,Vn,Ehn,Vhn,Esn,Vsn
    if mode=='term': E,V,Eh,Vh,Es,Vs=E-En,V-Vn,Eh-Ehn,Vh-Vhn,Es-Esn,Vs-Vsn
    return E,V,Eh+Es,Vh+Vs
def dhat(L,n):
    r=D[L]; E,V,Eh,Vh=parts(r,n); E1,V1,Eh1,Vh1=parts(r,n+1)
    return V-E-V1, Vh-Eh-Vh1, E, Eh
print('n | E^_n(2^25) | trunc D | heur D^ | D^/E^ | D_inf fit | pred25 err | status')
first_neg=None
for n in range(0,nmax+1):
    t25,h25,E,Eh=dhat(25,n)
    if E==0: break
    h20,h22,h24=dhat(20,n)[1],dhat(22,n)[1],dhat(24,n)[1]
    a=h20-h22; b=h22-h24
    fit=None; pred=None
    if a*b>0 and b!=0 and abs(a/b)>1.0001:
        r=a/b; k=r-1
        # d(N)=dinf+c*N^-al ; r=(2^-20al-2^-22al)/(2^-22al-2^-24al)=4^al -> geometric in N factor 4
        dinf=h24-b/(r-1)
        # predicted d(2^25): d24 - (d22-d24)* (1-2^-al)/(4^al-1)... use c*(2^-24al)(1-2^-al)
        al=math.log(r,4); c=(h22-h24)/(2**(-22*al)-2**(-24*al)) 
        pred=dinf+c*2**(-25*al); fit=dinf
    err='' if pred is None else '%+.1e'%(pred-h25)
    rel=abs(h25-h24)/abs(h25) if h25 else 1
    status='stable' if rel<0.01 else ('drift' if rel<0.1 else 'TRUNC')
    Eh_=parts(D[25],n)[2]
    if h25<0 and first_neg is None: first_neg=n
    print('%-2d %.4e %+.4e %+.4e %+.3f %s %s %s'%(n,Eh_,t25,h25,h25/Eh_,('%+.3e'%fit) if fit is not None else '   --   ',err,status))
print('first n with heuristic D^<0:',first_neg)
