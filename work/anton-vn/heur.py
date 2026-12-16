#!/usr/bin/env python3
"""heur.py q  Ls  ns : heuristic tail-corrected Delta_n = (V_n-E_n)^ - V_{n+1}^ with X^ = head(y<=Y_n) + shell(Y_n/2<y<=Y_n)
(HEURISTIC: assumes y*p_n(y) is stationary on a log scale beyond Y_n so sum_{y>Y} w p^2 ~ shell sum).  Also plain truncated Delta and alive-split (alive=non-terminating).
cols of fast: n Y M E V Eh Vh Mn En Vn Ehn Vhn cnt cntn esc Es Vs Esn Vsn"""
import sys
q=sys.argv[1]; Ls=[int(x) for x in sys.argv[2].split(',')]; ns=[int(x) for x in sys.argv[3].split(',')]
mode=sys.argv[4] if len(sys.argv)>4 else 'all'   # all | term | alive
def load(f):
    r={}
    for l in open(f):
        t=l.split(); r[int(t[0])]=[float(x) for x in t[1:]]
    return r
D={L:load(f'out/q{q}_{L}.txt') for L in Ls}
def parts(r,n):
    # returns (E_all,V_all, Ehat, Vhat) for mode
    t=r[n]; E,V,Eh,Vh,En,Vn,Ehn,Vhn=t[2],t[3],t[4],t[5],t[7],t[8],t[9],t[10]; Es,Vs,Esn,Vsn=t[14],t[15],t[16],t[17]
    if mode=='alive': E,V,Eh,Vh,Es,Vs=En,Vn,Ehn,Vhn,Esn,Vsn
    if mode=='term': E,V,Eh,Vh,Es,Vs=E-En,V-Vn,Eh-Ehn,Vh-Vhn,Es-Esn,Vs-Vsn
    return E,V,Eh+Es,Vh+Vs
print('mode',mode,' columns: N ->  trunc Delta | heuristic Delta^ ;  rel = Delta/E (E = trunc E_n)')
for n in ns:
    out=[]
    for L in Ls:
        r=D[L]
        if n+1 not in r: out.append('--'); continue
        E,V,Eh_,Vh_=parts(r,n); E1,V1,Eh1,Vh1=parts(r,n+1)
        if E==0: out.append('--'); continue
        out.append('%+.4e|%+.4e'%(V-E-V1,Vh_-Eh_-Vh1))
    print('%-3d '%n+'  '.join(out))
