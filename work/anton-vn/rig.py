#!/usr/bin/env python3
"""rig.py : q=1 enclosure of Delta_n for N=2^25 using fast output + tail.py bounds.
 Delta_lo = (V_n-E_n)_all-trunc - [Vh_{n+1} + TV(n+1)],  Delta_up = [(V-E)h_n + TVE(n)] - V_{n+1,trunc}   (t=0: no tail, all inputs <=N have exact p0 only up to N: tail t=0 = sum_{x>N odd}(h=0 -> 4/x^2) bound 2/N... added)"""
import sys
lg=int(sys.argv[1]) if len(sys.argv)>1 else 25
tag=sys.argv[2] if len(sys.argv)>2 else '1'   # '1' or 'm1'
nmax=int(sys.argv[3]) if len(sys.argv)>3 else 10
D={}
for l in open(f'out/q{tag}_{lg}.txt'):
    t=l.split(); D[int(t[0])]=[float(x) for x in t[1:]]
T={0:(4*1/(1<<lg),1/(1<<lg),3/(1<<lg))}   # t=0: sum_{odd x>N} w/x^2 <= w/(2N): w=4,1,3 -> 2/N,1/(2N),3/(2N) (use 4/N,1/N,3/N safe)
for l in open(f'out/tail{"" if tag=="1" else tag}_{lg}.txt'):
    t=l.split(); T[int(t[0])]=(float(t[2]),float(t[3]),float(t[4]))
print('n  E_n(trunc)  V_n(trunc)  Delta_lo  Delta_up  Delta_lo/E_n  E_n(up)')
for n in range(0,nmax+1):
    if n+1 not in T: break
    E,V,Eh,Vh=D[n][2],D[n][3],D[n][4],D[n][5]; V1,Vh1=D[n+1][3],D[n+1][5]
    lo=(V-E)-(Vh1+T[n+1][0])
    up=((Vh-Eh)+T[n][2])-V1
    print('%-2d %.9e %.9e %+.6e %+.6e %.4f %.9e'%(n,E,V,lo,up,lo/(E+T[n][1]),E+T[n][1]))
