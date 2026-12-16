#!/usr/bin/env python3
"""tail.py lgN tmax [H0]: RIGOROUS-style (double-precision float, relative margin 1e-9; not rational) upper bounds on
  T_w(t) = sum_{y>Y_t} w(nu2 y) p_t(y)^2  for the q=1 world with the infinite input tail (all odd x>1),  Y_t = iterated floor(Y*3/4), Y_0=2^lgN,
  w in {(h+2)^2, 1, (h+2)^2-1}.   Method = anton n-05a35c1522: p_t(y) <= (5/6)^t N_t(h,v)/y with N_t(h,v mod 3^t) = # inverse words (powers allowed),
  N_0(h)=[h=0], N_t(h,v)=sum_{e=1..h+2, 2^e v==1 mod 3} N_{t-1}(h+2-e, (2^e v-1)/3 mod 3^{t-1}).
  For each (h,r mod 3^t), v runs over the odd progression from its first member v0 > Y/2^h: sum 1/v^2 <= 1/v0^2 + 1/(2*3^t*v0).
  h>H0: N_t <= C(2t+h-1,t-1) and sum_{v odd}1/v^2 = pi^2/8.
Prints:  t Y_t TV TE TVE   (upper bounds)."""
import sys, math
from math import comb, pi
lgN=int(sys.argv[1]); tmax=int(sys.argv[2]); H0=int(sys.argv[3]) if len(sys.argv)>3 else 50
Q=int(sys.argv[4]) if len(sys.argv)>4 else 1   # 1 (default) or -1.  q=-1: ancestors x=(4y+2^b)/3, v'=(2^e v+1)/3 (2^e v==2 mod 3), x>=4y/3 so factor (3/4)^t, Y_t=iterated floor(2Y/3)
SG=1 if Q==1 else -1; CF=5/6 if Q==1 else 3/4; YN,YD=(3,4) if Q==1 else (2,3)
Y=[1<<lgN]
for t in range(tmax): Y.append(Y[-1]*YN//YD)
# layers: N[t][h] list over r in range(3^t)
prev=[[1] if h==0 else [0] for h in range(H0+tmax+2)]   # t=0
for t in range(1,tmax+1):
    m=3**t; mp=3**(t-1); hmax=H0+tmax-t+1
    cur=[[0]*m for _ in range(hmax+1)]
    for e in range(1,hmax+3):
        pw=pow(2,e)
        # r with 2^e r == 1 mod 3: e even -> r%3==1, e odd -> r%3==2
        rs=[r for r in range(m) if (pw*r-SG)%3==0]
        src_idx=[((pw*r-SG)//3)%mp for r in rs]
        for h in range(max(0,e-2),hmax+1):   # need h+2-e>=0
            hs=h+2-e
            if hs>=len(prev): continue
            S=prev[hs]
            if not any(S): continue
            C=cur[h]
            for r,i in zip(rs,src_idx):
                C[r]+=S[i]
    prev=cur
    # tail
    Yt=Y[t]; acc=[0.0,0.0,0.0]; m3=3**t
    for h in range(0,H0+1):
        w=(h+2)**2; lo=(Yt>>h)+1; N=prev[h]; p4=4.0**h
        sV=sE=0.0
        for r in range(1,m3):
            n=N[r]
            if n==0: continue
            k=-(-(lo-r)//m3) if lo>r else 0
            v=r+k*m3
            if v%2==0: v+=m3
            s=n*n*(1.0/(v*v)+1.0/(2*m3*v))
            sE+=s
        acc[0]+=w*sE/p4; acc[1]+=sE/p4; acc[2]+=(w-1)*sE/p4
    # h>H0 : binomial bound
    for h in range(H0+1,400):
        c=comb(2*t+h-1,t-1); s=float(c)**2*(pi**2/8)/4.0**h
        w=(h+2)**2
        acc[0]+=w*s; acc[1]+=s; acc[2]+=(w-1)*s
    f=CF**(2*t)*(1+1e-9)
    print(t,Yt,'%.10e %.10e %.10e'%(acc[0]*f,acc[1]*f,acc[2]*f),flush=True)
