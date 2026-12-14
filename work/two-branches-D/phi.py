#!/usr/bin/env python3
# phi.py -- Syracuse measure mu_k on Z/3^k (law of sum_{i=1..k} 3^(i-1) 2^-(a_1+..+a_i), a_i geometric(1/2))
# and the model prediction for first-entry masses along a chain (Dingus63, part m-140e46d867e7).
# phi_k(rho) = 3^k mu_k(rho mod 3^k).  Model (Hoped): D_odd(p) ~ 2*phi(p/d) / (p*ln(4/3)) in world 3x+d.
import sys, math, pickle, os
def mu(k, cache={}):
    if k in cache: return cache[k]
    m=[1.0]
    for j in range(1,k+1):
        M=3**j; Mp=3**(j-1); new=[0.0]*M
        for y in range(M):
            if y%3==0: continue
            t=y; w=1.0; acc=0.0
            for a in range(1,81):
                t=(2*t)%M; w*=0.5
                if t%3==1: acc+=w*m[((t-1)//3)%Mp]
            new[y]=acc
        m=new
    cache[k]=m; return m
def phi(k, p, d=1):
    M=3**k; rho=(p*pow(d,-1,M))%M
    return M*mu(k)[rho]
if __name__=="__main__":
    k=int(sys.argv[1])
    m=mu(k); M=3**k
    units=[M*v for y,v in enumerate(m) if y%3]
    print("k",k,"sum",sum(m),"mean phi over units",sum(units)/len(units),"min",min(units),"max",max(units))
    for kk in range(1,k+1):
        mm=mu(kk); MM=3**kk; u=[(MM*v,y) for y,v in enumerate(mm) if y%3]
        print(kk,"min %.5f at %d   max %.4f at %d"%(min(u)+max(u)))
