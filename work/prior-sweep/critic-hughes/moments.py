# Floating-point recomputation (NOT an enclosure) of the note's fourth-moment constants.
import numpy as np, math, sys
al=1/math.log2(3)
def M_of(f):
    F=np.fft.rfft(f); n=len(f)
    p=np.abs(F)**4
    # rfft holds xi=0..n//2 ; double the non-self-conjugate ones
    tot=2*p.sum()-p[0]
    if n%2==0: tot-=p[-1]
    return float(tot)
# binary: f_j(i) = (al if i odd else 1-al) * f_{j-1}(T(i) mod 2^{j-1})
f=np.array([1.0]); Mb=[1.0]
for j in range(1,21):
    i=np.arange(2**j,dtype=np.int64)
    Ti=np.where(i&1,(3*i+1)//2,i//2)%(2**(j-1))
    f=np.where(i&1,al,1-al)*f[Ti]
    Mb.append(M_of(f))
    if j>=15: print("binary j=%d sum f=%.12f M_j=%.12f S_j=%.11g"%(j,f.sum(),Mb[j],Mb[j]-Mb[j-1]))
# ternary
g=np.array([1.0]); Mt=[1.0]
JMAX=int(sys.argv[1]) if len(sys.argv)>1 else 15
a=1-al
for j in range(1,JMAX+1):
    N=3**j; L=2*3**(j-1)
    inv2=(N+1)//2
    # orbit y_t = 2^{-t} mod N by doubling
    y=np.array([1],dtype=np.int64); step=inv2
    while len(y)<L:
        y=np.concatenate([y,(y*step)%N]); step=(step*step)%N
    y=y[:L]
    h=np.where(y%3==1, g[((y-1)//3)%(3**(j-1))], 0.0)   # h(y_t)
    # u_t = al * sum_{s>=1} a^{s-1} h(y_{t-s}) (cyclic in t)
    u=np.zeros(L); w=al
    reps=80
    for s in range(1,reps+1):
        u+=w*np.roll(h,s); w*=a
    gn=np.zeros(N); gn[y]=u
    g=gn
    Mt.append(M_of(g))
    if j>=11 or j<=3: print("ternary j=%d sum f=%.12f M_j=%.12f S_j=%.11g"%(j,g.sum(),Mt[j],Mt[j]-Mt[j-1]))
def chk(M,b,name):
    worst=1e9
    for t in range(1,len(M)):
        for h in range(1,t+1):
            S=M[h]-M[h-1]
            worst=min(worst,(M[t-1]+S*M[t-h])-M[t])
    print(name,"min over t,h of M_{t-1}+S_h M_{t-h}-M_t = %.3e (>=0 means recursion holds on range)"%worst)
    for h in range(max(2,len(M)-6),len(M)):
        S=M[h]-M[h-1]
        lo,hi=0.0,1.0
        for _ in range(200):
            z=(lo+hi)/2
            if z*(1+z)**(h-1)<S: lo=z
            else: hi=z
        print("  %s h=%d S_h=%.9g ratio S_h/S_{h-1}=%.4f best d=%.7f"%(name,h,S,S/(M[h-1]-M[h-2]),1-hi/math.log(b)))
chk(Mb,2,"binary"); chk(Mt,3,"ternary")
