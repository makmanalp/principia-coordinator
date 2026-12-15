import sys, math, glob, re
from fractions import Fraction
rho=math.log2(3); al=1/rho
H2=lambda p:-p*math.log2(p)-(1-p)*math.log2(1-p)
th=H2(al); A=math.log(al/(1-al),3); c=2/(rho*rho*math.log(2))
d0=(3*0.9949+0.999981)/4
print("theta=%.9f A=%.6f c=%.4f d0=%.8f  note exponent at 4/3: %.9f"%(th,A,c,d0, th-(d0-th)/3))
print("heuristic 1-(1-theta)C at C=4/3: %.6f ; at 1.508: %.6f ; at 1.515: %.6f"%(1-(1-th)*4/3,1-(1-th)*1.508,1-(1-th)*1.515))
# thresholds
for b,h,d,S in ((2,18,0.999981,0.00001133736),(3,15,0.9949,0.005932466)):
    r=b**(1-d); z=(1-d)*math.log(b)
    print("b=%d h=%d: (r-1)r^(h-1)=%.11g  z(1+z)^(h-1)=%.11g  S_h claimed<=%.11g ok=%s"%(b,h,(r-1)*r**(h-1),z*(1+z)**(h-1),S,S<=z*(1+z)**(h-1)))
# W(n): words with 3^{j_i} > 2^i for all i<=n
NMAX=80
W=[1]; cur={0:1}
for i in range(1,NMAX+1):
    nxt={}
    for j,v in cur.items():
        for jj in (j,j+1):
            if 3**jj>2**i: nxt[jj]=nxt.get(jj,0)+v
    cur=nxt; W.append(sum(cur.values()))
print("W(n) local exponent: ",["%d:%.4f"%(n,math.log2(W[n]/W[n-8])/8) for n in (24,40,56,72,80)])
def load(f):
    d={}
    for line in open(f):
        p=line.split()
        if p[0]=='K': continue
        d[int(p[0])]=(int(p[1]),int(p[2]))
    return d
for q in (1,5,-1):
    print("q=%d:  K | C: N_note(survive floor(CK) steps)  N/model  [log2(N)/K]  ; Hughes fixed-height N_B"%q)
    for K in range(12,36,2):
        try: d=load("out_%d_%d.txt"%(K,q))
        except Exception: continue
        if len(d)<2*K: continue
        row=[]
        for C in (1,7/6,4/3,1.515,2):
            u=int(math.floor(C*K+1e-9)); N,NB=d[u]
            model=Fraction(2**K*W[u],2**u) if u>=K else W[u]*2**(K-u)
            row.append("C=%.3f u=%d N=%d N/mod=%.3f e=%.4f NB=%d"%(C,u,N,N/float(model),math.log2(N)/K,NB))
        print(K," | ".join(row))
