# tab.py: 8-pattern table on (x, 5x+1, 7x-2) from pat output: observed frequency vs rho^r (1-rho)^s, rho = mean marginal.
import sys
def load(path):
    L=open(path).read().split('\n'); N=None; bits={}
    for ln in L:
        if ln.startswith('N '): N=int(ln.split()[1])
        if ln.startswith('bit'):
            t=ln.split(); bits[int(t[1])]=list(map(int,t[3:19]))
    return N,bits
def row(path,bit,name):
    N,bits=load(path); c=bits[bit]
    m=[sum(v for i,v in enumerate(c) if (i>>g)&1)/N for g in range(3)]
    rho=sum(m)/3
    out=[]
    for pat in range(8):
        obs=sum(v for i,v in enumerate(c) if (i&7)==pat)/N
        r=bin(pat).count('1'); pred=rho**r*(1-rho)**(3-r)
        out.append("%s%s%s %.5f/%.5f"%("H" if pat&1 else "M","H" if pat&2 else "M","H" if pat&4 else "M",obs,pred))
    print("%s rho=%.4f | "%(name,rho)+" | ".join(out))
for a in sys.argv[1:]:
    path,bit,name=a.split(':'); row(path,int(bit),name)
