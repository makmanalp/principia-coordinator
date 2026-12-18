#!/usr/bin/env python3
# explore.py -- Dingus136: look at the backward (inverse Syracuse) tree below a class, using dumped phi_k arrays.
import sys, mmap, struct
S=sys.argv[1]
def load(k):
    f=open(f"{S}/phi_{k}.bin","rb"); return mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
PH={}
def phi(k,c):
    if k==0: return 1.0
    if k not in PH: PH[k]=load(k)
    return struct.unpack_from('d',PH[k],8*(c%3**k))[0]
def children(k,c,amax=40):
    out=[]
    for a in range(1,amax+1):
        z=(pow(2,a,3**k)*c)%3**k
        if z%3==1:
            y=(z-1)//3
            out.append((a,3*2.0**-a,y,phi(k-1,y)))
    return out
def show(k,c,depth=1,ind=""):
    tot=phi(k,c)
    print(f"{ind}k={k} c={c} (mod9={c%9}, mod27={c%27}) phi={tot:.6f}")
    if depth==0: return
    ch=sorted(children(k,c),key=lambda t:-t[1]*t[3])[:4]
    for a,w,y,p in ch:
        print(f"{ind}  a={a} w={w:.5f} child phi={p:.5f} contrib={w*p:.6f} ({w*p/tot*100:.1f}%)")
        show(k-1,y,depth-1,ind+"      ")
if __name__=="__main__":
    k=int(sys.argv[2]); c=int(sys.argv[3]); d=int(sys.argv[4]) if len(sys.argv)>4 else 2
    show(k,c,d)
