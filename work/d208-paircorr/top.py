# top joint popular differences in a twisted world; stdlib; sets generated independently of pc.c
import sys, math
from collections import Counter
SIG=math.log2(3)
def gen_a(k):
    out=[]
    for r in range(1,1<<k,2):
        y=r; s=0; j=0; lo=hi=0.0; good=True
        while True:
            t=3*y+1; e=(t&-t).bit_length()-1
            if s+e>k-1: break
            s+=e; y=t>>e; j+=1; d=j*SIG-s; lo=min(lo,d); hi=max(hi,d)
            if not (lo>-1 and hi<1): good=False; break
        if good: out.append(r)
    return out
def gen_b(l):
    mod=3**l; inv2=pow(2,-1,mod); out=set(); st=[(0,0,0.0,0.0,0)]
    while st:
        i,s,lo,hi,z=st.pop()
        if i==l: out.add(z); continue
        zz=(3*z+1)%mod; e=0
        while True:
            e+=1; zz=zz*inv2%mod; d=(i+1)*SIG-(s+e); nlo=min(lo,d); nhi=max(hi,d)
            if not (nlo>-1 and nhi<1):
                if d<lo or d<=-1: break
                continue
            st.append((i+1,s+e,nlo,nhi,zz))
    return sorted(out)
k,l,du,dv=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
M2,M3=1<<k,3**l
A=[a*du%M2 for a in gen_a(k)]; B=[b*dv%M3 for b in gen_b(l)]
rA=Counter(); rB=Counter()
for a in A:
    for a2 in A: rA[(a-a2)%M2]+=1
for b in B:
    for b2 in B: rB[(b-b2)%M3]+=1
X=M2; P=0; top=[]
for dA,ra in rA.items():
    for d in (dA,dA-M2):
        if d==0: continue
        rb=rB.get(d%M3,0)
        if rb:
            P+=ra*rb
            if ra*rb>0.002*len(A)*len(B): top.append((ra*rb,d,ra,rb))
top.sort(reverse=True)
print(f"|A|={len(A)} |B|={len(B)} P={P}  sum of listed tops={sum(t[0] for t in top)}")
for t in top[:25]:
    d=t[1]; v2=(d&-d).bit_length()-1; v3=0; x=abs(d)
    while x%3==0: x//=3; v3+=1
    print(f"d={d} v2={v2} v3={v3} rA/|A|={t[2]/len(A):.3f} rB/|B|={t[3]/len(B):.3f} share of |E|={t[0]/len(A)/len(B):.4f}")
