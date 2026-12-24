# Check of the toggle lemma: the most popular differences of A_k and B_l are single-toggle translations.
# stdlib; generators imported from top.py's definitions (own code).
import sys, math
from collections import Counter
exec(open('top.py').read().split("k,l,du,dv=")[0])
k,l=int(sys.argv[1]),int(sys.argv[2])
M2,M3=1<<k,3**l
A=gen_a(k); B=gen_b(l)
rA=Counter((a-a2)%M2 for a in A for a2 in A); rB=Counter((b-b2)%M3 for b in B for b2 in B)
famA={}
for j in range(1,l+3):
    inv=pow(3,-j,M2)
    for s in range(0,k):
        for sg in (1,-1):
            famA.setdefault(sg*(1<<s)*inv%M2,(sg,s,j))
famB={}
for i in range(0,l):
    for t in range(-2*l-4,2*l+4):
        for sg in (1,-1):
            famB.setdefault(sg*3**i*pow(2,t,M3)%M3,(sg,i,t))
for name,r,fam,n in (("A",rA,famA,len(A)),("B",rB,famB,len(B))):
    top=sorted(((c,d) for d,c in r.items() if d),reverse=True)[:40]
    hit=sum(1 for c,d in top if d in fam)
    print(f"{name}: |S|={n}; of the 40 most popular nonzero differences {hit} are single toggles; top 6:")
    for c,d in top[:6]: print("   r/|S|=%.4f"%(c/n), "d=",d, "toggle (sign, s, j) or (sign, i, t):",fam.get(d))
    tot=sum(c*c for d,c in r.items()); print(f"   energy={tot} = |S|^{math.log(tot)/math.log(n):.3f}; share of energy in d=0: {n*n/tot:.3f}; in single toggles: {sum(c*c for d,c in r.items() if d in fam)/tot:.3f}")
