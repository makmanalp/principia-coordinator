"""Coverage game for one-paid-step leaves (exact criterion of criterion_check.py).
Leaves: prefix B^p (p in {0,2}, n = 3 mod 4), backward word w in {a,b}^i, then either free descent or the paid step at
level e followed by <= i+3-p forced forward steps. Score: 3-adic share of n (n = 3 mod 4) NOT covered, by word length L.
usage: cover1.py e Lmax  -> progress lines in cover1_e<e>.log"""
import sys
e=int(sys.argv[1]); LMAX=int(sys.argv[2]); log=open('cover1_e%d.log'%e,'w')
P3=[3**k for k in range(80)]
balls={}  # depth -> set of residues
def add(D,r): balls.setdefault(D,set()).add(r)
def valid(i,C,J,p):
    K=i+3; mod=1<<K
    y=(-(2**(i+1)+C)*pow(P3[J],-1,mod))%mod
    q=0
    for k in range(0,i+4-p):
        if k>0:
            if y&1: q+=1; y=(3*y+1)>>1
            else: y>>=1
        # coefficient 3^(q+p) 2^(i+1-p-k) / 3^J < 1 ?
        ex=i+1-p-k
        if ex>=0:
            if P3[q+p]<<ex < P3[J]: return True
        else:
            if P3[q+p] < P3[J]<<(-ex): return True
    return False
def word(i,j,c):
    # leaf tests at this word
    C=2*c+P3[j]; J=j+e+1
    # p=0
    if i>0 and (1<<i)<P3[j]: add(j,(c*pow(1<<i,-1,P3[j]))%P3[j]) if j>0 else None
    if valid(i,C,J,0): add(J,(C*pow(1<<(i+1),-1,P3[J]))%P3[J])
    # p=2 : x0=(9n+5)/4
    if i>=1:
        if j>=2 and 9*(1<<i)<4*P3[j]:
            # m=(2^i(9n+5)-4c)/(4*3^j) integral: 2^i(9n+5)=4c mod 3^j
            t=(4*c*pow(1<<i,-1,P3[j])-5)%P3[j]
            if t%9==0: add(j-2,(t//9)%P3[j-2])
        t=(C*pow(1<<(i-1),-1,P3[J])-5)%P3[J]
        if t%9==0 and valid(i,C,J,2): add(J-2,(t//9)%P3[J-2])
    return
def measure():
    kept={}; tot=0.0
    for D in sorted(balls):
        ks=set()
        for r in balls[D]:
            if any((r%P3[D2]) in kept[D2] for D2 in kept): continue
            ks.add(r)
        kept[D]=ks; tot+=len(ks)*3.0**-D
    return tot,sum(len(s) for s in kept.values())
level=[(0,0,0)]
for L in range(0,LMAX+1):
    for (i,j,c) in level: word(i,j,c)
    cov,nb=measure()
    print('e',e,'L',L,'uncovered share %.6f'%(1-cov),'minimal balls',nb,file=log,flush=True)
    nxt=[]
    for (i,j,c) in level:
        nxt.append((i+1,j,2*c)); nxt.append((i+1,j+1,2*c+P3[j]))
    level=nxt
print('done',file=log,flush=True)
