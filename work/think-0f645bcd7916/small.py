# Exact check below K=196609: parents B=10+144k whose arm cannot reach 1 inside [1,B^2] (necessary for not Join(B,B^2)),
# with the exit state e, whether the other arm shares it, and all family-level purchase endpoints in C(e).
K=196609
def run(x,M):
    v=x;j=0
    while v!=1:
        n=(3*v+1)//2 if v&1 else v//2
        if n>M: return ('exit',j,v)
        v=n;j+=1
    return ('one',j,1)
for B in range(10,K,144):
    M=B*B
    r=[run(B,M),run(9*B-1,M)]
    if r[0][0]=='one' and r[1][0]=='one': continue
    cands=[]
    for arm in (0,1):
        if r[arm][0]!='exit': continue
        e=r[arm][2]
        for c in range(10,B,144):
            for z in (c,9*c-1):
                rr=run(z,M)
                if rr[0]=='exit' and rr[2]==e: cands.append((c,z))
    print("B=%d k=%d lower=%s upper=%s merger=%s family-level purchase endpoints in C(e): %s"%(B,(B-10)//144,r[0],r[1],r[0][0]=='exit' and r[1][0]=='exit' and r[0][2]==r[1][2],cands))
