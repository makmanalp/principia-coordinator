"""Share of n (3-adic, n = 3 mod 4) covered for level e by DIRECT one-paid descent: a backward word w (after prefix B^p, p in {0,2})
reaching m with 3^(e+1) | 2m-1 and v=(2m-1)/3^(e+1) < n (no forward steps after the paid step), plus free backward descents.
Every such ball is a proved all-e leaf (paid-descent lemma). usage: direct.py Lmax e1 e2 ..."""
import sys
LMAX=int(sys.argv[1]); P3=[3**k for k in range(90)]
for e in map(int,sys.argv[2:]):
    balls={}; free={}
    def add(d,D,r): d.setdefault(D,set()).add(r)
    level=[(0,0,0)]
    for L in range(LMAX+1):
        for (i,j,c) in level:
            C=2*c+P3[j]; J=j+e+1
            if j>0 and (1<<i)<P3[j]: add(free,j,(c*pow(1<<i,-1,P3[j]))%P3[j])
            if (1<<(i+1))<P3[J]: add(balls,J,(C*pow(1<<(i+1),-1,P3[J]))%P3[J])
            if i>=1:
                if j>=2 and 9*(1<<i)<4*P3[j]:
                    t=(4*c*pow(1<<i,-1,P3[j])-5)%P3[j]
                    if t%9==0: add(free,j-2,(t//9)%P3[j-2])
                if 9*(1<<(i-1))<P3[J]:
                    t=(C*pow(1<<(i-1),-1,P3[J])-5)%P3[J]
                    if t%9==0: add(balls,J-2,(t//9)%P3[J-2])
        level=[x for (i,j,c) in level for x in ((i+1,j,2*c),(i+1,j+1,2*c+P3[j]))]
        # prune words that can never be direct again is not attempted (exact enumeration)
    def measure(dicts):
        allb={}
        for d in dicts:
            for D,s in d.items(): allb.setdefault(D,set()).update(s)
        kept={}; tot=0.0
        for D in sorted(allb):
            ks={r for r in allb[D] if not any((r%P3[D2]) in kept[D2] for D2 in kept)}
            kept[D]=ks; tot+=len(ks)*3.0**-D
        return tot
    print('e',e,'L<=',LMAX,'free share %.4f'%measure([free]),'free+direct paid share %.4f'%measure([free,balls]),flush=True)
