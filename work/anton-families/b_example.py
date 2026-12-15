#!/usr/bin/env python3
# Task 3: SCALED-DOWN replica of the pages 9-10 construction of n-39b0d00267 (p=65536 -> p=PP, groups of 16 kept, 4096 groups/block -> PP/16).
# Checks: all blocks distinct, word primitive, H<1, EVERY divisor d of K (d>=16, K/d>=2) and EVERY cut offset: do the blocks share a common prefix
# of length d-r (cyclically placed) with r<=d/16?  And exact cycle test in 3x+1.  Needs numpy.  The real p=65536/g~2^30000 word cannot be built.
import sys, math, random
from fractions import Fraction
from b_clocks import logs, cf, convs
PP=int(sys.argv[1]) if len(sys.argv)>1 else 256
GMIN=int(sys.argv[2]) if len(sys.argv)>2 else 300
rnd=random.Random(7)
ln2,ln3=logs(3000)
cand=[(N,g) for N,g in convs(cf(PP*ln3,ln2,60)) if g>=GMIN and N%2==1 and N*ln2>g*PP*ln3 and math.gcd(g*PP,N)==1]
N,g=cand[0]; K=g*PP; print(f"p={PP} g={g} N={N} K={K} gcd(K,N)=1; 0<N ln2-K ln3 <1/g: {0<(N*ln2-K*ln3)<(1<<3000)//g}")
G=PP//16; q=Fraction(N,g)
qi=[ (( (i+1)*N)//g - (i*N)//g) for i in range(g)]
word=[0]*K
Uq=int(q)//4   # prefix total target (paper: floor(q/4) over the first quarter of groups)
def group_arrangement(total):   # random 16 gaps in {1,2} with given total (16..32)
    twos=total-16; a=[1]*16
    for i in rnd.sample(range(16),twos): a[i]=2
    return a
fq=int(q)
cum_f=[ (j*fq)//G for j in range(G+1)]
prefG=G//4
pref=[]
for j in range(prefG): pref+=group_arrangement(cum_f[j+1]-cum_f[j])
U=sum(pref)
for i in range(g):
    tail=[]; used=U; 
    # remaining groups: cumulative targets floor(j*qi/G) relative, keep block total qi
    for j in range(prefG,G):
        t=(j+1)*qi[i]//G - j*qi[i]//G
        tail+=group_arrangement(t)
    # adjust: prefix actual total U vs cumulative at prefG for this qi
    diff=qi[i]-U-sum(tail)
    # fix mismatch by flipping 1<->2 in tail
    k=0
    while diff!=0 and k<10*len(tail):
        j=rnd.randrange(len(tail))
        if diff>0 and tail[j]==1: tail[j]=2; diff-=1
        elif diff<0 and tail[j]==2: tail[j]=1; diff+=1
        k+=1
    assert diff==0
    word[i*PP:(i+1)*PP]=pref+tail
# marks: gap 3 at {0} U {2^j <= K/4}; keep totals by turning 2s into 1s in the first prefG groups of the affected block
marks={0}; j=0
while (1<<j)<=K//4: marks.add(1<<j); j+=1
byblock={}
for m in sorted(marks): byblock.setdefault(m//PP,[]).append(m)
for b,ms in byblock.items():
    add=0
    for m in ms: add+=3-int(word[m]); word[m]=3
    # lower 'add' unmarked twos in first quarter of block
    idx=[b*PP+t for t in range(PP//4) if word[b*PP+t]==2]
    assert len(idx)>=add, (b,add,len(idx))
    for t in idx[:add]: word[t]=1
print("affected blocks:",len(byblock),"total marks:",len(marks))
assert sum(word)==N, (sum(word),N)
blocks=[bytes(word[i*PP:(i+1)*PP]) for i in range(g)]
print("blocks distinct:",len(set(blocks))==g)
# H<1 check: partial sums deviation
hh=[Fraction(0)]
for i in range(g): hh.append(hh[-1]+qi[i]-q)
hh=hh[:g]; H=max(hh)-min(hh)
print("H (range of cumulative deviations) =",float(H),"; q-p =",float(q-PP))
# prefix test at every divisor d>=16 and every cut
def minspan(bad,d):
    if not bad: return 0
    if len(bad)==1: return 1
    gp_=[bad[i+1]-bad[i] for i in range(len(bad)-1)]+[bad[0]+d-bad[-1]]
    return d-max(gp_)+1
res=[]
wb=bytes(word)
for d in range(16,K//2+1):
    if K%d: continue
    rows=[wb[i:i+d] for i in range(0,K,d)]; r0=rows[0]
    badset=set()
    for row in rows[1:]:
        if row!=r0: badset.update(t for t in range(d) if row[t]!=r0[t])
    bad=sorted(badset); r=minspan(bad,d); res.append((r/d,d,r))
res.sort(); print(f"divisors d in [16,K/2]: {len(res)}; smallest r/d = {res[0][0]:.3f} (d={res[0][1]}, r={res[0][2]}); need <= 1/16=0.0625 to meet the hypothesis -> test defeated at every cut: {res[0][0]>1/16}")
# d<16 trivial: theorem needs p>=16
# exact cycle test in 3x+1 (world d=1): fixed point of the gap word
E=0; acc=0
for e in word:
    acc=acc*3+(1<<E); E+=e
den=(1<<N)-3**K
print("den>0:",den>0," den | num (necessary for a cycle):",acc%den==0)
# tester control: blocks differing only in the last gap must be detected as r=1
base=[1,2]*8; cw=base+[1]+base+[2]+base+[1]; d=17; rows=[bytes(cw[i:i+d]) for i in range(0,len(cw),d)]
bad=sorted({t for r_ in rows[1:] for t in range(d) if r_[t]!=rows[0][t]}); print("control (single free end gap): r =",minspan(bad,d),"d =",d)
