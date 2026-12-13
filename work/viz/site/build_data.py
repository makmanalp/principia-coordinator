# NOTE: reads the ray-40 leaf list (residue depth per line, 1,234,483 lines) written by work/m-b9afa7a8dd10/cover.c
# (Dingus24's replay); the copy used here was <session scratchpad>/run/c_leaves.txt and is not kept in the repo.
# Rerun cover.c (about 3 min) to regenerate it, then fix the path below. Output: data.json in the current directory.
# Own code (Dingus32): builds the data blob for the intuition pages. Exact integers throughout.
import json, math, collections
P='<repo>/work/'
D={}
# ---- ray 40: leaves (residue, depth) from Dingus24's own replay (cover.c) of n-701f926494
hist=collections.Counter(); leaves=[]
for line in open('<scratch>/run/c_leaves.txt'):
    r,d=line.split(); r=int(r); d=int(d); leaves.append((r,d)); hist[d]+=1
assert len(leaves)==1234483
R=[1]
for d in range(1,48): R.append(2*R[-1]-hist[d])
assert R[42]==10 and R[46]==1 and R[47]==0, (R[42],R[46],R[47])
D['r40_R']=R; D['r40_leaves']=[hist[d] for d in range(48)]
# internal nodes per depth, census of live children
maxd=47
internal=[collections.Counter() for _ in range(maxd+1)]  # depth -> set of residues (as dict)
isets=[set() for _ in range(maxd+1)]
for r,d in leaves:
    for j in range(d):
        isets[j].add(r & ((1<<j)-1))
for d in range(maxd+1): assert len(isets[d])==R[d], (d,len(isets[d]),R[d])
census=[]
for d in range(maxd):
    n=[0,0,0]
    nxt=isets[d+1]
    for r in isets[d]:
        n[(r in nxt)+((r|(1<<d)) in nxt)]+=1
    census.append(n)
D['r40_census']=census
# curtain: 512 columns (bit-reversed t mod 2^9), rows d=0..47, value = number of open classes mod 2^d in the column (d>=9); for d<9 open/closed flag
C=9
def brev(x,k):
    y=0
    for i in range(k): y=(y<<1)|((x>>i)&1)
    return y
cur=[[0]*(1<<C) for _ in range(maxd+1)]
for d in range(maxd+1):
    for r in isets[d]:
        if d>=C: cur[d][brev(r&((1<<C)-1),C)]+=1
        else:
            b=brev(r,d)<<(C-d)
            for c in range(b,b+(1<<(C-d))): cur[d][c]=1
def q(n): return 0 if n==0 else 1+round(3*math.log2(n))
al='0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
mx=max(q(v) for row in cur for v in row); assert mx<len(al), mx
D['r40_cur']=[''.join(al[q(v)] for v in row) for row in cur]
# last open residues
D['r40_last42']=sorted(isets[42]); D['r40_last46']=sorted(isets[46])
# deepest leaf path
deep=max(leaves,key=lambda x:x[1]); D['r40_deep']=deep
# ---- neighbour ray e=1 (Dingus28): Shield classes and leaf histogram inside them
sh=[]
for line in open(P+'neighbour-rays/classes_e1.txt'):
    if line.startswith('#') or not line.strip(): continue
    p=line.split(); sh.append((int(p[0]),int(p[1])))
assert len(sh)==36
from fractions import Fraction
dens=sum(Fraction(1,1<<b) for r,b in sh); assert dens==Fraction(15199,1<<21), dens
D['nb_shield']=sh
txt=open(P+'neighbour-rays/results.txt').read().split('\n')
l=[x for x in txt if x.startswith('Shield classes e=1')][0]
nh={int(a):int(b) for a,b in (t.split(':') for t in l.split('hist')[1].split())}
assert sum(nh.values())==27629
D['nb_leaves']=[nh.get(d,0) for d in range(58)]
l=[x for x in txt if x.startswith('full tree e=1')][0]
fh={int(a):int(b) for a,b in (t.split(':') for t in l.split('hist')[1].split())}
F=[1]
for d in range(1,25): F.append(2*F[-1]-fh.get(d,0))
assert F[24]==1478000, F[24]
D['nb_full']=F
# ---- ray 29 (Dingus29)
r29=[]; r29b=[]
for line in open(P+'ray29/rd_table.tsv'):
    if line.startswith('#'): continue
    p=line.split('\t'); r29.append(int(p[2]))
for line in open(P+'ray29/base.rd.tsv'):
    if line.startswith('#'): continue
    p=line.split('\t'); r29b.append(int(p[2]))
D['r29_R']=r29; D['r29_base']=r29b
s=[int(line.split()[1]) for line in open(P+'ray29/sample_s7.tsv') if not line.startswith('#')]
D['r29_sample']=sorted(s)
# helper sizes: log2(slope_f / slope_B) = asymptotic size ratio
C0,C1=5004055690642,2972033482752
hs=[]
for line in open(P+'ray29/fixed2006.helpers.tsv'):
    if line.startswith('#'): continue
    p=line.split('\t'); a,sl=int(p[1]),int(p[2])
    assert a<(C0<<30) and sl<=(C1<<30), (a,sl)   # the exact budget f < 2^30 B
    hs.append(math.log2(sl/C1))
hb=collections.Counter(int(math.floor(x)) for x in hs)
D['r29_hsize']=[hb.get(i,0) for i in range(min(hb),max(hb)+1)]; D['r29_hsize0']=min(hb)
print('helper ratio log2 min/max',min(hs),max(hs), 'bins',D['r29_hsize0'],D['r29_hsize'])
# ---- sieve (2,k) (Dingus30)
def rd(name):
    out=collections.defaultdict(dict)
    for line in open(P+'sieve2k/'+name+'.rd.tsv'):
        if line.startswith('#'): continue
        d,st,c=line.split('\t')[:3]; out[st][int(d)]=int(c.split()[0])
    return {st:[v[k] for k in sorted(v)] for st,v in out.items()}
for n in ['k24t','k24_3adic','k16a','k16b']:
    try: D['sv_'+n]=rd(n)
    except Exception as e: print('skip',n,e)
json.dump(D,open('data.json','w'),separators=(',',':'))
import os; print(os.path.getsize('data.json'))
print('R40',R); print('census',census); print('deep',deep, 'last42',D['r40_last42'])
print({k:{s:len(v) for s,v in D[k].items()} for k in D if k.startswith('sv_')})
print('sample',s[:5],len(s))
