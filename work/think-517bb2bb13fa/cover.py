# Exact coverage of the CheapSix index population of b59049_36992, caller gate 10, by
#  mode 'direct': one same-book helper gate whose lower/upper arms meet C's lower/upper arms (Paid clause 3)
#  mode 'chain' : graph on the 17 chain nodes n_0..n_16; edges = affordable gates (purchase below C) + orbit merges
# usage: cover.py <popclasses.json> <mode> <D> <out.json> [gateset]
import sys,json
sys.path.insert(0,'<repo>/work/think-517bb2bb13fa')
sys.setrecursionlimit(10000)
from dy import *
from gates import *
pop=Trie()
for r,k in json.load(open(sys.argv[1])): add(pop,r,k)
mode=sys.argv[2]; D=int(sys.argv[3]); K=max(D,29)
AFF=[1,3,4,5,7,8,9,11,12]
if len(sys.argv)>5: AFF=[int(x) for x in sys.argv[5].split(',')]
N0=nodes()
FULL=Trie(); FULL.full=True
def popcount(p,m): return count(p,m,K)
def find(par,x):
    while par[x]!=x: x=par[x]
    return x
def covered(st):
    if mode=='direct':
        e=lambda a,b: st[a]==st[b]
        if 9 in AFF and e(9,11): return 9
        if 11 in AFF and e(10,12): return 11
        if 8 in AFF and e(9,11) and e(8,10): return 8
        if 7 in AFF and e(7,11) and e(8,10): return 7
        if 12 in AFF and e(12,11) and e(13,10): return 12
        return None
    if mode=='cross':   # direct, either orientation
        e=lambda a,b: st[a]==st[b]
        for g in AFF:
            if g==10: continue
            if (e(g,10) and e(g+1,11)) or (e(g,11) and e(g+1,10)): return g
        return None
    par=list(range(17))
    for g in AFF: par[find(par,g)]=find(par,g+1)
    seen={}
    for i in range(17):
        if st[i] in seen: par[find(par,i)]=find(par,seen[st[i]])
        else: seen[st[i]]=i
    return 1 if find(par,10)==find(par,11) else None
stats={'nodes':0}; unc=[]; cov=[]; bygate={}
def rec(m,r,st,p):
    stats['nodes']+=1
    g=covered(st)
    if g is not None:
        c=popcount(p,m); cov.append((r,m,c)); bygate[g]=bygate.get(g,0)+c; return c
    if m==D:
        unc.append((r,m,popcount(p,m))); return 0
    tot=0
    for b in (0,1):
        q=FULL if p.full else p.ch[b]
        if q is None: continue
        ns=[]
        for v,s in st:
            v+=s*b
            ns.append((v>>1,s) if v&1==0 else ((3*v+1)>>1,3*s))
        tot+=rec(m+1,r|(b<<m),ns,q)
    return tot
tot=rec(0,0,N0,pop)
P=popcount(pop,0)
print('mode',mode,'D',D,'gates',AFF,'covered',tot,'of',P,'at resolution 2^%d'%K,'uncovered',P-tot,'DFS nodes',stats['nodes'],'covering classes',len(cov),'uncovered leaves',len(unc),'bygate',bygate)
json.dump({'cov':cov,'unc':unc,'K':K},open(sys.argv[4],'w'))
