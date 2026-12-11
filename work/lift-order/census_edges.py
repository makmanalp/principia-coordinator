import re,glob,itertools
from collections import defaultdict,Counter
D='<repo>/work/think-046038e8269f/'
def v2(x):
    n=0
    while x%2==0: x//=2;n+=1
    return n
def cl(c):
    if c%288==244: return '224h%d'%v2(56+72*((c-244)//288))
    if c%144==91: return '303h%d'%v2(3*c-1)
    if c%288==82:
        h=(c-82)//288; return '314o%dc%d'%(v2(46+162*h),v2(56+216*h))
    return 'off'
def fam(s): return '314' if s.startswith('314') else s
def parse(w): return ''.join(m*int(k) for m,k in re.findall(r'([FEONU])(\d+)',w))
def trace(i,c,e,word):
    sites=[]
    for m in word:
        if m=='F':
            assert i>=1
            if e%2==0: i,e=i-1,e//2
            else: i,c,e=i-1,c+1,(3*e+1)//2
        elif m=='E': i,e=i+1,2*e
        elif m=='O': assert (2*e-1)%3==0; i,c,e=i+1,c-1,(2*e-1)//3
        elif m=='N': assert (e+1)%9==0; c,e=c-2,(e+1)//9; sites.append((i,c,e))
        elif m=='U': sites.append((i,c,e)); c,e=c+2,9*e-1
    return (i,c,e),sites
def ucls(i,c,e):
    s={cl(e+2**i*3**c*z) for z in range(40)}
    return s.pop() if len(s)==1 else 'mixed'
edges=defaultdict(Counter); ratio=defaultdict(list); nwords=Counter(); fails=0
files=sorted(glob.glob(D+'census_*.txt'))+sorted(glob.glob(D+'ch_*.txt'))
for f in files:
    for line in open(f):
        if not line.startswith('OK'): continue
        head,wb,w9=line.split('|')
        p=head.split()
        if 'ch_' in f: a,r=int(p[2]),int(p[3])
        else: a,r=int(p[1]),int(p[2])
        try:
            e1,s1=trace(a,3,r,parse(wb)); e2,s2=trace(a,5,9*r-1,parse(w9))
            assert e1==e2
        except AssertionError: fails+=1; continue
        cb=ucls(a,3,r); fb=fam(cb) if not cb.startswith('224') else cb
        nwords[fb]+=1
        fs=set()
        for (i,c,e) in s1+s2:
            cs=ucls(i,c,e); fs.add(fam(cs))
            ratio[fb].append(3**c/2**(a-i)/27 if False else None)
        for x in fs: edges[fb][x]+=1
        if not fs: edges[fb]['(gate-free)']+=1
print('fails',fails)
for fb in sorted(nwords):
    print(fb,'words',nwords[fb],dict(edges[fb].most_common()))

import sys
sys.path.insert(0,D)
import importlib.util
spec=importlib.util.spec_from_file_location('price',D+'price.py'); P=importlib.util.module_from_spec(spec); spec.loader.exec_module(P)
R={'224h3','224h4','224h5','224h6','224h7','303h4'}
def inR(c):
    if c in R: return True
    m=re.match(r'314o(\d+)c(\d+)',c)
    return bool(m) and int(m[1])<6 and int(m[2])<7
def kcur(n):
    k=P.coef(n)
    return k*57 if n%288 in (244,82) else k
stat=defaultdict(lambda:[0,0,0])  # words, R-only, R-only & descending at current rank
for f in files:
    for line in open(f):
        if not line.startswith('OK'): continue
        head,wb,w9=line.split('|'); p=head.split()
        a,r=(int(p[2]),int(p[3])) if 'ch_' in f else (int(p[1]),int(p[2]))
        e1,s1=trace(a,3,r,parse(wb)); e2,s2=trace(a,5,9*r-1,parse(w9))
        cb=ucls(a,3,r); fb='314' if cb.startswith('314') else cb
        if not inR(cb) : continue
        st=stat[fb]; st[0]+=1
        sites=s1+s2
        if all(inR(ucls(*s)) for s in sites):
            st[1]+=1
            ok=True
            for z in [0,1,2,7,1000,10**30]:
                B=r+2**a*27*z
                for (i,c,e) in sites:
                    n=e+2**i*3**c*z
                    if not kcur(n)*n<kcur(B)*B: ok=False
            if ok: st[2]+=1
print('caller: words, helpers all in R (no 303h5/closed/off), and still W-descending at current rank (x57 on 224/314)')
for k in sorted(stat): print(k,stat[k])

tot=Counter()
for f in files:
    for line in open(f):
        if not (line.startswith('OK') or line.startswith('NO')): continue
        p=line.split('|')[0].split()
        a,r=(int(p[2]),int(p[3])) if 'ch_' in f else (int(p[1]),int(p[2]))
        cb=ucls(a,3,r); fb='314' if cb.startswith('314') else cb
        if inR(cb): tot[fb]+=1
print('sampled classes per caller (OK+NO):',dict(tot))
# witness: Dimwit2 Thm2 helpers and Theorem A G in H5paid?
t5=open('<repo>/work/lift-order/n-7b128aac51.txt').read()
leaves=[(int(r),2**int(d)) for r,d in re.findall(r'- k≡(\d+) \(2\^(\d+)\)',t5)]
def paid5(c):
    if c%576!=523: return False
    k=(c-523)//576
    return any(k%m==r for r,m in leaves)
import random
def frac(fn,N=4000):
    return sum(paid5(fn(z)) for z in range(N))/N
B=lambda z:2**39*9*z+4257269697115
n1=lambda z:(3**15*B(z)+51701239)//2**24
n2=lambda z:(3**17*B(z)+1354503599)//2**27
G=lambda z:9*2**39*z-53
print('Thm2 n1 303 class',ucls(15,17,n1(0)) if False else cl(n1(0)),'paid share',frac(n1))
print('Thm2 n2 class',cl(n2(0)),'paid share',frac(n2))
print('ThmA G class',cl(G(1)),'paid share',sum(paid5(G(z)) for z in range(1,4001))/4000)
def leafof(c):
    k=(c-523)//576
    return [(r,m) for r,m in leaves if k%m==r]
print('n1 leaf',{tuple(leafof(n1(z))[0]) for z in range(200)})
print('n2 leaf',{tuple(leafof(n2(z))[0]) for z in range(200)})
print('G leaf',{tuple(leafof(G(z))[0]) for z in range(1,200)})
