import re,sys
from fractions import Fraction as F
from collections import defaultdict
W='<repo>/work/lift-order/'
def v2(x):
    n=0
    while x%2==0: x//=2;n+=1
    return n
def cls(a,b):
    # class of a+b k uniformly; verify on constant and stable over a few k
    out=set()
    for k in range(0,64):
        c=a+b*k
        if c%288==244: out.add('224h%d'%v2(56+72*((c-244)//288)))
        elif c%144==91: out.add('303h%d'%v2(3*c-1))
        elif c%288==82:
            h=(c-82)//288; out.add('314o%dc%d'%(v2(46+162*h),v2(56+216*h)))
        else: out.add('other%d'%(c%288))
    assert len(out)==1,(a,b,out)
    return out.pop()
fam=lambda s: '314' if s.startswith('314') else s
# h6 leaves
h6=[]
t=open(W+'ThreeHeightSixFullRank.lean').read()
for m in re.finditer(r'⟨(\d+), (\d+), \d+, \[(.*?)\]⟩,?\n',t):
    r,mod,g=int(m[1]),int(m[2]),m[3]
    gates=[(int(a),int(b)) for a,b in re.findall(r'⟨⟨(\d+), (\d+)⟩',g)]
    h6.append((r,mod,gates))
# h5 leaves
h5=[]
t=open(W+'n-7b128aac51.txt').read()
for line in t.split('\n'):
    m=re.match(r'- k≡(\d+) \(2\^(\d+)\): (.*)',line)
    if not m: continue
    r,d=int(m[1]),int(m[2]); gates=[]
    for a,s,tt,lab in re.findall(r'(\d+)\+2\^(\d+)·3\^(\d+)·k\' \(([^)]*)\)',m[3]):
        gates.append((int(a),2**int(s)*3**int(tt),lab))
    h5.append((r,2**d,gates))
print('h6 leaves',len(h6),'h5 leaves',len(h5))
def report(name,leaves,labelled):
    tot=F(0); edge=defaultdict(F); edgeN=defaultdict(int); free=F(0); fine=defaultdict(int); gfam=defaultdict(int)
    sets=[]
    for L in leaves:
        r,mod,gates=L; sh=F(1,mod); tot+=sh
        cs=set()
        for g in gates:
            c=cls(g[0],g[1]); fine[c]+=1
            if labelled:  # cross-check label
                lab=g[2]
                ok=(lab.replace(' ','').replace('h0','')== (fam(c) if c.startswith('314') else c))
                if not ok: print('LABEL MISMATCH',g,c)
            cs.add(fam(c))
        if not cs: free+=sh
        for f in cs: edge[f]+=sh; edgeN[f]+=1
        sets.append((sh,frozenset(cs)))
    print('==',name,'covered share',tot,float(tot),'gate-free',free)
    for f in sorted(edge): print('  ->',f,'leaves',edgeN[f],'share',edge[f],'%.4f'%float(edge[f]))
    print('  gate classes fine:',dict(sorted(fine.items())))
    return sets
s6=report('303h6 (landed)',h6,False)
s5=report('303h5 (n-7b128aac51)',h5,True)
import pickle; pickle.dump((s6,s5),open('<scratch>/lo/sets.pkl','wb'))
# share of h5 leaves avoiding a set X
import itertools
fams=sorted({f for _,cs in s5 for f in cs})
print('h5 families',fams)
for X in [('303h4',),('314',),('303h4','314'),('224h7',),('224h3',)]:
    sh=sum(s for s,cs in s5 if not (cs & set(X)))
    print(' h5 share avoiding',X,sh,'%.4f'%float(sh))
for X in [('303h5',),('224h7',)]:
    sh=sum(s for s,cs in s6 if not (cs & set(X)))
    print(' h6 share avoiding',X,sh,'%.4f'%float(sh))
