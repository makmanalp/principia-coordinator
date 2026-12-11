import sys; sys.path.insert(0,"<repo>/work/jester7")
from ap import *
sys.setrecursionlimit(10000)
exec(open('a3.py').read().split('res=[]')[0].split('def mu')[1].join(['def mu','']) if False else '')
def mu(X):
    X=reduce(X)
    if not X: return Fr(0)
    if X[0][1]==1: return Fr(1)
    m0=X[0][1]; p=2 if m0%2==0 else 3
    tot=Fr(0)
    for a in range(p):
        Y=[]
        for r,m in X:
            if m%p==0:
                if r%p==a: Y.append(((r-a)//p,m//p))
            else: Y.append(((r-a)*pow(p,-1,m)%m if m>1 else 0,m))
        tot+=mu(Y)/p
    return tot
R=json.load(open('shield.json'))
# overlaps between gate t-classes
for i,x in enumerate(R):
    for y in R[:i]:
        c=meet((x['r'],x['m']),(y['r'],y['m']))
        if c: print('overlap',x['name'],x['idx'],(x['r'],x['m']),y['name'],y['idx'],(y['r'],y['m']),'->',c, 'nested', sub((x['r'],x['m']),(y['r'],y['m'])), sub((y['r'],y['m']),(x['r'],x['m'])))
foot=mu([(x['r'],x['m']) for x in R]); print('Foot density',foot,float(foot))
# tower residue: t = -4/9 mod 2^38
for x in R:
    r,m=x['r'],x['m']; a=(m&-m).bit_length()-1
    tw = (-4*pow(9,-1,2**40))%2**40
    on = (tw-r)%2**a==0
    if on:
        m3=m>>a; s2=((tw-r)*pow(m3,-1,2**40)%2**40)>>a if a else (tw-r)*pow(m,-1,2**40)%2**40
        hit=[(c0,cm,t) for c0,cm,mb,t in x['cheap'] if (s2-c0)%(cm&-cm)==0]
        print('tower gate',x['name'],x['idx'],'m=',m,'shield classes containing tower 2-adic residue:',hit)
print('gates with tower:',sum(1 for x in R if (((-4*pow(9,-1,2**40))%2**40)-x['r'])%(x['m']&-x['m'])==0))
