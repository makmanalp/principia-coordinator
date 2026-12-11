import sys,re
from math import gcd
sys.setrecursionlimit(100000)
def parse(s):
    pos=0
    def p():
        nonlocal pos
        assert s[pos]=='('; pos+=1
        if s.startswith('.leaf',pos):
            m=re.match(r'\.leaf "([^"]*)"\)',s[pos:]); pos+=m.end(); return ('L',m.group(1))
        k=3 if s.startswith('.three',pos) else 2
        pos+= 7 if k==3 else 5
        ch=[]
        for _ in range(k):
            ch.append(p())
            if s[pos]==' ': pos+=1
        assert s[pos]==')'; pos+=1
        return (str(k),)+tuple(ch)
    return p()
def ratrec(r,m):
    # smallest |p|+q with p/q = r mod m, q<=200, 3 not | q
    best=None
    for q in range(1,400):
        if q%3==0: continue
        p=(r*q)%m
        if p>m//2: p-=m
        c=abs(p)*q
        if best is None or c<best[0]: best=(c,p,q)
    return best


t=parse(open(sys.argv[1]).read()); e=int(sys.argv[2]); mind=int(sys.argv[3])
X=t[2][1]
out=[]
def walk(tr,a,b,d):
    if tr[0]=='L': out.append((d,a,b,tr[1])); return
    for i in range(3): walk(tr[1+i],3*a,b+i*a,d+1)
walk(X,4,4,0)
paid='j'
from collections import Counter
print('leaves',len(out),'paid-step count histogram',sorted(Counter(w.count('j') for _,_,_,w in out).items()))
print('measure by paid count',{k:round(sum(3.0**-d for d,a,b,w in out if w.count('j')==k),4) for k in range(0,8)})
for d,a,b,w in sorted(out,reverse=True):
    if d<mind: break
    m=a//4; n=(b-1)%m
    c,p,q=ratrec(n,m)
    print(d,'n=%d mod 3^%d'%(n,d),'~ %d/%d'%(p,q) if c<m**0.5 else '~ ?','len',len(w),'paid',w.count('j'),'J',w.count('J'))
