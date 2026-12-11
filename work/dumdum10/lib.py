import re,os,json,sys
from fractions import Fraction as Fr
A='<scratch>/d10/all/'
def v(n,p):
    n=Fr(n)
    if n==0: return 10**9
    a=0; num,den=n.numerator,n.denominator
    while num%p==0: num//=p; a+=1
    while den%p==0: den//=p; a-=1
    return a
def modp(q,p,e):
    q=Fr(q); return q.numerator*pow(q.denominator,-1,p**e)%p**e
FORM=re.compile(r'⟨⟨(\d+),(\d+)⟩')
LISTDEF=re.compile(r'^(?:private )?def (\S+) : List (\S+) :=(.*)$')
def load_lists():
    out={}
    for fn in sorted(os.listdir(A)):
        ns=None
        for line in open(A+fn,encoding='utf8'):
            if line.startswith('namespace '): ns=line.split()[1].replace('CollatzConjecture.','')
            m=LISTDEF.match(line)
            if m:
                forms=[(int(c),int(s)) for c,s in FORM.findall(m.group(3))]
                out[(ns,m.group(1))]=(fn,m.group(2),forms)
    return out
class Tower:
    """x = x0 + M*g, g=2^k u (k large), g in 3-adic classes G=[(r,e)] meaning g=r mod 3^e"""
    def __init__(s,x0,M,G): s.x0=Fr(x0); s.M=Fr(M); s.G=G
    def hit(s,C,S):
        a,b=v(S,2),v(S,3)
        assert S==2**a*3**b
        if v(s.x0,2)<0: return None
        if a>0 and (modp(s.x0,2,a)-C)%2**a: return None
        w=v(s.M,3); e=b-w; q=-(s.x0-C)/s.M
        if e<=0:
            return (0,0) if v(q,3)>=e else None
        if v(q,3)<0: return None
        return (modp(q,3,e),e)
    def meet(s,C,S):
        c=s.hit(C,S)
        if c is None: return []
        return inter([c],s.G)
def inter(X,Y):
    out=set()
    for r,e in X:
        for r2,e2 in Y:
            if e>=e2:
                if r%3**e2==r2: out.add((r,e))
            else:
                if r2%3**e==r: out.add((r2,e2))
    return sorted(out)
def measure(X):
    # union measure of classes
    X=sorted(set(X),key=lambda t:t[1]); keep=[]
    for r,e in X:
        if not any(r%3**e2==r2 for r2,e2 in keep): keep.append((r,e))
    return sum(Fr(1,3**e) for r,e in keep), keep
