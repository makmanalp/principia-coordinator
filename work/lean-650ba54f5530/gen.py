import sys
src,out=sys.argv[1],sys.argv[2]
rows=[]
for line in open(src).read().split('\n')[2:]:
    if not line.strip(): continue
    k0,M,wu,wv=line.split(); rows.append((int(k0),int(M),wu.strip('-'),wv.strip('-')))
LET={'D':0,'H':1,'O':2,'I':3,'G':4,'R':5}
def pack(w):
    n=0
    for ch in reversed(w): n=n*7+LET[ch]+1
    return n
def unpack(f,n):
    r=[]
    while f>0 and n!=0: r.append(n%7-1); n//=7; f-=1
    return r
KS=24583; FUEL=1000
def inS(n): return n%144==46 or n%288==244 or n%576==568 or n%144==91 or n%288==118 or n%288==82 or n%576==460
from math import gcd
def resS(a,s):
    g=gcd(s,576); return all(inS(a+g*i) for i in range(576//g))
def gateS(pa,ps,x):
    a,s=x
    return a<KS*pa and s<=KS*ps and (resS(a,s) or (a%144==10 and s%144==0 and a<pa and s<=ps))
def step(af,x,op):
    a,s=x
    if op==0: return (2*a,2*s)
    if op==1: return (a//2,s//2) if a%2==0 and s%2==0 else None
    if op==2: return ((3*a+1)//2,3*s//2) if a%2==1 and s%2==0 else None
    if op==3: return ((2*a-1)//3,2*s//3) if a%3==2 and s%3==0 else None
    if op==4: return (9*a-1,9*s) if a%9==1 and s%9==0 and af(x) else None
    if op==5:
        y=((a+1)//9,s//9); return y if a%81==8 and s%81==0 and af(y) else None
def follow(af,x,w):
    for op in w:
        x=step(af,x,op)
        if x is None: return None
    return x
def leafOK(a,s,l,r):
    af=lambda x: gateS(10+144*a,144*s,x)
    x=follow(af,(5+72*a,72*s),unpack(FUEL,l)); y=follow(af,(101+1458*a,1458*s),unpack(FUEL,r))
    return x is not None and y is not None and x==y
leaves=[]
def build(a,s,cells):
    if len(cells)==1 and cells[0][1]==s:
        k0,M,wu,wv=cells[0]; assert k0==a
        l,r=pack(wu),pack(wv); assert unpack(FUEL,l)==[LET[c] for c in wu]
        assert leafOK(a,s,l,r),(a,s)
        i=len(leaves); leaves.append((i,a,s,l,r)); return 'lf%d'%i
    for p in (2,3):
        if all(c[1]%(p*s)==0 for c in cells):
            kids=[]
            for j in range(p):
                sub=[c for c in cells if c[0]%(p*s)==a+j*s]
                if not sub: break
                kids.append((a+j*s,p*s,sub))
            else:
                return ('two' if p==2 else 'three',a,s,[build(*k) for k in kids])
    raise Exception('nosplit')
tree=build(0,1,rows)
def rootExpr(t):
    if isinstance(t,str): return t
    return '(.%s %s)'%(t[0],' '.join(rootExpr(k) for k in t[3]))
def proof(t):
    if isinstance(t,str): return 'okS'+t[2:]
    return '(%sS (a := %d) (s := %d) %s)'%(t[0],t[1],t[2],' '.join(proof(k) for k in t[3]))
hdr=open(sys.argv[3]).read()
o=[hdr]
o.append('/-! ## The certificate: %d leaves (data of `c214_low225.tsv`) -/\n'%len(leaves))
for i,a,s,l,r in leaves: o.append('def lf%d : SevenTree := .leaf 0x%x 0x%x'%(i,l,r))
o.append('\n/-- The residue tree over `k`. -/\ndef rootS : SevenTree := %s\n'%rootExpr(tree))
for i,a,s,l,r in leaves: o.append('theorem okS%d : checkS lf%d %d %d = true := by decide +kernel'%(i,i,a,s))
o.append('\ntheorem acceptedS : checkS rootS 0 1 = true := %s\n'%proof(tree))
o.append(open(sys.argv[4]).read())
open(out,'w').write('\n'.join(o))
print('leaves',len(leaves),'ok')
