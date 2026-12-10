import sys
from fractions import Fraction as Fr
from math import gcd
# usage: gen.py tsv target(313|213) out
src,target,out=sys.argv[1],sys.argv[2],sys.argv[3]
CL={'224':(244,288),'235':(568,576),'303':(91,144),'313':(118,288),'314':(82,288),'325':(460,576),'213':(46,144)}
if target=='325':
    r,m,d,ur,us,vr,vs=460,576,1,115,144,3493,4374; allowed=['224','303','314']; low=False
elif target=='235':
    r,m,d,ur,us,vr,vs=568,576,1,71,72,4313,4374; allowed=['224','303','314','325']; low=False
elif target=='313':
    r,m,d,ur,us,vr,vs=118,288,1,59,144,199,486; allowed=['224','235','303','314','325']; low=(len(sys.argv)>5)
else:
    r,m,d,ur,us,vr,vs=46,144,1,23,72,155,486; allowed=['224','235','303','313','314','325']; low=False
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
    res=[]
    while f>0 and n!=0: res.append(n%7-1); n//=7; f-=1
    return res
FUEL=1000
def inS(n): return any(n%mm==rr for rr,mm in (CL[x] for x in allowed))
def resS(a,s):
    g=gcd(s,576); return all(inS(a+g*i) for i in range(576//g))
need=[Fr(0)]
def gate_kind(pa,ps,x):
    a,s=x
    if resS(a,s): need.append(max(Fr(a,pa),Fr(s,ps))); return True
    if a%m==r and s%m==0 and a<pa and s<=ps: return True
    if low and a%288==28 and s%288==0 and 152*a<pa and 152*s<=ps: return True
    return False
KS=None
def gateS(pa,ps,x):
    a,s=x
    return (a<KS*pa and s<=KS*ps and resS(a,s)) or (a%m==r and s%m==0 and a<pa and s<=ps) or (low and a%288==28 and s%288==0 and 152*a<pa and 152*s<=ps)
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
def leafOK(a,s,l,rr,af):
    pa,ps=r+m*a,m*s
    g=lambda x: af(pa,ps,x)
    x=follow(g,(ur+us*a,us*s),unpack(FUEL,l)); y=follow(g,(vr+vs*a,vs*s),unpack(FUEL,rr))
    return x is not None and y is not None and x==y
# pass 1: compute KS
for k0,M,wu,wv in rows: assert leafOK(k0,M,pack(wu),pack(wv),gate_kind),k0
KS=int(max(need))+1
print('KS',KS,float(max(need)))
leaves=[]
def build(a,s,cells):
    if len(cells)==1 and cells[0][1]==s:
        k0,M,wu,wv=cells[0]; assert k0==a
        l,rr=pack(wu),pack(wv); assert unpack(FUEL,l)==[LET[c] for c in wu] and unpack(FUEL,rr)==[LET[c] for c in wv]
        assert leafOK(a,s,l,rr,gateS),(a,s)
        leaves.append(1); return ('leaf',l,rr)
    for p in (2,3):
        if all(c[1]%(p*s)==0 for c in cells):
            kids=[]
            for j in range(p):
                sub=[c for c in cells if c[0]%(p*s)==a+j*s]
                if not sub: break
                kids.append((a+j*s,p*s,sub))
            else:
                return ('two' if p==2 else 'three',[build(*k) for k in kids])
    raise Exception('nosplit')

tree=build(0,1,rows)
def expr(t):
    if t[0]=='leaf': return '(.leaf 0x%x 0x%x)'%(t[1],t[2])
    return '(.%s %s)'%(t[0],' '.join(expr(k) for k in t[1]))
LIM=int(sys.argv[4]) if len(sys.argv)>4 else 7000
defs=[]
def emit(t,a,s):
    e=expr(t)
    if len(e)<=LIM:
        i=len(defs); defs.append('def c%d : SevenTree :=\n  %s\n\ntheorem ok%d : checkS c%d %d %d = true := by decide +kernel\n'%(i,e,i,i,a,s))
        return 'c%d'%i,'ok%d'%i
    p=2 if t[0]=='two' else 3
    subs=[emit(k,a+j*s,p*s) for j,k in enumerate(t[1])]
    return '(.%s %s)'%(t[0],' '.join(x for x,_ in subs)), '(%sS (a := %d) (s := %d) %s)'%(t[0],a,s,' '.join(y for _,y in subs))
re_,pr=emit(tree,0,1)
o='\n/-! ## The certificate: %d leaves (data of `%s`) -/\n\n'%(len(leaves),src.split('/')[-1])+'\n'.join(defs)
o+='\n/-- The residue tree over `k`. -/\ndef rootS : SevenTree := %s\n\ntheorem acceptedS : checkS rootS 0 1 = true := %s\n'%(re_,pr)
open(out,'w').write(o)
print('leaves',len(leaves),'chunks',len(defs),'chars',len(o))
