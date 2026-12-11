# minimal dyadic cover of special-free descent cells; per helper-class set; slope ratios
import sys, math, collections
from fractions import Fraction
fn=sys.argv[1]; p=int(sys.argv[2]); P=1<<p
allow=set(sys.argv[3].split(','))
cells={}; 
for ln in open(fn):
    if not ln.startswith('D '): continue
    _,t0,kind,i,ca,cb,cl=ln.split(); t0=int(t0); ca=int(ca); cb=int(cb)
    if cl not in allow: continue
    h0=(ca-82)//288; sb=cb//288; g=math.gcd(sb,32768)
    if h0%g==20871%g: continue
    if t0%1024==596: continue   # landed source4775
    cells[t0]=(Fraction(cb,2304*P),cl,kind,int(i),ca,cb)
S=set(cells); cur={(p,t) for t in S}
for lev in range(p,0,-1):
    m=1<<(lev-1)
    for (l,t) in [x for x in cur if x[0]==lev]:
        if (l,t) in cur and (l,t^m) in cur and (l,t) != (l,t^m):
            cur.discard((l,t)); cur.discard((l,t^m)); cur.add((lev-1,t%m))
share=Fraction(len(S),P)
print('allow',sorted(allow),'cells',len(S),'share of comp5 class',float(share),'=',share,'cover leaves',len(cur))
print('max slope ratio',float(max(v[0] for v in cells.values())))
by=collections.Counter(l for l,t in cur)
print('leaves by dyadic depth',sorted(by.items()))
for l,t in sorted(cur)[:int(sys.argv[4]) if len(sys.argv)>4 else 12]:
    rep=min(x for x in S if x%(1<<l)==t); v=cells[rep]
    print('  t = %d mod 2^%d (h = %d mod 2^%d): helper class %s via %s%d, c/B slope %.4f'%(t,l,7+8*t,l+3,v[1],v[2],v[3],float(v[0])))
