# nf_leaves.py H treefile out.lean : leaves.py (mirror of Leaf.Valid) plus: every gate is in row 224 or row 314 (no row 303 at all),
# row-224 gates outside the forbidden heights; prints class counts and max ratio.
import sys, math, itertools, collections
from fractions import Fraction
sys.path.insert(0,'<repo>/work/think-f687677000f0')
import leaves as L
H=int(sys.argv[1]); f=sys.argv[2]
nu=next(v for v in range(1,18,2) if ((1<<H)*v-56)%72==0); r0=20+(1<<(H+2))*nu; a0=H+3; S=(1<<a0)*9
def row(fm):
    c,s=fm
    if c%288==244 and s%288==0:
        # height uniform?
        g=math.gcd(s,1024); assert g>=512 or True
        k0=56+72*(c//288); kq=72*(s//288)
        v=(k0&-k0).bit_length()-1; assert kq==0 or ((kq&-kq).bit_length()-1)>v; assert v<8
        assert v!=H and (H!=7 or v!=6), ("forbidden 224 height",fm)
        return '224 h%d'%v
    if c%288==82 and s%288==0: return '314'
    raise AssertionError(("row 303 or other gate",fm))
out=[]; opens=[]; cnt=collections.Counter(); mr=Fraction(0); ng=0; mx=0
for l in open(f):
    p=l.split('|'); h=p[0].split()
    if h and h[0]=='OPEN': opens.append((int(h[1]),int(h[2]))); continue
    if not h or h[0]!='CLOSED': continue
    a,r=int(h[1]),int(h[2]); seed=(r-r0)//S; period=1<<(a-a0); src=(r,(1<<a)*9); assert src==(r0+S*seed,S*period) and seed<period
    gB=L.sites_of((a,2,r),L.parse(p[1])); g9=L.sites_of((a,4,9*r-1),L.parse(p[2]))
    gates=gB+[(fm,j,not bw) for (fm,j,bw) in reversed(g9)]
    for g in gates:
        assert L.gate_valid(src,g,H,True),(a,r,g)
        cnt[row(g[0])]+=1; mr=max(mr,Fraction(g[0][1],src[1]),Fraction(g[0][0],src[0]))
    assert L.connects(L.endpoint(src,a),gates,L.endpoint(L.upper(src),a))
    out.append((seed,period,a,gates)); ng+=len(gates); mx=max(mx,len(gates))
allc=[(s,p) for (s,p,_,_) in out]+[((r-r0)//S,1<<(a-a0)) for a,r in opens]
for x,y in itertools.combinations(allc,2):
    m=min(x[1],y[1]); assert x[0]%m!=y[0]%m
cm=sum(Fraction(1,p) for s,p,_,_ in out); om=sum(Fraction(1,1<<(a-a0)) for a,_ in opens); assert cm+om==1
print(f"height {H}: {len(out)} leaves valid (mirror of Leaf.Valid), all gates in rows 224/314, closed measure {cm} = {float(cm):.6f}, open {len(opens)} cylinders measure {om}; gates {ng}, max {mx} per leaf; max helper/caller ratio {float(mr):.4g}; classes {sorted(cnt.items())}")
with open(sys.argv[3],'w') as o:
    o.write("def leaves : List Leaf := [\n"+",\n".join("  ⟨%d, %d, %d, [%s]⟩"%(s,p,a,", ".join("⟨⟨%d, %d⟩, %d, %s⟩"%(fm[0],fm[1],j,'true' if bw else 'false') for (fm,j,bw) in g)) for (s,p,a,g) in out)+"\n]\n")
    o.write("-- open residues (seed mod period): "+", ".join(f"{(r-r0)//S} mod {1<<(a-a0)}" for a,r in sorted(opens))+"\n")
