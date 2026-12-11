# Convert a split-tree file into leaves in the landed format of ThreeHeightSixGateCertificates
# (Leaf = <seed, period, clocks, [<<constant, slope>, clocks, backwards>]>) and check them with a Python mirror of Leaf.Valid.
# Row 224 height H: source form = <r0 + S*seed, S*period>, S = 2^(H+3)*9, r0 = least B of that height class.
# usage: leaves.py H treefile STRICT(0/1: forbid 303 h5 too)  [out.lean-fragment]
import sys, math, itertools
from fractions import Fraction
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def endpoint(f,j):
    c,s=f; assert s%(1<<j)==0
    odd=0
    for _ in range(j):
        odd+=c%2; c=T(c)
    return (c,3**odd*(s>>j))
def upper(f): return (9*f[0]-1,9*f[1])
def avoids(a,b,m,r):
    g=math.gcd(b,m); return a%g!=r%g
NINE=[1819,11035,57115,66331,93979,158491,167707,176923,241435]
def safe(f,H,strict):
    c,s=f
    if c%288==244 and s%288==0:
        if avoids(c,s,256,20): return '224<6'
        if H==6 and c%512==20 and s%512==0 and avoids(c,s,1024,20): return '224=7'
        return None
    if c%144==91 and s%144==0:
        if avoids(3*c,3*s,32 if strict else 64,1) and avoids(c,s,82944,11035) and all(avoids(c,s,248832,r) for r in NINE): return '303<5' if strict else '303<6'
        return None
    if c%288==82 and s%288==0:
        if 278<=3*c and avoids(9*c,9*s,1024,2) and avoids(3*c,3*s,512,22) and avoids(3*c,3*s,4194304,278): return '314'
    return None
def gate_valid(src,g,H,strict):
    (c,s),j,bw=g
    return 0<c and s%(1<<j)==0 and safe((c,s),H,strict) is not None and c<=2**34*src[0] and s<=2**34*src[1]
def connects(x,gates,y):
    for (f,j,bw) in gates:
        ent=endpoint(upper(f) if bw else f,j); ex=endpoint(f if bw else upper(f),j)
        if x!=ent: return False
        x=ex
    return x==y
def parse(w): return ''.join(t[0]*int(t[1:]) for t in w.split())
def sites_of(start,word):
    i,c,e=start; out=[]
    for m in word:
        if m=='F':
            if e%2==0: i,e=i-1,e//2
            else: i,c,e=i-1,c+1,(3*e+1)//2
        elif m=='E': i,e=i+1,2*e
        elif m=='O': i,c,e=i+1,c-1,(2*e-1)//3
        elif m=='N':
            c,e=c-2,(e+1)//9; out.append((((e,(1<<i)*3**c)),i,True))
        elif m=='U':
            out.append((((e,(1<<i)*3**c)),i,False)); c,e=c+2,9*e-1
    return out
if __name__=="__main__":
    H=int(sys.argv[1]); f=sys.argv[2]; strict=sys.argv[3]=='1'
    nu=next(v for v in range(1,18,2) if ((1<<H)*v-56)%72==0); r0=20+(1<<(H+2))*nu; a0=H+3; S=(1<<a0)*9
    leaves=[]; opens=[]; ng=0; mx=0
    for l in open(f):
        p=l.split('|'); h=p[0].split()
        if h and h[0]=='OPEN': opens.append((int(h[1]),int(h[2]))); continue
        if not h or h[0]!='CLOSED': continue
        a,r=int(h[1]),int(h[2])
        seed=(r-r0)//S; period=1<<(a-a0); src=(r0+S*seed,S*period); assert src==(r,(1<<a)*9)
        gB=sites_of((a,2,r),parse(p[1])); g9=sites_of((a,4,9*r-1),parse(p[2]))
        gates=gB+[(fm,j,not bw) for (fm,j,bw) in reversed(g9)]
        assert all(gate_valid(src,g,H,strict) for g in gates),(a,r)
        assert connects(endpoint(src,a),gates,endpoint(upper(src),a)),(a,r)
        assert seed<period
        leaves.append((seed,period,a,gates)); ng+=len(gates); mx=max(mx,len(gates))
    # partition
    tot=sum(Fraction(1,p) for (_,p,_,_) in leaves)+sum(Fraction(1,1<<(a-a0)) for a,_ in opens)
    for x,y in itertools.combinations([(s,p) for (s,p,_,_) in leaves]+[((r-r0)//S,1<<(a-a0)) for a,r in opens],2):
        m=min(x[1],y[1]); assert x[0]%m!=y[0]%m
    assert tot==1
    print(f"height {H}: {len(leaves)} leaves valid in the landed Leaf format (mirror of Leaf.Valid), {ng} gates, max {mx} per leaf; open {len(opens)}; partition exact; source form <{r0}+{S}*seed, {S}*period>")
    if len(sys.argv)>4:
        with open(sys.argv[4],'w') as o:
            o.write("def leaves : List Leaf := [\n"+",\n".join("  ⟨%d, %d, %d, [%s]⟩"%(s,p,a,", ".join("⟨⟨%d, %d⟩, %d, %s⟩"%(fm[0],fm[1],j,'true' if bw else 'false') for (fm,j,bw) in g)) for (s,p,a,g) in leaves)+"\n]\n")
            o.write("-- open residues (seed mod period): "+", ".join(f"{(r-r0)//S} mod {1<<(a-a0)}" for a,r in opens)+"\n")
