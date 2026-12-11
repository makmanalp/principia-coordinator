# Independent exact mirror of HeightTwoChainKernel.valid for leaves <seed, period, clocks, gates>.
# Builds leaves from a tree file (CLOSED m j0 | wordB | word9) and checks them; writes Lean leaf list.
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
def ordinary(f):
    c,s=f
    return (c%144==91 and s%144==0 and avoids(c,s,128,43)) or (c%576==244 and s%576==0)
def gate_valid(src,g):
    (c,s),j,bw=g
    return 0<c and s%(1<<j)==0 and ordinary((c,s)) and 81000*c<16384000*src[0] and 81000*s<=16384000*src[1]
def connects(x,gates,y):
    for (f,j,bw) in gates:
        ent=endpoint(upper(f) if bw else f,j); ex=endpoint(f if bw else upper(f),j)
        if x!=ent: return False
        x=ex
    return x==y
def valid(leaf):
    seed,period,clocks,gates=leaf
    src=(946+1152*seed,1152*period)
    return 0<period and seed<period and src[1]%(1<<clocks)==0 and all(gate_valid(src,g) for g in gates) and connects(endpoint(src,clocks),gates,endpoint(upper(src),clocks))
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
def concrete(leaf,ks):
    # literal check of the Lean meaning: chain of P-equivalences along shortcut orbits, donors priced below caller
    seed,period,clocks,gates=leaf
    for k in ks:
        B=946+1152*(seed+period*k)
        def it(x,n):
            for _ in range(n): x=T(x)
            return x
        cur=it(B,clocks)
        for (f,j,bw) in gates:
            c=f[0]+f[1]*k
            assert (c%144==91 and c%128!=43) or c%576==244
            assert c%9==1 and 0<c and 81000*c<16384000*B
            lo,hi=it(c,j),it(9*c-1,j)
            ent,ex=(hi,lo) if bw else (lo,hi)
            assert cur==ent; cur=ex
        assert cur==it(9*B-1,clocks)
if __name__=="__main__":
    import random
    f=sys.argv[1]; leaves=[]
    for l in open(f):
        p=l.split('|'); h=p[0].split()
        if not h or h[0]!='CLOSED': continue
        m,j0=int(h[1]),int(h[2]); a=7+m
        seed=625+2187*j0; period=2187<<m; r=946+1152*seed
        gB=sites_of((a,9,r),parse(p[1])); g9=sites_of((a,11,9*r-1),parse(p[2]))
        gates=gB+[(fm,j,not bw) for (fm,j,bw) in reversed(g9)]
        leaf=(seed,period,a,gates)
        assert valid(leaf),(m,j0)
        concrete(leaf,list(range(40))+[random.getrandbits(b) for b in (30,100,400) for _ in range(4)])
        leaves.append(leaf)
    print(len(leaves),"leaves valid; gates",sum(len(l[3]) for l in leaves),"max",max(len(l[3]) for l in leaves))
    print("max const ratio",max(float(Fraction(81000*g[0][0],16384000*(946+1152*l[0]))) for l in leaves for g in l[3]),
          "max slope ratio",max(float(Fraction(81000*g[0][1],16384000*1152*l[1])) for l in leaves for g in l[3]))
    for l in leaves: print("  seed %d period %d (j=%d mod %d) clocks %d gates %d"%(l[0],l[1],(l[0]-625)//2187,l[1]//2187,l[2],len(l[3])))
    if len(sys.argv)>2:
        with open(sys.argv[2],'w') as o:
            o.write("def book : List Leaf := [\n"+",\n".join("  ⟨%d, %d, %d, [%s]⟩"%(s,p,a,", ".join("⟨⟨%d, %d⟩, %d, %s⟩"%(fm[0],fm[1],j,'true' if bw else 'false') for (fm,j,bw) in g)) for (s,p,a,g) in leaves)+"\n]\n")
