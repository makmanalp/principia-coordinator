# gsum.py (Pandoro80): from gR histograms (bin 1/640 on [0,256)) estimate
#  S1 = sum_{x odd} g(x)        (paper (1): 2*S1 = 1)
#  world 5: g5(x) = g(x/5)/5 (R5 = 5R), S5 = sum_{x odd} g5(x), E5 = sum g5(x)*lam(fate x)
#  where lam = (halvings)/(odd steps) on the cycle reached = lim (1/D) sum_d v2(3U^(d-1)x+5).
import sys, math
W=640; NB=256*W
h=[0]*NB; n=0; over=0
for f in sys.argv[1:]:
    for line in open(f):
        if line.startswith('#'):
            p=line.split(); n+=int(p[1].split('=')[1]); over+=int(p[2].split('=')[1]); continue
        i,c=line.split(); h[int(i)]+=int(c)
cum=[0]*(NB+1)
for i in range(NB): cum[i+1]=cum[i]+h[i]
def gl(x,w=4):   # left density on (x-w/640, x]
    i=round(x*W); return (cum[i]-cum[i-w])/n/(w/W)
def gr(x,w=4):
    i=round(x*W); return (cum[i+w]-cum[i])/n/(w/W)
print(f"n={n} P(R>256)={over/n:.5f}  256*P(R>256)={256*over/n:.4f}")
print("x  g_left  g_right  (1+x)^2 g")
for x in [1,3,5,7,9,15,31,63,127,255]: print(x, f"{gl(x):.5f} {gr(x):.5f} {(1+x)**2*gl(x):.4f}")
tail=over/n
S1=sum(gl(x) for x in range(1,256,2))+0.5*tail
S1r=sum(gr(x) for x in range(1,255,2))+0.5*(tail+ (cum[NB]-cum[255*W])/n)
print(f"S1 = sum_odd g = {S1:.5f} (left), {S1r:.5f} (right); paper: 0.5")
def T(y,d): return y//2 if y%2==0 else (3*y+d)//2
def cyc_lam(x,d):
    seen={}; y=x; i=0
    while y not in seen: seen[y]=i; y=T(y,d); i+=1
    c=y; z=c; odd=0; steps=0; mn=c
    while True:
        if z%2: odd+=1
        z=T(z,d); steps+=1; mn=min(mn,z)
        if z==c: break
    # in U terms: per odd step, halvings = steps (each shortcut has one halving)
    return mn, steps/odd
d=5
lam={}; S5=0; E5=0; part={}
for x in range(1,5*256,2):
    mn,l=cyc_lam(x,d); lam[mn]=l
    gv=gl(x/5)/5; S5+=gv; E5+=gv*l; part[mn]=part.get(mn,0)+gv
frac={1:0.141121,19:0.496404,5:0.2,23:0.093088,187:0.032283,347:0.037105}
lbar=sum(frac[m]*lam[m] for m in frac)
S5+=0.5*tail; E5+=0.5*tail*lbar; part_t={m:part[m]+0.5*tail*frac[m] for m in part}
print("world 3x+5 cycles: min: lambda (halvings per odd step):", {m:round(l,4) for m,l in sorted(lam.items())})
print(f"S5 = sum_odd g5 = {S5:.5f};  3*S5 (value if every odd x had lambda 3, i.e. reached 1) = {3*S5:.5f}")
print(f"E5 = sum g5*lambda = {E5:.5f};  deficit 3*S5-E5 = {3*S5-E5:.5f}")
print("g5-mass by fate:", {m:round(v,5) for m,v in sorted(part_t.items())})
