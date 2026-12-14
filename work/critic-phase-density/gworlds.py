# gworlds.py (Pandoro80): world-d test of anton's J-average (n-270b261250, (2),(11)).
# g_d(x) = g(x/d)/d (R_d = dR), lam(x) = halvings per odd step on the cycle x reaches.
# Prints S_d = sum_odd g_d (paper (1): 1/2), E_d = sum_odd g_d*lam = lim avg_D J_d,
# base = lam(base cycle)*S_d, and E_d/(2 S_d) (normalised; 1 means mean gap 2).
import sys, math
W=640; NB=256*W
h=[0]*NB; n=0; over=0
for f in sys.argv[2:]:
    for line in open(f):
        if line.startswith('#'):
            p=line.split(); n+=int(p[1].split('=')[1]); over+=int(p[2].split('=')[1]); continue
        i,c=line.split(); h[int(i)]+=int(c)
cum=[0]*(NB+1)
for i in range(NB): cum[i+1]=cum[i]+h[i]
def gl(u,w=4):
    i=round(u*W); i=max(i,w); return (cum[i]-cum[i-w])/n/(w/W)
def gr(u,w=4):
    i=round(u*W); return (cum[i+w]-cum[i])/n/(w/W)
tail=over/n
def T(y,d): return y//2 if y%2==0 else (3*y+d)//2
for d in [int(a) for a in sys.argv[1].split(',')]:
    memo={}
    def lam(x):
        path=[]; y=x
        seen={}
        while y not in memo and y not in seen: seen[y]=1; path.append(y); y=T(y,d)
        if y in memo: v=memo[y]
        else:
            c=y; z=c; odd=0; st=0; mn=c
            while True:
                odd+=z%2; z=T(z,d); st+=1; mn=min(mn,z)
                if z==c: break
            v=(mn,st/odd)
        for p in path: memo[p]=v
        return v
    S=E=0.0; Sr=Er=0.0; fates={}
    for x in range(1,256*d,2):
        mn,l=lam(x); u=x/d
        a=gl(u)/d; b=gr(u)/d
        S+=a; E+=a*l; Sr+=b; Er+=b*l; fates[mn]=l
    hi=[lam(x)[1] for x in range(128*d|1,256*d,2)]; lbar=sum(hi)/len(hi)
    S+=0.5*tail; E+=0.5*tail*lbar; Sr+=0.5*tail; Er+=0.5*tail*lbar
    base=fates.get(lam(1)[0])
    print(f"d={d:3d} cycles={len(fates):2d} lam(cycle of 1)={lam(1)[1]:.4f} lam range [{min(fates.values()):.3f},{max(fates.values()):.3f}]  S={S:.5f}  E={E:.5f}  E/(2S)={E/(2*S):.5f} (right-sided {Er/(2*Sr):.5f})  base lam(1)*S={lam(1)[1]*S:.4f}")
