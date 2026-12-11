# Goober21: exact Merged cylinders on the R2 envelope pieces (Keep class x selector cell), by family.
# usage: ex.py <r1|r2|caller> <max t-depth>
# Envelope here = Keep classes (foot,img,leg,ji,ds,vl of Doofus8's d8kc.json) x cells; the Extra / Six / 20871 filters (0.3%) and the
# Called hull (0.6%) are not applied; overlapping Keep classes are summed (sum of densities).
import sys,json,collections,math
from fractions import Fraction as F
S='<scratch>/'
fam=sys.argv[1]; DMAX=int(sys.argv[2])
KC=json.load(open(S+'d8kc.json')); rows=json.load(open(S+'d8rows.json'))
keep=set()
for k in ['foot','img','leg','ji','ds','vl']:
    for c,s in KC[k]: keep.add((c%s,s))
REL={'r1':(16,9,2),'r2':(8,1,2)}
cellw=collections.defaultdict(float)
for r,m,idx,a,s in rows:
    fr=F(s,2304*m); p,q=fr.numerator,fr.denominator; k=q*a-p*(2098+2304*r)
    if fam=='caller' or (p,q,k)==REL[fam]: cellw[(r,m)]+=576.0*m/s
print('cells',len(cellw),file=sys.stderr)
if fam=='r1': A0,AS=3730,4096       # c = 146+512h, h=7+8t
elif fam=='r2': A0,AS=16786,18432   # c = 8B+2
else: A0,AS=2098,2304               # B
bym=collections.defaultdict(list)
for (r,m),w in cellw.items(): bym[m].append((r,w))
def crt(r1,m1,r2,m2):
    g=math.gcd(m1,m2)
    if (r2-r1)%g: return None
    l=m1//g*m2
    x=(r1+m1*((r2-r1)//g*pow(m1//g,-1,m2//g)%(m2//g)))%l
    return x,l
full=collections.defaultdict(lambda: collections.defaultdict(float)); npieces=0; tot=0.0
idx={}
for c0,s0 in keep:
    g=math.gcd(2304,s0)
    if (c0-2098)%g: continue
    L0=s0//g; tau=((c0-2098)//g*pow(2304//g,-1,L0))%L0 if L0>1 else 0
    for m,lst in bym.items():
        gg=math.gcd(m,L0); key=(m,gg)
        if key not in idx:
            d=collections.defaultdict(list)
            for r,w in lst: d[r%gg].append((r,w))
            idx[key]=d
        for r,w in idx[key].get(tau%gg,()):
            x,l=crt(tau,L0,r,m)
            al=(l&-l).bit_length()-1
            full[al][x%(1<<al)]+=w/l; npieces+=1; tot+=w/l
print('pieces',npieces,'2-adic classes',sum(len(v) for v in full.values()),'alphas',sorted(full),'total weight %.4e'%tot,file=sys.stderr)
amax=max(full)
pre=[collections.defaultdict(float) for _ in range(amax+1)]
for al,d in full.items():
    for rho,w in d.items():
        for dl in range(al): pre[dl][rho&((1<<dl)-1)]+=w
def weight(rho,dl):
    w=pre[dl].get(rho,0.0) if dl<=amax else 0.0
    for al,d in full.items():
        if al<=dl:
            x=d.get(rho&((1<<al)-1))
            if x: w+=x*2.0**(al-dl)
    return w
def T(n): return n>>1 if not n&1 else (3*n+1)>>1
n0=(AS&-AS).bit_length()-1; q=AS>>n0
a=A0;o1=0;b=9*A0-1;o2=0
for _ in range(n0):
    o1+=a&1; a=T(a); o2+=b&1; b=T(b)
stack=[(0,0,a,o1,b,o2)]; out=[]; alive=0.0; nodes=0
while stack:
    rho,dl,a,o1,b,o2=stack.pop(); nodes+=1
    w=weight(rho,dl)
    if w==0.0: continue
    if o1==o2+2 and a==b: out.append((rho,dl,dl+n0,w,a,3**o1*q)); continue
    if dl>=DMAX: alive+=w; continue
    for e in (0,1):
        a1=a+3**o1*q*e; b1=b+3**(o2+2)*q*e
        stack.append((rho+(e<<dl),dl+1,T(a1),o1+(a1&1),T(b1),o2+(b1&1)))
print(fam,'nodes',nodes,'merged cylinders',len(out),'merged share %.5f'%(sum(x[3] for x in out)/tot),'alive %.5f'%(alive/tot))
by=collections.defaultdict(lambda:[0,0.0])
for x in out: by[x[2]][0]+=1; by[x[2]][1]+=x[3]
z=0;nc=0
for j in sorted(by): z+=by[j][1]; nc+=by[j][0]; print('clock<=%d cylinders %d cum share %.5f'%(j,nc,z/tot))
out.sort(key=lambda x:-x[3])
z=0
print('top cylinders (t = rho mod 2^delta, clock j, share):')
for i,x in enumerate(out[:25]): z+=x[3]; print('  t=%d mod 2^%d  j=%d  share %.5f cum %.5f'%(x[0],x[1],x[2],x[3]/tot,z/tot))
for N in (50,100,200,500,1000):
    print('top',N,'cylinders: share %.5f'%(sum(x[3] for x in out[:N])/tot))
json.dump(dict(fam=fam,A0=A0,AS=AS,tot=tot,cyl=[(str(x[0]),x[1],x[2],x[3]/tot,str(x[4]),str(x[5])) for x in out]),open('ex_%s.json'%fam,'w'))
