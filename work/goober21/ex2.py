# Goober21: exact terminal-side Merged cylinders for the top-N R2 relations at once, as own-height-one classes h_c = h0 mod 2^D (clock D+5).
# usage: ex2.py <Nrel> <max D>.  Envelope: Keep classes (foot,img,leg,ji,ds,vl) x cells, sum of densities; Extra/Six/20871 filters not applied.
import sys,json,collections,math
from fractions import Fraction as F
S='<scratch>/'
NREL=int(sys.argv[1]); DMAX=int(sys.argv[2])
KC=json.load(open(S+'d8kc.json')); rows=json.load(open(S+'d8rows.json'))
top=[tuple(r) for r,w in json.load(open('<repo>/work/doofus8/kl2_21.json'))['rel'][:NREL]]
topset=set(top)
keep=set()
for k in ['foot','img','leg','ji','ds','vl']:
    for c,s in KC[k]: keep.add((c%s,s))
bym=collections.defaultdict(list); cellw=collections.defaultdict(float)
for r,m,idx,a,s in rows:
    fr=F(s,2304*m); p,q=fr.numerator,fr.denominator; k=q*a-p*(2098+2304*r)
    cellw[(r,m)]+=576.0*m/s
    if (p,q,k) in topset: bym[m].append((r,a,s,(p,q,k)))
print('rays in selected relations',sum(len(v) for v in bym.values()),file=sys.stderr)
def crt(r1,m1,r2,m2):
    g=math.gcd(m1,m2)
    if (r2-r1)%g: return None
    l=m1//g*m2
    return (r1+m1*((r2-r1)//g*pow(m1//g,-1,m2//g)%(m2//g)))%l,l
pieces=[]; idx={}; relw=collections.Counter()
for c0,s0 in keep:
    g=math.gcd(2304,s0)
    if (c0-2098)%g: continue
    L0=s0//g; tau=((c0-2098)//g*pow(2304//g,-1,L0))%L0 if L0>1 else 0
    for m,lst in bym.items():
        gg=math.gcd(m,L0); key=(m,gg)
        if key not in idx:
            d=collections.defaultdict(list)
            for x in lst: d[x[0]%gg].append(x)
            idx[key]=d
        for r,a,s,rel in idx[key].get(tau%gg,()):
            x,l=crt(tau,L0,r,m); v0=(x-r)//m; lm=l//m
            cs=s*lm; gbit=(cs&-cs).bit_length()-1; gam=(a+s*v0)%(1<<gbit)
            assert (gam-82)%32==0 and gbit>=5
            al=gbit-5; rho=((gam-82)//32*pow(9,-1,1<<al))%(1<<al) if al>0 else 0
            w=576.0*m/s/l; pieces.append((rel,al,rho,w)); relw[rel]+=w
tot=sum(relw.values())
# E2 total over all relations (same normalisation), from the caller run
E2=json.load(open('ex_caller.json'))['tot']
print('pieces',len(pieces),'selected relations carry %.4f of E2 (sum of densities)'%(tot/E2),file=sys.stderr)
full=collections.defaultdict(lambda: collections.defaultdict(float))
for rel,al,rho,w in pieces: full[al][rho]+=w
amax=max(full); pre=[collections.defaultdict(float) for _ in range(amax+1)]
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
a=82;o1=0;b=737;o2=0
for _ in range(5): o1+=a&1; a=T(a); o2+=b&1; b=T(b)
stack=[(0,0,a,o1,b,o2)]; out=[]; nodes=0
while stack:
    rho,dl,a,o1,b,o2=stack.pop(); nodes+=1
    w=weight(rho,dl)
    if w==0.0: continue
    if o1==o2+2 and a==b: out.append([rho,dl,dl+5,w,a,3**o1*9]); continue
    if dl>=DMAX: continue
    for e in (0,1):
        a1=a+3**o1*9*e; b1=b+3**(o2+2)*9*e
        stack.append((rho+(e<<dl),dl+1,T(a1),o1+(a1&1),T(b1),o2+(b1&1)))
print('nodes',nodes,'merged cylinders',len(out),'merged share of E2 %.5f (of the selected relations %.5f)'%(sum(x[3] for x in out)/E2,sum(x[3] for x in out)/tot))
by=collections.defaultdict(lambda:[0,0.0])
for x in out: by[x[2]][0]+=1; by[x[2]][1]+=x[3]
z=0;nc=0
for j in sorted(by): z+=by[j][1]; nc+=by[j][0]; print('clock<=%d cylinders %d cum share of E2 %.5f'%(j,nc,z/E2))
# attribution by relation
cyl=collections.defaultdict(dict)
for i,x in enumerate(out): cyl[x[1]][x[0]]=i
att=collections.defaultdict(collections.Counter); relm=collections.Counter()
for rel,al,rho,w in pieces:
    for dl,d in cyl.items():
        if dl<=al:
            i=d.get(rho&((1<<dl)-1))
            if i is not None: att[i][rel]+=w; relm[rel]+=w
        # dl>al
    # cylinders deeper than the piece
for i,x in enumerate(out):
    rho,dl=x[0],x[1]
    for rel in top: pass
deep=[(i,x) for i,x in enumerate(out)]
pf=collections.defaultdict(lambda: collections.defaultdict(list))
for rel,al,rho,w in pieces: pf[al][rho].append((rel,w))
for i,x in deep:
    rho,dl=x[0],x[1]
    for al in pf:
        if al<dl:
            for rel,w in pf[al].get(rho&((1<<al)-1),()): att[i][rel]+=w*2.0**(al-dl); relm[rel]+=w*2.0**(al-dl)
print('per relation: share of E2, merged fraction of the relation, merged share of E2')
for rel in top:
    if relm[rel]>0: print('  c=(%d*B%+d)/%d  %.4f  %.4f  %.5f'%(rel[0],rel[2],rel[1],relw[rel]/E2,relm[rel]/relw[rel],relm[rel]/E2))
order=sorted(range(len(out)),key=lambda i:-out[i][3])
z=0
print('top cylinders: <h0, D, j, y0, ys, 0>  share of E2, cumulative, main relation')
for i in order[:40]:
    x=out[i]; z+=x[3]; mr=att[i].most_common(1)[0][0] if att[i] else None
    print('  ⟨%d, %d, %d, %d, %d, 0⟩  %.5f %.5f  %s'%(x[0],x[1],x[2],x[4],x[5],x[3]/E2,z/E2,mr))
for N in (20,50,100,200,500): print('top',N,'share of E2 %.5f'%(sum(out[i][3] for i in order[:N])/E2))
json.dump(dict(E2=E2,tot=tot,cyl=[(str(out[i][0]),out[i][1],out[i][2],out[i][3]/E2,str(out[i][4]),str(out[i][5]),[list(k)+[v/E2] for k,v in att[i].most_common(3)]) for i in order]),open('ex2.json','w'))
