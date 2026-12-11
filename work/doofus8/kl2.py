# R2 by affine relation c=(p*B+k)/q, plus Foot(c) test (hull proxy for the Shield). Doofus8
import sys,json,collections,math,random,bisect
from fractions import Fraction as F
sys.path.insert(0,"<repo>/work/doofus8"); from r2lib import *
seed=int(sys.argv[1]); n=int(sys.argv[2])
KC=json.load(open(S+'d8kc.json'))
prop=set()
for k in ['foot','img','leg','ji','ds','vl','cal']:
    for c,s in KC[k]: prop.add((c,s))
prop=sorted(prop,key=lambda x:(x[1],x[0]))
pm=collections.defaultdict(set)
for c,s in prop: pm[s].add(c)
cum=[];z=0.0
for c,s in prop: z+=2304.0/s; cum.append(z)
Z=z
rows=json.load(open(S+'d8rows.json'))
bycell=collections.defaultdict(list)
for r,m,idx,a,s in rows:
    fr=F(s,2304*m); p,q=fr.numerator,fr.denominator; k=q*a-p*(2098+2304*r)
    bycell[(r,m)].append((a,s,576.0*m/s,(p,q,k)))
# unconditional (all companion-five callers) weight per relation, exact
allrel=collections.Counter()
for (r,m),T in bycell.items():
    for a,s,w,rel in T: allrel[rel]+=576.0/s
def resid(h):
    fl,md=classify(h)
    if not fl and not md: return None
    if h%32768==20871 or Six(h): return None
    if Extra(h,1 if fl else 2**65): return None
    return 'F' if fl else 'M'
rnd=random.Random(seed); relw=collections.Counter(); tot=0.0; footw=0.0; nres=0; relcells=collections.defaultdict(set); small=0.0
for it in range(n):
    i=bisect.bisect_left(cum,rnd.random()*Z); c,s=prop[min(i,len(prop)-1)]
    b=c+s*rnd.getrandbits(700); h=(b-82)//288; t=(h-7)//8
    kind=resid(h)
    if not kind: continue
    mult=sum(1 for s2,R in pm.items() if b%s2 in R)
    ci=cell(t); r,m,idx,p0,p1=C[ci]; T=bycell[(r,m)]; v=(t-r)//m; nres+=1
    for a,s2,w,rel in T:
        relw[rel]+=w/mult; tot+=w/mult; relcells[rel].add((r,m))
        if w>1e-3 and Foot(a+s2*v): footw+=w/mult
        if w<=1e-3: small+=w/mult
print('n',n,'resid samples',nres,'R2 sum-density %.5e'%(Z*tot/n))
print('share of R2 mass whose terminal lies in the Foot hull (superset proxy of the Shield): %.4f (terminals of weight<=1e-3 untested: %.4f)'%(footw/tot,small/tot))
print('relations c=(p*B+k)/q :',len(relw))
cumw=0
for (p,q,k),w in relw.most_common(25):
    cumw+=w
    print('  c=(%d*B%+d)/%d  share %.4f cum %.4f  cells %d  | density if every comp-five caller were residual: %.3e'%(p,k,q,w/tot,cumw/tot,len(relcells[(p,q,k)]),allrel[(p,q,k)]))
json.dump(dict(rel=[(list(k),w/tot) for k,w in relw.most_common(2000)],tot=Z*tot/n),open('kl2_%d.json'%seed,'w'))
