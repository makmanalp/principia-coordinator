# Residual-weighted share of callers in drop1 subclasses (sampling). Dunce11
import sys,json,random,bisect,collections
sys.path.insert(0,"<repo>/work/doofus8"); from r2lib import *
FD=json.load(open('footdrop.json'))
def resid(h):
    fl,md=classify(h)
    if not fl and not md: return None
    if h%32768==20871 or Six(h): return None
    if Extra(h,1 if fl else 2**65): return None
    return 'F' if fl else 'M'
rnd=random.Random(int(sys.argv[1])); n=int(sys.argv[2])
for nd in ['87','97','1951','1988','2007']:
    rows=FD[nd]; cum=[];z=0.0
    for r in rows: z+=1.0/r[1]; cum.append(z)
    acc=collections.Counter(); tot=0.0; nres=0
    for it in range(n):
        i=min(bisect.bisect_left(cum,rnd.random()*z),len(rows)-1); f0,MF=rows[i][0],rows[i][1]
        b=f0+MF*rnd.getrandbits(500); h=(b-82)//288
        kind=resid(h)
        if kind is None: continue
        hitrows=[r for r in rows if b%r[1]==r[0]]; mult=len(hitrows)
        keys={r[2] for r in hitrows}
        key='drop1' if 'drop1' in keys else 'only1' if 'only1' in keys else 'needs1'
        acc[(kind,key)]+=1.0/mult; tot+=1.0/mult; nres+=1
    print('node',nd,'samples',n,'residual',nres,{k:round(x/tot,4) for k,x in sorted(acc.items())})
