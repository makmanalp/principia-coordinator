import sys; sys.path.insert(0,"<repo>/work/jester7")
from ap import *
sys.setrecursionlimit(10000)
B0,BS=65170,147456
FB=json.load(open('FB.json'))
gates=[(n,i,C,S) for n,f in FOOT.items() for i,(C,S) in enumerate(f)]
catlists={nm for _,_,nm in CAT}
EDGET=[(C,S) for n,i,C,S in gates if n in catlists]   # values of gates in catalogued books
# Used lists of TwoFamilyIndependentOne
used=re.findall(r'\| \S+ : Used (\S+)',open(A+'Row314TwoFamilyIndependentOneBooks.lean',encoding='utf8').read())
IO=lists('Row314IndependentOwnOne'); JO=lists('Row314JointOwnOne')
amb=[u for u in used if u in IO and u in JO and IO[u]!=JO[u]]
miss=[u for u in used if u not in IO and u not in JO]
print('Used lists',len(used),'ambiguous-different',len(amb),'missing',len(miss),miss[:5])
SIXD=set()
for u in used:
    for src in (IO,JO):
        if u in src: SIXD|=set(map(tuple,src[u]))
SIXD=sorted(SIXD); print('SixDonor ticket forms',len(SIXD))
def cheap_classes(b0,bs):
    """classes of s (with value thresholds) where CheapSix(b0+bs*s); list of (cls, minB, tag)"""
    out=[]
    assert b0%4608==946 and bs%4608==0
    for C2,S2 in SIXIM:
        c=solve(b0,bs,C2,S2)
        if c: out.append((c,C2,'img'))
    for C2,S2 in EDGET:
        c=solve(b0,bs,C2,S2)
        if c: out.append((c,C2,'edge'))
    for C2,S2 in SIXD:
        c=solve(b0,bs,C2,S2)
        if c: out.append((c,C2,'donor'))
    return out
def mu(X):
    X=reduce(X)
    if not X: return Fr(0)
    if X[0][1]==1: return Fr(1)
    m0=X[0][1]; p=2 if m0%2==0 else 3
    tot=Fr(0)
    for a in range(p):
        Y=[]
        for r,m in X:
            if m%p==0:
                if r%p==a: Y.append(((r-a)//p,m//p))
            else:
                # s=a+p*s' ; a+p s' = r mod m
                Y.append(((r-a)*pow(p,-1,m)%m if m>1 else 0,m))
        tot+=mu(Y)/p
    return tot
res=[]
for n,i,C,S,(r,m) in FB:
    books=[(fc,fs) for fc,fs,nm in CAT if nm==n]
    assert len(books)==1
    fc,fs=books[0]
    tau0=(B0+BS*r-C)//S; dt=BS*m//S
    b0=fc+fs*tau0; bs=fs*dt
    ch=cheap_classes(b0,bs)
    X=[c for c,_,_ in ch]
    d=mu(X)
    import collections
    tags=collections.Counter(t for _,_,t in ch)
    res.append(dict(name=n,idx=i,C=C,S=S,r=r,m=m,fc=fc,fs=fs,tau0=tau0,dt=dt,b0=b0,bs=bs,cheap=[(c[0],c[1],mb,t) for c,mb,t in ch],dens=[d.numerator,d.denominator]))
    print(n,i,'t=%d mod %d'%(r,m),'nclasses',len(X),dict(tags),'Shield share of ball',d,float(d), 'max 2-exp', max([ (c[1]&-c[1]).bit_length()-1 for c in X] or [0]), 'max3', max([c[1]//(c[1]&-c[1]) for c in X] or [1]))
json.dump(res,open('shield.json','w'))
foot=sum(Fr(1,x['m']) for x in res)
sh=sum(Fr(x['dens'][0],x['dens'][1])/x['m'] for x in res)
print('Foot density (sum, check disjoint):',foot,float(foot))
print('Shield density among t:',sh,float(sh)); print('non-Shield share of Foot buyers:',1-sh/foot,float(1-sh/foot))
