# helper anchors in an exact LowDonors sub-family (Interior.Donors congruences + DirectSupport rays), integer anchors c0<0
import sys,re,json,math,glob
X=sys.argv[1]; N=int(sys.argv[2]); anchors=list(map(int,sys.argv[3:]))
def v(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e
# Interior.Donors: PathData receipt gates from the NEW bundle
gates=set()
for fn in sorted(glob.glob(X+'/Row314InteriorBooks*.lean')):
    for line in open(fn,encoding='utf8'):
        if line.startswith('def '):
            for c,s in re.findall(r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩',line): gates.add((int(s),int(c)%int(s),'I'))
nI=len(gates)
for c,s in re.findall(r'Donors \((\d+)\+(\d+)\*t\)',open(X+'/Row314DirectSupport.lean',encoding='utf8').read()): gates.add((int(s),int(c)%int(s),'D'))
old=json.load(open('<repo>/work/footprints/donors.json'))['InteriorDonors']
print('interior gates new bundle',nI,'old',len(set(map(tuple,old))),'same',{(s,c) for s,c,_ in gates if _=='I'}=={(s,c%s) for s,c in old},'direct',len(gates)-nI,flush=True)
REP={-1:-1,-5:-10,-7:-10,-10:-10}
for x in [-17,-25,-37,-55,-82,-41,-61,-91,-136,-68,-34]: REP[x]=-136
LAP={-1:(1,1),-10:(3,2),-136:(11,7)}
memo={-1:(-1,0,0),-10:(-10,0,0),-136:(-136,0,0)}
def tc(x):
    path=[]; 
    while x not in memo:
        path.append(x); x=x//2 if x%2==0 else (3*x+1)//2
    rep,n,o=memo[x]
    for y in reversed(path):
        n+=1; o+=y%2; memo[y]=(rep,n,o)
    return memo[path[0]] if path else memo[x]
def pair(a,b,A,Bb):
    if A[0]!=a[0] or Bb[0]!=b[0]: return None
    L1,o1=LAP[a[0]]; L2,o2=LAP[b[0]]
    n1,s1=A[1]-a[1],A[2]-a[2]; n2,s2=Bb[1]-b[1],Bb[2]-b[2]
    det=-L1*o2+L2*o1; r1,r2=n2-n1,s2-s1
    if det==0:
        if r1%L1 or r2%o1 or r1//L1!=r2//o1: return None
        return n1,s1,True
    dm=(r1*(-o2)+L2*r2); dm2=(L1*r2-o1*r1)
    if dm%det or dm2%det: return None
    m=dm//det
    return n1+m*L1,s1+m*o1,False
lg=math.log2(3)
for h0 in anchors:
    B0=82+288*h0; a=tc(B0); b=tc(9*B0-1); cap=65 if h0%2 else 30
    res=[]
    for S,C,kind in gates:
        if math.gcd(S,2304) and (C-2098)%math.gcd(S,2304): continue
        b3=v(S,3)
        # c0 = C mod S and = 2098 mod 2304
        g=math.gcd(S,2304); M=S//g*2304
        # solve via stepping
        c=C
        while c%2304!=2098: c+=S
        c0=c-M
        for t in range(N):
            hp=(c0-82)//288
            if hp%32768!=20871:
                r=pair(a,b,tc(c0),tc(9*c0-1))
                if r:
                    n,s,free=r
                    if free:
                        L1,o1=LAP[a[0]]
                        m=max(0,-(-(s-(2-b3))//o1)); n-=m*L1; s-=m*o1
                    if s<=2-b3 and n-s*lg<cap: res.append((round(n-s*lg,2),hp,n,s,free,kind,S,C,b3,v(S,2)))
            c0-=M
    res.sort(key=lambda x:(abs(x[1])))
    print('== anchor',h0,'B0',B0,a,b,'cells',len(res),flush=True)
    for x in res[:12]: print('  ',x)
    json.dump(res,open('cells_%d.json'%h0,'w'))
