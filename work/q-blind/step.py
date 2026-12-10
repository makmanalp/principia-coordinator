# 3x-1 mirror of Step on S.  T(m)=m/2 or (3m-1)/2 on positive m.  Gate': P(m) <-> P(9m+1), m = 134 mod 144.
import sys, pickle
K=196609
rows=pickle.load(open(sys.argv[1],'rb'))
def T(m): return m//2 if m%2==0 else (3*m-1)//2
CYC={1:1,5:5,7:5}
c=17
while True:
    CYC[c]=17; c=T(c)
    if c==17: break
memo={}
def basin(m):
    path=[]
    x=m
    while x not in CYC and x not in memo:
        path.append(x); x=T(x)
        assert len(path)<100000
    b=CYC.get(x) or memo[x]
    for y in path:
        if y<10**7: memo[y]=b
    return b
def drops(n):
    x=n
    for _ in range(n.bit_length()+1):
        if 0<x<n: return True
        x=T(x)
    return False
# details for exceptional and cycle sources
def rowof(m):
    n=-m
    for r,h,a,s,g in rows:
        if (n-4*r-3)%(4*h)==0:
            j=(n-4*r-3)//(4*h); return r,h,-(a+s*j),[-(c+e*j) for c,e in g]
for m in (1,5,17,25,37,41,61):
    r,h,mp,gs=rowof(m)
    print('source',m,'basin',basin(m),'row',(r,h),'-> m\'=',mp,'basin',basin(mp),'gates',[(p,basin(p),basin(9*p+1)) for p in gs])
LIM=9*K*8
S={}
ngate=0
for r,h,a,s,g in rows:
    for c,e in g:
        ngate+=1
        i=1
        while e*i-c<=LIM:
            p=e*i-c; m=4*h*i-4*r-3
            assert p>0 and p%144==134 and p<K*m
            if p not in S and not drops(m): S[p]=m
            i+=1
print('gate rays',ngate,'S\' members <=',LIM,':',len(S))
bad=sorted(p for p in S if basin(p)!=basin(9*p+1))
print('failing gates in S\':',len(bad),'first',[(p,S[p],basin(p),basin(9*p+1)) for p in bad[:6]])
bad1=sorted(p for p in S if (basin(p)==1)!=(basin(9*p+1)==1))
print('failing for P=reaches 1:',len(bad1),'first',[(p,S[p],basin(p),basin(9*p+1)) for p in bad1[:6]])
# all profile parents (ignoring S'): first failing gates
allbad=[(p,basin(p),basin(9*p+1)) for p in range(134,200000,144) if (basin(p)==1)!=(basin(9*p+1)==1)]
print('first failing gates among all m=134 mod 144:',allbad[:6],'count below 2e5:',len(allbad),'of',len(range(134,200000,144)))
adm=[(p,basin(p),basin(9*p+1)) for p in range(8,400,9) if (basin(p)==1)!=(basin(9*p+1)==1)]
print('admissible (8 mod 9) failing:',adm[:8])
