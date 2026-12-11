import json
from fractions import Fraction as F
from collections import Counter
D=json.load(open('<repo>/work/footprints/donors.json'))
print({k:len(v) for k,v in D.items()})
def v(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e
def crt2(S,C):
    a=v(S,2); return a, C%(1<<a), S>>a, C%(S>>a)
# Floor comp-five classes as (A, rho) : c = rho mod 2^A (2-adic part only), tag, 3-part
out=[]
LOW=D['ExtraCheap']+D['InteriorDonors']
def add(A,rho,tag,b):
    # intersect with c = 50 mod 256
    if A<8:
        for r in range(rho,256,1<<A):
            if r==50: out.append((8,50,tag,b))
    elif rho%256==50: out.append((A,rho,tag,b))
for S,C in LOW:
    a,r2,M3,r3=crt2(S,C); add(a,r2,'low',v(S,3))
# 127-image: c=36658+82944 t, Foot(65170+147456 t)
def image(lst,c0,cm,f0,fm,tag):
    for S,C in lst:
        a=v(S,2); M=1<<a
        # fm*t = C-f0 mod 2^a
        g=v(fm,2); 
        if a<=g:
            if (C-f0)%M: continue
            ts=[(0,0)]
        else:
            if (C-f0)%(1<<g): continue
            mod=1<<(a-g); t0=((C-f0)>>g)*pow(fm>>g,-1,mod)%mod; ts=[(t0,a-g)]
        for t0,e in ts:
            A=e+v(cm,2); add(A,(c0+cm*t0)%(1<<A),tag,v(S,3))
image(D['Foot'],82+288*127,288*288,82+288*226,288*512,'img127')
image(LOW,82+288*1007,288*1728,82+288*4775,288*8192,'img1007')
print('floor comp5 2-adic classes',len(out),Counter(t for _,_,t,_ in out))
def prefix(x,A):
    # x residue mod 2^A ; returns evens count along A steps, treating as 2-adic
    e=0; M=1<<A; mult=1; # track x as integer representative; use exact: value after steps = (3^o x + k)/2^n
    y=x; mod=M
    for i in range(A):
        if y%2==0: e+=1; y//=2
        else: y=(3*y+1)//2
        mod//=2; 
    return e
res=[]
for A,rho,tag,b in set(out):
    e1=prefix(rho,A); e2=prefix((9*rho-1)%(1<<A),A)
    anchor = (rho-(-206))%(1<<A)==0
    res.append((e1,e2,A,rho,tag,b,anchor))
res.sort()
print('anchor(-206) classes:',sum(r[6] for r in res))
print('hist E_w type c (non-anchor):',sorted(Counter(r[0] for r in res if not r[6]).items()))
print('hist E_w type 9c-1 (non-anchor):',sorted(Counter(r[1] for r in res if not r[6]).items()))
print('hist A:',sorted(Counter(r[2] for r in res).items()))
for r in res[:15]: print(r)
json.dump(res,open('floorclasses.json','w'))
