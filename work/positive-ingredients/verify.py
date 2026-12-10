# Verify closed forms of three one-gate Mersenne families and the 2-adic-ball obstruction.
import sys
D=sys.argv[1]
L={'H':(2,0,1,0),'D':(1,0,2,0),'O':(2,1,3,2),'I':(3,2,2,1),'G':(144,10,1296,89),'R':(1296,89,144,10),'A':(2,1,8,5),'J':(8,5,2,1)}
rows={(int(r),int(h)):w for r,h,w in (l.split() for l in open(D))}
def T(x): return x>>1 if not x&1 else (3*x+1)>>1
def reach(x,y,lim=10**6):
    # does the forward T-orbit of x hit y?
    for _ in range(lim):
        if x==y: return True
        if x==1: return False
        x=T(x)
def trace(n,w):
    x=n; par=None
    for ch in w:
        m,d,Mm,Dd=L[ch]; assert x%m==d,(ch,)
        if ch=='G': par=x
        x=Mm*((x-d)//m)+Dd
        if ch=='R': par=x
    return par,x
fams=[((1471,1728),1,18,lambda j:(2**(j+5)-34)//3,lambda j:81*2**(j-7)-1),
      ((6783,10368),0,54,lambda j:(2**(j+7)-38)//9,lambda j:(2**j-1)//3),
      ((85503,124416),88,162,lambda j:(2**(j+15)-578)//27,lambda j:2**(j-1))]
for (r,h),j0,per,cf,of in fams:
    w=rows[(r,h)]; js=[j for j in range(12,2000) if (2**j-1-4*r-3)%(4*h)==0]
    assert all(j%per==j0 for j in js) and js==[j for j in range(js[0],2000,per)],js[:5]
    for j in js[:8]:
        n=2**j-1; c,y=trace(n,w); assert c==cf(j) and y==of(j) and c%144==10
        # source does not drop within size(n)=j steps
        x=n
        for _ in range(j+1): assert x>=n; x=T(x)
    print('row',(r,h),'word',w,'gate',[ch for ch in w if ch in 'GR'],'j =',j0,'mod',per,'first j',js[:3],'closed forms OK')
# T-only parts: c_j ~ n_j (common descendant) and 9c_j-1 ~ output, checked by forward orbits, for family 1
for j in (19,37,55):
    c=(2**(j+5)-34)//3; assert reach(c,2**j-1) and reach(2**j-1,3**j-1)
    o=81*2**(j-7)-1; assert reach(o,3**(j-3)-1)
    x=9*c-1; s=set()
    while x!=1: s.add(x); x=T(x)
    x=o
    while x not in s and x!=1: x=T(x)
    print('j',j,'9c-1 and output share a forward orbit point above 1:',x!=1 or 1 in s, x.bit_length())
# Mirror (3x-1) basins
CYC={1:1,2:1,5:5,7:5,10:5}
for x in [17,25,37,55,82,41,61,91,136,68,34]: CYC[x]=17
def basin(m):
    x=m
    while x not in CYC:
        x=(3*x-1)>>1 if x&1 else x>>1
    return CYC[x]
print('b : least t with Y=3^b*t = 7 mod 8 and basin(27Y+1)!=basin(Y+1) | least t with basin(Y+1)!=1   (3x-1 world)')
res=[]
for b in range(0,61):
    t1=t2=None; t=1
    while t1 is None or t2 is None:
        Y=3**b*t
        if Y%8==7 and t%3:
            if t1 is None and basin(27*Y+1)!=basin(Y+1): t1=t
            if t2 is None and basin(Y+1)!=1: t2=t
        t+=1
    res.append((b,t1,t2))
print(res)
