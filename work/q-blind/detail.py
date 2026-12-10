import sys, pickle
K=196609
rows=pickle.load(open(sys.argv[1],'rb'))
words={ (int(r),int(h)):w for r,h,w in (l.split() for l in open(sys.argv[2]))}
def T(m): return m//2 if m%2==0 else (3*m-1)//2
CYC={1:1,5:5,7:5}
for x in [17,25,37,55,82,41,61,91,136,68,34]: CYC[x]=17
def basin(m):
    x=m
    while x not in CYC: x=T(x)
    return CYC[x]
def drops(n):
    x=n
    for _ in range(n.bit_length()+1):
        if 0<x<n: return True
        x=T(x)
    return False
# universal checks on mirrored rays: parent e*i-c>0 and < K*(4h i-4r-3) for all i>=1
for r,h,a,s,g in rows:
    for c,e in g:
        assert e>c and (c-e)%144==10 and e-c<K*(4*h-4*r-3) and e<=K*4*h
print('ray bounds ok for all i>=1; rows (9,144):',[x for x in rows if x[0]==9 and x[1]==144],[x[4] for x in rows if x[0]==1471 and x[1]==1728])
# explicit mirrored chain from 17 (positive m, letters mirrored)
def chain(m):
    n=-m
    for (r,h),w in words.items():
        if (n-4*r-3)%(4*h)==0: break
    x=n; out=[m]; 
    for ch in w:
        if ch=='H': x//=2
        elif ch=='D': x*=2
        elif ch=='O': x=(3*x+1)//2
        elif ch=='I': x=(2*x-1)//3
        elif ch=='A': x=4*x+1
        elif ch=='J': x=(x-1)//4
        elif ch=='G': x=9*x-1; out.append('G')
        elif ch=='R': x=(x+1)//9; out.append('R')
        out.append(-x)
    return w,out
w,out=chain(17); print('17:',w); print(out)
# S' small members
small=[]
for r,h,a,s,g in rows:
    for c,e in g:
        i=1
        while e*i-c<=3000:
            m=4*h*i-4*r-3
            if not drops(m): small.append((e*i-c,m,(r,h)))
            i+=1
print("S' below 3000:",sorted(set(small)))
print([ (p,basin(p),9*p+1,basin(9*p+1)) for p in sorted(set(x[0] for x in small))])
# Three residual, mirrored: rows 224 (m=44 mod 288, height v2(m/4+5)), 303 (m=53 mod 144, v2(3m+1)), 314 (m=206 mod 288, v2((9m+2)/16))
def v2(x):
    v=0
    while x%2==0: x//=2; v+=1
    return v
fam={'224':(44,288,lambda m:m//4+5,range(3,28)),'303':(53,144,lambda m:3*m+1,range(4,27)),'314':(206,288,lambda m:(9*m+2)//16,range(1,26))}
tot=0
for name,(b,st,f,hs) in fam.items():
    res=[]
    for v in hs:
        # f(m) = 2^v * odd ; f affine in m: solve by scanning odd multiples
        u=1; found=None
        while found is None:
            y=(2**v)*u
            # invert f
            if name=='224': m=4*(y-5)
            elif name=='303': m=(y-1)//3 if (y-1)%3==0 else None
            else: m=(16*y-2)//9 if (16*y-2)%9==0 else None
            if m and m>0 and m%st==b:
                assert v2(f(m))==v
                if (basin(m)==1)!=(basin(9*m+1)==1): found=m
            u+=2
        res.append((v,found)); tot+=1
    print(name,res)
print('families',tot)
