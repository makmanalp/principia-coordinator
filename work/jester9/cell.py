# exact (k mod 6, u mod 2^m) cells at a centre where helper (j,i) meets on both arms at a fixed pair of clocks; direct iteration, no formulas
import sys,random
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,s):
    for _ in range(s): n=T(n)
    return n
def first(B,c,k,win=14):
    # least (p,q) window: T^(k+5+p) B == T^(k+5+q) c, p,q<win
    ob=[it(B,k+5)]; oc=[it(c,k+5-8)]
    for _ in range(win): ob.append(T(ob[-1]))
    for _ in range(win+8): oc.append(T(oc[-1]))
    best=None
    for p,x in enumerate(ob):
        for q,y in enumerate(oc):
            if x==y and abs(x)>20:
                if best is None or p+q<sum(best): best=(p,q-8)
    return best
hs=int(sys.argv[1]); mult=int(sys.argv[2]); m=int(sys.argv[3]); per=int(sys.argv[4]); j,i=int(sys.argv[5]),int(sys.argv[6])
Bs=82+288*hs; random.seed(3); found=[]
for k0 in range(per):
    for u0 in range(1,1<<m,2):
        sig=None; ok=True
        for trial in range(25):
            k=240+((k0-240)%per)+per*random.randrange(0,60)
            u=(u0*pow(mult,-1,1<<m))%(1<<m)+(random.getrandbits(90)<<m)   # u' with mult*u' = u0 mod 2^m
            u=u*mult
            assert u%(1<<m)==u0 and u%mult==0
            B=Bs+288*(1<<k)*u; c=Bs+288*(1<<(k-j))*3**i*u
            s=(first(B,c,k),first(9*B-1,9*c-1,k))
            if s[0] is None or s[1] is None or (sig is not None and s!=sig): ok=False;break
            sig=s
        if ok: found.append((k0,u0,sig))
print('centre',hs,'helper',(j,i),'u multiple of',mult,': cells (k mod %d, u mod %d) with fixed-clock meetings on both arms: %d of %d'%(per,1<<m,len(found),per*(1<<(m-1))))
for f in found: print('  k=%d mod %d, u=%d mod %d: lower T^(k+5+%d)B=T^(k+5+%d)c ; upper T^(k+5+%d)(9B-1)=T^(k+5+%d)(9c-1)'%(f[0],per,f[1],1<<m,f[2][0][0],f[2][0][1],f[2][1][0],f[2][1][1]))
