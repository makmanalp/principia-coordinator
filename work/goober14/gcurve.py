# sampled closure game at grade 0 for B=244+576t: gates = smaller members v=244+576t' (v<B) met on either orbit:
#   N: v -> 9v-1 ;  U: 9v-1 -> v.  Same-time meet of the two reachable sets. Records first depth for gate-free (plain orbits) and gated.
import random,sys,bisect
N=int(sys.argv[1]); DMAX=int(sys.argv[2]); seed=int(sys.argv[3]); CAP=int(sys.argv[4]) if len(sys.argv)>4 else 4000
random.seed(seed); f0=[]; f1=[]; mx=0
def close(S,B):
    add=[]
    for v in S:
        r=v%576
        if r==244 and v<B: add.append(9*v-1)
        if v%81==8:
            w=(v+1)//9
            if w%576==244 and w<B: add.append(w)
    S.update(add)
for it in range(N):
    t=random.getrandbits(DMAX+64); B=244+576*t; x=B; y=9*B-1; X={x}; Y={y}; g0=g1=None
    for m in range(1,DMAX+7):
        x=(3*x+1)>>1 if x&1 else x>>1
        y=(3*y+1)>>1 if y&1 else y>>1
        if g0 is None and x==y: g0=m-6
        X={(3*v+1)>>1 if v&1 else v>>1 for v in X}; Y={(3*v+1)>>1 if v&1 else v>>1 for v in Y}
        if len(X)<CAP: close(X,B)
        if len(Y)<CAP: close(Y,B)
        if not X.isdisjoint(Y): g1=m-6; break
    mx=max(mx,len(X),len(Y)); f0.append(g0 if g0 is not None and (g1 is None or g0<=g1) else None); f1.append(g1)
    if it%100==99: print('#',it+1,'maxset',mx,flush=True)
a=sorted(f for f in f0 if f is not None); b=sorted(f for f in f1 if f is not None)
print('N',N,'DMAX',DMAX,'maxset',mx)
for d in [16,20,26,31,40,50,64,80,100,128,160,200,256,320,400,512,640,800,1024,1280,1536,2048,2560,3072,4096]:
    if d<=DMAX:
        k0=bisect.bisect_right(a,d); k1=bisect.bisect_right(b,d); print('d=%4d gatefree=%.4f closed(gated)=%.4f (+-%.4f)'%(d,k0/N,k1/N,(k1/N*(1-k1/N)/N)**.5),flush=True)
