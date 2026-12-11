import sys
from fractions import Fraction as F
def T(x): return (3*x+1)//2 if x&1 else x//2
def Tk(x,k):
    for _ in range(k): x=T(x)
    return x
def step(f):
    a,A=f
    if a&1: return ((3*a+1)//2,3*A//2)
    return (a//2,A//2)
s2=1289945088
# verify row 18808 claims
for t in list(range(200))+[331+2187*u for u in range(200)]:
    n=1661904667+s2*t; B=196608*n+212362
    v=10648199735+8264970432*t
    assert Tk(B,26)==v and Tk(9*B-1,26)==3*v-4==Tk(n,10)-6, t
print('18808 ok')
def run(M):
    t0,dt=331,2187
    n=(1661904667+s2*t0,s2*dt); v=(10648199735+8264970432*t0,8264970432*dt)
    up=(3*v[0]-4,3*v[1]); ny=(up[0]+6,up[1])
    hist={}
    def rec(lo,up,ny,n,st,depth,w,k):
        # st: [lo paid?, up paid?]
        st=list(st)
        while True:
            if lo==up: hist[('lo=up',k)]=hist.get(('lo=up',k),0)+w; return
            if not st[0]:
                if lo==ny: st[0]='m'; hist[('lo=ny',k)]=hist.get(('lo=ny',k),0)+w
                elif lo[0]<=n[0] and lo[1]<=n[1]: st[0]='d'
            if not st[1]:
                if up==ny: st[1]='m'; hist[('up=ny',k)]=hist.get(('up=ny',k),0)+w
                elif up[0]<=n[0] and up[1]<=n[1]: st[1]='d'
            if st[0] and st[1]: hist[('both',st[0]+st[1])]=hist.get(('both',st[0]+st[1]),0)+w; return
            if lo[1]&1: break
            lo,up,ny=step(lo),step(up),step(ny); k+=1
        if depth==M:
            key=('open',str(st)); hist[key]=hist.get(key,0)+w; return
        for b in (0,1):
            g=lambda f:(f[0]+b*f[1],2*f[1])
            rec(g(lo),g(up),g(ny),g(n),st,depth+1,w/2,k)
    rec(v,up,ny,n,[0,0],0,F(1),0)
    return hist
h=run(int(sys.argv[1]))
for k in sorted(h,key=str): print(k,float(h[k]))
