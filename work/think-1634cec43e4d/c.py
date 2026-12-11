import sys
from fractions import Fraction as F
sys.setrecursionlimit(10000)
# affine forms a + A*z, z>=0 integer free. step on form requires A even (or split)
def step(f):
    a,A=f
    if a&1: return ((3*a+1)//2,3*A//2)
    return (a//2,A//2)
def run(forms0, paidtest, M):
    # forms0: dict name->(a,A) all with same A 2-valuation. returns measures
    res={'merge':F(0),'desc':F(0),'open':F(0)}
    hist={}
    def rec(forms,depth,w,k):
        # advance while A even
        while True:
            r=paidtest(forms,k)
            if r: res[r]+=w; hist.setdefault((r,k),F(0)); hist[(r,k)]+=w; return
            if any(A&1 for a,A in forms.values()): break
            forms={nm:(step(f) if nm in ('x','y','lo') else f) for nm,f in forms.items()}; k+=1
        if depth==M: res['open']+=w; return
        for b in (0,1):
            rec({nm:(a+b*A,2*A) for nm,(a,A) in forms.items()},depth+1,w/2,k)
    rec(forms0,0,F(1),0)
    return res,hist
# Row 18717, t=960+6561u ; n, y=T^14 n, x=y-1
s=107495424;S=3**18
def row17(M,usemerge=True,usedesc=True):
    t0,dt=960,6561
    n=(113994523+s*t0, s*dt); y=(410843669+S*t0,S*dt); x=(y[0]-1,y[1])
    def test(f,k):
        if usemerge and f['x']==f['y']: return 'merge'
        # descent: x below n+Delta-1 for all z>=0
        if usedesc and f['x'][0]<=f['n'][0] and f['x'][1]<=f['n'][1]: return 'desc'
        return None
    return run({'x':x,'y':y,'n':n},test,M)
for M in (8,12,16,20):
    r,h=row17(M); print(M,{k:float(v) for k,v in r.items()})
r,h=row17(16,usedesc=False); print('merge only',{k:float(v) for k,v in r.items()})
r,h=row17(16,usemerge=False); print('desc only',{k:float(v) for k,v in r.items()})
