import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fam import *
random.seed(1)
print('3^18*8571 mod 16384 =',3**18*C%16384,'(7293 would allow the 3-step visitor at the tower)')
tot=0; flags=0; hflags=0; lflags=0; liveok=0; livefail=0
summary=[]
for s in range(4,38):
    word=(1,)*s+(0,)
    f=(2**104*3**(s+7)).bit_length()
    r0=0
    while 3**(r0+21)<2**(r0+21+f): r0+=1
    # ternary targets valid for this s (candidate depends on n mod 4096*2187; dyadic part fixed)
    n0,_=member(word,r0,1)
    dy=n0%4096
    terns=[t for t in range(2187) if t%3 and candidate((dy+4096*((t-dy)*pow(4096,-1,2187)%2187)))]
    summary.append((s,r0,dy,len(terns)))
    if not terns: continue
    for r in [0,1,41,r0,r0+1,r0+7,r0+random.randrange(8,300)]:
        for t in random.sample(terns,min(3,len(terns))):
            for idx in (0,1,5):
                n,mod=member(word,r,t,idx)
                assert mod==2**(s+1+r+125)*2187
                assert n%2187==t and candidate(n) and not ortv_covered(n) and switch(n) is None and n%128!=39 and n%3!=0
                u=(n+1)>>s; assert n==2**s*u-1 and u%2==1
                U=it(n,s+1); w=(U+1)>>(r+21)
                assert U==2**(r+21)*w-1 and 3**s*u+1==2**(r+22)*w and (3**r*w)%M==C
                a=2**r*w-1
                assert 0<a<n and it(n,s+1+r+125)==it(a,r+104)
                assert (U-1)//2>=n and U>=2*n+1
                # arbitrary-time half-companion scan through the merge time
                x=n
                for i in range(0,s+1+r+125+1):
                    if switch(x) and (x-1)//2<n:
                        flags+=1
                        if r>=r0 and idx==0 and i<=n.bit_length(): hflags+=1
                        if r>=r0 and idx==0: lflags+=1
                    x=T(x)
                if r>=r0 and idx==0:
                    if live(n): liveok+=1
                    else: livefail+=1
                tot+=1
print('live-certified: flags within binary horizon',hflags,'; flags up to merge time',lflags);print('instances',tot,'arbitrary-time half-companion flags',flags,'live ok',liveok,'live fail',livefail)
for x in summary: print('s=%d r0=%d n mod 4096=%d ternary targets=%d'%x)
