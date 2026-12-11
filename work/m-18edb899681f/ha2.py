import sys,math
sys.argv=['x']
exec(open('helper_anchor.py').read().split("for label,h0")[0])
# h=-2/3: both cycles are the -17 cycle (len 11, 7 odd): need n1-n2 = 11k, s1-s2 = 7k (same k); then (n,s)=(n1+11m, s1+7m), any m
B0=F(-110); a=to_cycle(B0); b=to_cycle(9*B0-1)
print('B0 data',a,'9B0-1 data',b, 'direct: n2-n1=',b[1]-a[1],'s2-s1=',b[2]-a[2])
cnt={}; ex={}
for d in (0,1,2):
    for p in range(-60000,0):
        if p%3==0 and d>0: continue
        c0=F(p,3**d); A=to_cycle(c0); Bb=to_cycle(9*c0-1)
        if not(A and Bb) or A[0]!=a[0] or Bb[0]!=b[0]: continue
        n1,s1=A[1]-a[1],A[2]-a[2]; n2,s2=Bb[1]-b[1],Bb[2]-b[2]
        if (n2-n1)%11 or (s2-s1)%7 or (n2-n1)//11!=(s2-s1)//7: continue
        def germ(mod,res): return (c0.numerator*pow(c0.denominator,-1,mod)-res)%mod==0
        typ='comp5' if germ(256,2098%256) else 'own1' if germ(64,82%64) else 'row314other' if germ(32,82%32) else 'row244' if germ(32,244%32) else 'other'
        cnt[typ]=cnt.get(typ,0)+1; ex.setdefault(typ,[]).append((c0,n1,s1))
for t in cnt: print(t,cnt[t],ex[t][:3])
# h=-1 comp5 broader
B0=F(-206); best=None
for d in (0,1,2,3):
    for p in range(-400000,0):
        if d and p%3==0: continue
        c0=F(p,3**d)
        if (c0.numerator*pow(c0.denominator,-1,256)-50)%256: continue
        r=pair_data(B0,c0)
        if r and r!=(0,0):
            lr=r[0]-r[1]*math.log2(3)
            if best is None or lr<best[0]: best=(lr,c0,r)
print('h=-1 comp5 best',best)
