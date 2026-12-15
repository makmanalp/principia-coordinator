# independent integer replay of the leaves printed by pairforest (dbg mode). stdlib only.
import sys,re
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def orb(n,k):
    o=[n]; a=[0]
    for _ in range(k):
        a.append(a[-1]+(o[-1]&1)); o.append(T(o[-1]))
    return o,a
ok=bad=0
for line in open(sys.argv[1]):
    m=re.match(r"LEAF (H.) r=(\d+) k=(\d+) i=(\d+) j=(\d+) p=(\d+) s=(\d+) d=(\d+) xp0=(-?\d+)",line)
    if not m: continue
    cls=m.group(1); r,k,i,j,p,s,d,xp0=map(int,m.groups()[1:])
    good=True
    for u in list(range(0,40))+[10**9+7, 123456789123, -5, -77, -10**6-3]:
        x=r+2**k*u; xp=xp0+3**d*2**(k-s)*u
        if xp%8!=5: good=False; break
        if u>=1 and not (0<xp<x): good=False; break
        ox,_=orb(x,i); oy,_=orb(3*x,j)
        if cls=='Hs':
            q=j-s
            if q<0 or i-p!=s: good=False;break
            a1,_=orb(xp,p); b1,_=orb(3*xp,q)
            if a1[-1]!=ox[-1] or b1[-1]!=oy[-1]: good=False; break
        else:
            # crossed: T^q(3x') = T^i x with q=i-s ; T^p x' = T^j(3x) with p=j-s
            q=i-s; pp=j-s
            if q<0 or pp<0: good=False;break
            a1,_=orb(3*xp,q); b1,_=orb(xp,pp)
            if a1[-1]!=ox[-1] or b1[-1]!=oy[-1]: good=False; break
    if good: ok+=1
    else:
        bad+=1
        if bad<5: print("BAD",line.strip())
print("leaves ok",ok,"bad",bad)
