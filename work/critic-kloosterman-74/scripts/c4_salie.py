# q=l^2, b=1/4 mod q: compare K_{q,b}(n) with sum of e(r/q) over unit roots r^2=n (F (9), quoted in Section 5),
# and the period mean of f_bin(n) K(n), f_bin = squares of units with a root in [-q/4,q/4]; claimed limit 1/pi.
import math, cmath
for l in (7,11,31,61):
    q=l*l; b=pow(4,-1,q)
    root=[cmath.exp(2j*math.pi*t/q) for t in range(q)]
    units=[a for a in range(1,q) if a%l]
    inv={a:pow(a,-1,q) for a in units}
    K=[sum(root[(a*n+b*inv[a])%q] for a in units)/math.sqrt(q) for n in range(q)]
    R=[0j]*q
    for r in units: R[r*r%q]+=root[r]
    err=max(abs(K[n]-R[n]) for n in range(q) if n%l)
    errc=max(abs(K[n]-R[n].conjugate()) for n in range(q) if n%l)
    nonunit=max(abs(K[n]) for n in range(0,q,l))
    mean=sum(root[r] for r in units if min(r,q-r)<=q/4)/q
    print(l,q,"max|K-roots| on units",round(err,12),"(conj:",round(errc,12),") max|K| on multiples of l",round(nonunit,6),"period mean f_bin*K",round(mean.real,6),"1/pi",round(1/math.pi,6))
