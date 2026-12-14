# Own check of (4): mean of 1[n=r mod m] K(n) conj K(n+Delta) over one period lcm(m,q),
# straight from the definition of K_{q,b}; bound g^2 tau(q) |Delta| / (m q), g=gcd(m,q). stdlib floats.
import math, cmath
def K(q,b):
    out=[]
    units=[a for a in range(1,q+1) if math.gcd(a,q)==1]
    inv={a:(pow(a,-1,q) if q>1 else 0) for a in units}
    root=[cmath.exp(2j*math.pi*t/q) for t in range(q)]
    for n in range(q):
        out.append(sum(root[(a*n+b*inv[a])%q] for a in units)/math.sqrt(q))
    return out,len(units)
def tau(q): return sum(1 for d in range(1,q+1) if q%d==0)
tests=0; worst=0; worstcase=None; viol=0; zeros=0; even=0; tight=0
for q in range(2,61):
    tq=tau(q)
    for b in sorted(set([0,1,2,3,q-1,q//2,(q+1)//4])):
        Kq,phi=K(q,b)
        assert abs(sum(abs(x)**2 for x in Kq)/q-phi/q)<1e-9
        for m in sorted(set([1,2,3,4,5,6,8,9,12,16,18,32,q,2*q])):
            g=math.gcd(m,q); L=m*q//g
            for D in [1,-1,2,-3,5,8]:
                for r in range(min(m,4)):
                    s=0
                    for n in range(r,L,m):
                        s+=Kq[n%q]*Kq[(n+D)%q].conjugate()
                    mu=abs(s)/L
                    bound=g*g*tq*abs(D)/(m*q)
                    tests+=1; even+=(q%2==0)
                    if mu<1e-12: zeros+=1
                    ratio=mu/bound
                    if ratio>worst: worst=ratio; worstcase=(q,b,m,r,D,mu,bound)
                    if ratio>1+1e-9: viol+=1
                    if ratio>0.5: tight+=1
print("tests",tests,"even-moduli",even,"zeros",zeros,"violations",viol,"ratio>0.5:",tight)
print("worst ratio |mu|/bound",worst,"at (q,b,m,r,Delta,|mu|,bound)",worstcase)
