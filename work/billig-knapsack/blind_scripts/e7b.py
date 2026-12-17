# E7: large-deviation entropy rho(tau): log2 growth rate (per odd step) of closed gap sequences with
# h_i=log2(s_i/s_min)>=0 and mean 2^{-h_i} >= tau.  h' = h + alpha - g, 1<=g<=floor(h+alpha).
import math
ALPHA=math.log2(3)
def lam(beta,gamma,dh=0.04,Hmax=28.0,its=260):
    n=int(Hmax/dh)+1
    hs=[i*dh for i in range(n)]
    wt=[2**(beta*2**(-h)) for h in hs]
    trans=[]
    for i,h in enumerate(hs):
        row=[]
        g=1
        while h+ALPHA-g>=0:
            h2=h+ALPHA-g
            if h2<=Hmax:
                x=h2/dh; j=int(x); fr=x-j
                c=2**(gamma*(ALPHA-g))
                row.append((j,c*(1-fr)))
                if j+1<n and fr>0: row.append((j+1,c*fr))
            g+=1
        trans.append(row)
    f=[1.0]*n; l=1
    for _ in range(its):
        # (L f)(h) = wt(h) * sum_g c_g f(h')
        nf=[wt[i]*sum(c*f[j] for j,c in trans[i]) for i in range(n)]
        l=max(nf); f=[x/l for x in nf]
    return math.log2(l)
def Lam(beta):
    # minimize over gamma by golden section on [0.3,4]
    a,b=0.3,4.0; gr=(math.sqrt(5)-1)/2
    c=b-gr*(b-a); d=a+gr*(b-a); fc=lam(beta,c); fd=lam(beta,d)
    for _ in range(14):
        if fc<fd: b,d,fd=d,c,fc; c=b-gr*(b-a); fc=lam(beta,c)
        else: a,c,fc=c,d,fd; d=a+gr*(b-a); fd=lam(beta,d)
    return min(fc,fd),(a+b)/2
betas=[0,0.25,0.5,1,1.5,2,2.5,3,3.5,4,5,6,8,12]
L=[]
for b in betas:
    v,g=Lam(b); L.append(v); print("beta=%5.1f  Lambda=%.4f (gamma*=%.3f)"%(b,v,g),flush=True)
print("unconstrained check: Lambda(0) should be 1.5057 (=alpha*H(1/alpha))")
for tau in (0.05,0.1,0.2,0.3,0.4,0.5,0.542,0.6,0.65,0.7):
    rho=min(v-b*tau for v,b in zip(L,betas))
    print("tau=%.3f  rho(tau)<=%.3f bits/odd step ; exponent of E per odd step: rho-alpha=%.3f ; per k: %.3f"%(tau,rho,rho-ALPHA,(rho-ALPHA)/ALPHA))
