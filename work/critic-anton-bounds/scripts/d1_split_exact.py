# n-487677c27c spot-check, exact parts (Dingus52). stdlib only; nothing from the note's ZIP is imported or run.
# (a) the (9,9) form on Z+E8+E8+Z: u_z, a_Y preserve it, group law, formula (6)   (exact rationals)
# (b) E8 Gauss sums: |sum_{h in L/qL} e(a Q(h)/q)| = q^4 for q=2..6, all reduced a
# (c) the score exponent s(k)=k(2d+1-k), d=18: second difference -2l^2, first difference >= 2
# (d) exponent arithmetic of section 6
from fractions import Fraction as Fr
import itertools, random, cmath, math
A=[[0]*8 for _ in range(8)]
for i in range(8): A[i][i]=2
for i,j in [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(4,7)]: A[i][j]=A[j][i]=-1   # E8 Cartan matrix
def dot(x,y): return sum(x[i]*A[i][j]*y[j] for i in range(8) for j in range(8))
def Q(x): return dot(x,x)/2 if isinstance(x[0],Fr) else dot(x,x)//2
def F(v): return Q(v[0])-Q(v[1])
def B(v,w): return dot(v[0],w[0])-dot(v[1],w[1])
def QQ(q,v,m): return F(v)-q*m
def u(z,X): q,v,m=X; return (q,tuple(tuple(v[k][i]-q*z[k][i] for i in range(8)) for k in range(2)), m-B(z,v)+q*F(z))
def a(Y,X): q,v,m=X; return (q/Y,v,Y*m)
random.seed(52)
def rv(den): return tuple(Fr(random.randint(-9,9),den) for _ in range(8))
bad=0; n=0
for trial in range(300):
    X=(Fr(random.randint(-9,9)),(rv(1),rv(1)),Fr(random.randint(-9,9)))
    z=(rv(random.randint(1,7)),rv(random.randint(1,7))); w=(rv(random.randint(1,7)),rv(random.randint(1,7))); Y=Fr(random.randint(1,9),random.randint(1,9))
    n+=1
    if QQ(*u(z,X))!=QQ(*X): bad+=1
    if QQ(*a(Y,X))!=QQ(*X): bad+=1
    zw=tuple(tuple(z[k][i]+w[k][i] for i in range(8)) for k in range(2))
    if u(z,u(w,X))!=u(zw,X): bad+=1
    Yz=tuple(tuple(Y*z[k][i] for i in range(8)) for k in range(2))
    if a(Y,u(z,a(1/Y,X)))!=u(Yz,X): bad+=1
    # formula (6): null vector (q,v,F(v)/q) -> (q/S, v-qz, (S/q)F(v-qz))
    q=Fr(random.randint(1,30)); S=Fr(random.randint(1,30)); v=X[1]; N=(q,v,F(v)/q)
    img=a(S,u(z,N)); vz=tuple(tuple(v[k][i]-q*z[k][i] for i in range(8)) for k in range(2))
    if img!=(q/S,vz,(S/q)*F(vz)) or QQ(*N)!=0: bad+=1
    # ell(x)=u_{(0,-x)}e0=(1,(0,x),-Q(x)); difference has form -Q(x-y)
    x=rv(5); y=rv(5); zero=tuple(Fr(0) for _ in range(8)); e0=(Fr(1),(zero,zero),Fr(0))
    lx=u((zero,tuple(-t for t in x)),e0); ly=u((zero,tuple(-t for t in y)),e0)
    if lx!=(Fr(1),(zero,x),-Q(x)): bad+=1
    d=(lx[0]-ly[0],tuple(tuple(lx[1][k][i]-ly[1][k][i] for i in range(8)) for k in range(2)),lx[2]-ly[2])
    if QQ(*d)!=-Q(tuple(x[i]-y[i] for i in range(8))): bad+=1
    # last coordinate of u_{(0,x)}(q,(h,j),m) = m + x.j - q Q(x)
    if u((zero,x),X)[2]!=X[2]+dot(x,X[1][1])-X[0]*Q(x): bad+=1
print("(a) split form: %d random rational trials, 8 identities each, failures: %d"%(n,bad))
# lattice preservation: z in L+L -> integer image
ok=all(all(isinstance(t,int) or t.denominator==1 for t in [u((rv(1),rv(1)),(Fr(3),(rv(1),rv(1)),Fr(5)))[2]]) for _ in range(200))
print("    u_z with z in L+L keeps the last coordinate integral (200 trials):",ok)
print("(b) E8 Gauss sums |sum_{h mod q} e(aQ(h)/q)| / q^4:")
for q in range(2,7):
    cnt=[0]*q
    # incremental enumeration of Q mod q over (Z/q)^8
    for h in itertools.product(range(q),repeat=8):
        s=0
        for i in range(8):
            hi=h[i]
            if hi:
                s+=hi*hi
                if i<7 and i!=6:
                    pass
        # Q = sum h_i^2 - sum_{edges} h_i h_j
        s-=h[0]*h[1]+h[1]*h[2]+h[2]*h[3]+h[3]*h[4]+h[4]*h[5]+h[5]*h[6]+h[4]*h[7]
        cnt[s%q]+=1
    rat=[]
    for aa in range(1,q):
        if math.gcd(aa,q)!=1: continue
        S=sum(cnt[b]*cmath.exp(2j*math.pi*aa*b/q) for b in range(q)); rat.append(abs(S)/q**4)
    print("    q=%d: counts by residue %s ; ratios min %.12f max %.12f ; q^7 * [N_b/q^7] = %s"%(q,cnt,min(rat),max(rat),[round(c/q**7,4) for c in cnt]))
d=18; s=lambda k:k*(2*d+1-k)
print("(c) s(k-l)+s(k+l)-2s(k)+2l^2 == 0 for all 0<l<=k, k+l<=18:",all(s(k-l)+s(k+l)-2*s(k)+2*l*l==0 for k in range(1,19) for l in range(1,k+1) if k+l<=18),
      "; min_k s(k)-s(k-1) =",min(s(k)-s(k-1) for k in range(1,19)))
print("(d) exponent of J_X=A^(2-2/r) X^(4/r) at A=X^p, r->8: 7p/4+1/2 ; < 7/2 iff p<12/7:", Fr(7,4)*Fr(12,7)+Fr(1,2)==Fr(7,2))
for p,r,al,eta in [(1.70,7.9,0.499,0.001),(1.71,7.99,0.4995,0.0002),(1.714,7.999,0.4999,0.00005),(1.7143,7.9999,0.49999,0.000001)]:
    lhs=(2-2/r)*p+4/r; rhs=7*(al-eta); print("    p=%.4f r=%.4f alpha=%.5f eta=%g : (2-2/r)p+4/r=%.5f  7(alpha-eta)=%.5f  ok=%s"%(p,r,al,eta,lhs,rhs,lhs<rhs))
print("    old target for comparison: B^-6 with pointwise theta gave p<3/2; r=2 here (no moment) gives J=A X^2: A X^2 < B^7 -> p<3/2 again:",1.5+2==3.5)
