import sys, time
from math import log, log10
from fractions import Fraction
sys.set_int_max_str_digits(0)
a=list(map(int,open('cf.txt').read().split()))
d=151111
print("d*ln2 = %.2f >= 104735:"%(d*log(2)), d*log(2)>=104735, "  151085*ln2 = %.2f"%(151085*log(2)))
print("d^11 < 10^57:", d**11 < 10**57)
p=[a[0],a[0]*a[1]+1]; q=[1,a[1]]
for n in range(2,40): p.append(a[n]*p[-1]+p[-2]); q.append(a[n]*q[-1]+q[-2])
print("q13,q14:",q[13],q[14]," 1/(q13+q14) = 1/%d"%(q[13]+q[14]))
# beta enclosure from convergents 38,39
lo,hi=sorted([Fraction(p[38],q[38]),Fraction(p[39],q[39])])
dist=lambda l: min(min(abs(l*lo-m),abs(l*hi-m)) for m in (int(l*lo),int(l*lo)+1))
print("||q13 beta|| = %.6e  > 1/(q13+q14) = %.6e :"%(float(dist(q[13])),1/(q[13]+q[14])), dist(q[13])>Fraction(1,q[13]+q[14]))
def Lleast(K):
    t=8*(2*d*K*K+3); L=int(log10(t)/log10(3)); 
    while 3**L<=t: L+=1
    while 3**(L-1)>t: L-=1
    return L
def hnum(K):
    n=0; x=1
    while x*3<=K: x*=3; n+=1          # n = floor(log3 K)
    k=(415037*(n-1))//10**6
    T=(46211*d*K)//10**5+1; N=7**k*3**(n-2*k); L=Lleast(K)
    lhs=T*N+3**n*(N*(n+1)+2*L+n); rhs=3**n*K
    return n,k,L,lhs<rhs, float(Fraction(lhs,rhs)) if lhs.bit_length()-rhs.bit_length()>-1000 else 0.0
for e in (2000,10499,100000):
    K=10**e; t=time.time(); n,k,L,ok,ratio=hnum(K)
    sp = 2*log(2)+L*(2+e*log(10))/3 < 10**min(e,300)*log(2)/(q[13]+q[14])
    print("K=10^%d: n=%d k=%d L=%d (<q14: %s) hnum %s ratio %.3g; spacing numeric ok %s [%.0fs]"%(e,n,k,L,L<q[14],ok,ratio,sp,time.time()-t))
