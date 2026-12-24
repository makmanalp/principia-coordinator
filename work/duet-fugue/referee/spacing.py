from fractions import Fraction
import sys
sys.set_int_max_str_digits(0)
a=list(map(int,open('cf74000.txt').read().split()))[:60]
# beta interval from the convergents of index 58,59 (certified prefix)
p=[a[0],a[0]*a[1]+1]; q=[1,a[1]]
for n in range(2,len(a)): p.append(a[n]*p[-1]+p[-2]); q.append(a[n]*q[-1]+q[-2])
lo,hi=sorted([Fraction(p[58],q[58]),Fraction(p[59],q[59])])
print("q11,q12,q13:",q[11],q[12],q[13], " p12/q12<beta<p13/q13:", Fraction(p[12],q[12])<lo and hi<Fraction(p[13],q[13]))
best=(10.0,None)
for l in range(1,44031):
    # ||l beta|| lower bound using interval
    x_lo, x_hi = l*lo, l*hi
    m=round(float(l*lo))
    d=min(abs(x_lo-m),abs(x_hi-m))
    # also neighbours
    for mm in (m-1,m+1):
        d=min(d,abs(x_lo-mm),abs(x_hi-mm))
    if d<best[0]: best=(d,l)
print("min ||l beta|| over 1<=l<=44030: %.6e at l=%d"%(float(best[0]),best[1]))
