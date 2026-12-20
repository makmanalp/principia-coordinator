# Pandoro232: brute force of lean-68d58963d53a, P=6 abstract range, wide h,m box (congruence in B).
from math import gcd
P=6; vals={}
for p in range(P+1):
  for q in range(P+1):
    if max(p,q)!=P: continue
    for d in range(p+1):
      N=3**d*(2**(p-d)-1); lo=-2**d; hi=N-2**p
      for h in range(0,60):
        a=h+2+d
        for m in range(0,120):
          D=3**a*2**q-2**(p+m)
          if D==0: continue
          # w*D = -(2^p + B*2^q)
          for B in range(lo,hi+1):
            E=-(2**p+B*2**q)
            if E%D==0:
              w=E//D
              vals.setdefault(w,(p,q,d,h,m,B))
          if abs(D) > 2**q*300: pass
print(sorted(vals)); print(min(vals),vals[min(vals)],max(vals),vals[max(vals)])
