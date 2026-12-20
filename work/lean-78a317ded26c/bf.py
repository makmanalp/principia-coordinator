# Pandoro234: brute force lean-78a317ded26c, P=6..9, w-enumeration (B determined by w).
import sys
for P in range(6,10):
  wmax=-10**9; wmin=10**9
  for p in range(P+1):
    for q in range(P+1):
      if max(p,q)!=P: continue
      for d in range(p+1):
        N=3**d*(2**(p-d)-1); lo=-2**d; hi=N-2**p
        if hi<lo: continue
        for h in range(40):
          a=h+2+d
          for m in range(80):
            D=3**a*2**q-2**(p+m)
            if D==0: continue
            # wD in [L,U]
            L=-2**p-hi*2**q; U=-2**p-lo*2**q
            if D>0: w0=-((-L)//D); w1=U//D
            else: w0=-((-U)//(-D)) if False else -((U)//(-D)); w1=(-L)//(-D)
            for w in range(min(w0,w1)-1,max(w0,w1)+2):
              E=-(2**p)-w*D
              if E%(2**q)==0 and lo<=E//2**q<=hi and w!=0:
                wmax=max(wmax,w); wmin=min(wmin,w)
  M=3**(P-1)
  print(P,wmin,wmax,13*wmax<=M,11*(-wmin)<=M)
for n in range(5,40):
  assert 13*2**(n+1)<=5*3**n and 39*2**n<=5*3**n+39
print("ineq ok")
