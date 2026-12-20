# Pandoro228: brute force of lean-163d3550749c, P=3,4 abstract ranges, wide h,m box.
from collections import defaultdict
vals=defaultdict(set); worst={}
for P in (3,4):
  for p in range(P+1):
    for q in range(P+1):
      if max(p,q)!=P: continue
      for d in range(p+1):
        N=3**d*(2**(p-d)-1)
        for h in range(0,40):
          a=h+2+d
          for m in range(0,80):
            D=3**a*2**q-2**(p+m)
            if D==0: continue
            for B in range(-2**d, N-2**p+1):
              E=-(2**p+B*2**q)
              if E%D==0:
                w=E//D; vals[P].add(w)
                if w not in worst: worst[(P,w)]=(p,q,d,h,m,B)
for P in (3,4): print(P, sorted(vals[P]), [worst[(P,w)] for w in (min(vals[P]),max(vals[P]))])
