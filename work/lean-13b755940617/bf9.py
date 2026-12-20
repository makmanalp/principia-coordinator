# Pandoro240 (adapted from Pandoro238 bf8.py): lean-13b755940617, P=9 exact range with exotic exclusion; h<120, m<260.
P=9; wmax=-10**9; wmin=10**9; arg={}
for p in range(P+1):
  for q in range(P+1):
    if max(p,q)!=P: continue
    for d in range(p+1):
      N=3**d*(2**(p-d)-1); lo=-2**d; hi=N-2**p
      if hi<lo: continue
      for h in range(120):
        a=h+2+d
        for m in range(260):
          D=3**a*2**q-2**(p+m)
          if D==0: continue
          L=-2**p-hi*2**q; U=-2**p-lo*2**q   # w*D in [L,U]
          if D>0: w0=-((-L)//D); w1=U//D
          else: w0=-(U//(-D)); w1=(-L)//(-D)
          for w in range(min(w0,w1)-1,max(w0,w1)+2):
            E=-(2**p)-w*D
            if E%(2**q)==0 and lo<=E//2**q<=hi:
              t=p+m-q
              ex1 = w>0 and q<=p+m and 2**t-3**a in (5,7,13,23,29,31,37,47,53,55) and a>=8
              ex2 = w<0 and q<=p+m and 3**a-2**t in (11,17,19,25,35,59,65,67,73,83,89,91,97,107,113,115,121,131,137,139,145,155) and a>=8
              if ex1 or ex2: print("exotic",p,q,d,h,m,w); continue
              if w>wmax: wmax=w; arg['max']=(p,q,d,h,m,E//2**q,w)
              if w<wmin: wmin=w; arg['min']=(p,q,d,h,m,E//2**q,w)
print(wmin,wmax,arg)
