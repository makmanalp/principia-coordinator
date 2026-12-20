from fractions import Fraction
worst=(0,None);cnt=0
for h in range(0,5):
 for d in range(0,6):
  a=h+2+d
  for p in range(d,11):
   for q in range(0,11):
    P=max(p,q)
    if P<5: continue
    for m in range(0,14):
     den=3**a*2**q-2**(p+m)
     if den==0: continue
     lo=-(2**d); hi=3**d*(2**(p-d)-1)-2**p
     # w*den = -(2^p + B 2^q)
     for B in range(lo,hi+1):
      num=-(2**p+B*2**q)
      if num%den: continue
      w=num//den; cnt+=1
      r=27*abs(w)/3**P
      if r>worst[0]: worst=(r,(h,m,d,p,q,B,w))
      if 27*abs(w)>3**P: print("CE",h,m,d,p,q,B,w)
print(cnt,worst)
