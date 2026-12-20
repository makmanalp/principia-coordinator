c=109401406963712; P=3**42; R=68+243*59803331251148087
T=lambda x: x//2 if x%2==0 else (3*x+1)//2
print("c<P",c<P, "R<P",R<P, "2^46 R == c mod P", (2**46*R-c)%P)
# r0 from divisibility: 3^42 (a+1) + c ≡ 0 mod 2^46
M=2**46
u=pow(P,-1,M)
r0=(-c*u-1)%M
print("r0",r0, (P*(r0+1)+c)%M)
x=r0; s=1; word=""
for i in range(46):
    if x%2: s*=3; word+="O"
    else: word+="E"
    x=T(x)
print("T46 r0",x,"slope==3^42",s==P,word)
Y=(P*(r0+1)+c)//M
print("Y-1",Y-1)
print("u",u,"s",(u*P-1)//M)
# test on actual instance
for h in range(81,90):
  for w in range(1,2000,2):
    X=2**h*w
    if (X-17)%243==0 and (4*X-R)%P==0:
      k=(X-17)//243;B=10+144*k;a=(2**(h+48)*w-c)//P-1
      assert (2**(h+48)*w-c)%P==0
      y=a
      for i in range(46): y=T(y)
      z=9*B-1
      for i in range(2): z=T(z)
      print(h,w,y==4*X-1==z, 196609*a<=B, a>0); break
for h in [81,82,100]:
  w0=R*pow(2,-(h+2),P)%P
  for w in [w0, w0+P]:
    if w%2==0: continue
    X=2**h*w
    k=(X-17)//243;B=10+144*k;a=(2**(h+48)*w-c)//P-1
    assert (X-17)%243==0 and (2**(h+48)*w-c)%P==0
    y=a
    for i in range(46): y=T(y)
    z=9*B-1
    for i in range(2): z=T(z)
    print(h,w%2,y==4*X-1==z, 196609*a<=B, a>0, a%M==r0)
