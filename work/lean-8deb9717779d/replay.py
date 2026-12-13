import random
def U(D,a): return (3*a+D)//2 if a%2 else a//2
def W(D,t,a):
    c=0
    for _ in range(t):
        c+=a%2; a=U(D,a)
    return a,c
def T(z): return (3*z+1)//2 if z%2 else z//2
def it(t,z):
    c=0
    for _ in range(t): c+=z%2; z=T(z)
    return z,c
print(W(11,16,-32),W(11,8,-96),W(11,16,-266),W(11,4,-29),W(11,8,-842),W(243,8,-638))
rows=[(13,6,3,15,7395,-38,-23),(14,7,2,5,27,-19,-29),(15,8,2,6,61,-23,-38),(16,8,3,8,167,-29,-19)]
print(W(11,8,-32),W(11,4,-24))
for n,b,d,k,s,A,C in rows:
    r=n-13
    print(n,W(11,n,-266),W(11,9+r,-194),W(11,4,A),W(11,4,C),W(11,k,A+3**d*s),W(11,k,C+s))
# random actual tests guard1
cnt=0
for j in range(0,4):
  N=16+4*j;b=11+3*j
  for v in range(1,1<<12,2):
    if (3**b*v)%256!=29: continue
    if (2**N*v-32)%11: continue
    x=(2**N*v-32)//11; y=(9*x-2208)//256; assert 256*y+2208==9*x
    a,c=it(16,x);a2,c2=it(8,y); assert a==a2 and c==5 and c2==3 and a>2
    a,c=it(N+8,9*x+2);a2,c2=it(N,9*y+2); assert a==a2 and c==9+3*j and c2==7+3*j and a>2,(j,v)
    cnt+=1
print('g1',cnt)
cnt=0
for n,b,d,k,s,A,C in rows:
  for j in range(0,4):
    N=n+4*j
    for v in range(1,1<<16,2):
      if (3**(b+3*j)*v)%2**k!=s: continue
      if (2**N*v-32)%11: continue
      x=(2**N*v-32)//11; assert (x-32)%16==0; y=(x-32)//16
      a,c=it(8,x);a2,c2=it(4,y); assert a==a2 and c==c2==1 and a>2
      a,c=it(N+k,9*x+2);a2,c2=it(N+k-4,9*y+2); assert a==a2 and c==c2 and a>2,(n,j,v)
      cnt+=1
print('g2',cnt)
