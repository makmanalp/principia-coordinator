"""Exact replay of the certificates used in HighFirstEvenSReturns.lean (stdlib only)."""
def U(D,a): return (3*a+D)//2 if a%2==1 else a//2
def W(D,t,a):
    c=0
    for _ in range(t):
        c+=a%2; a=U(D,a)
    return a,c
D=3**11
# family A/B
for n,A,a0 in [(16,16,5),(20,1,5),(24,4,7)]:
    assert W(11,n,-32)==(A,a0) and W(11,12,A)==(A,4)
for n7,B,b0,A,m,c,a0 in [(9,4,4,16,1,-4,5),(13,16,6,1,3,-1,5),(17,1,6,4,1,-1,7)]:
    assert W(11,n7,-5)==(B,b0) and B==11*c+3**m*A and b0+2==a0+m and W(11,12,B)==(B,4)
assert W(11,5,-5)==(1,2) and 1==11*(-13)+9*16 and 2+5==5+2
assert W(11,11,-266)==(-23,5) and W(11,4,-23)==(-23,3)
for r,m,c,d,E,k in [(51,1,-4,7,11,3),(118,3,-1,13,11,6),(354,3,-1,13,11,5),(3,1,-1,4,2,2),(101,2,-13,8,11,3)]:
    assert W(1,d,r)==(E,k) and W(1,d,3**m*r+c)==(E,k-m), (r,W(1,d,r),W(1,d,3**m*r+c))
# family C
assert W(D,30,-473632)==(D,11) and W(D,17,9*-473632+2*D)==(-D,9) and U(D,-D)==-D
for k,p,u,C,h,o in [(4,2,7,160,14,7),(5,0,5,32,18,10)]:
    num=3**p*473632+C*D; assert num%2**u==0; Y=num//2**u
    assert W(D,30-u,-Y)==(D,11-p), W(D,30-u,-Y)
    assert W(D,h,9*-Y+2*D)==(-D,o)
    assert W(1,14,3**k*2431-1)==(974,8-k) and W(1,14,2430)==(974,8)
    print(k,Y,9*Y-2*D)
# random brute check of family A row conclusions
import random
def T(z): return (3*z+1)//2 if z%2 else z//2
def it(z,t):
    o=0
    for _ in range(t): o+=z%2; z=T(z)
    return z,o
cnt=0
for N in [16,20,24,28,32,36]:
  for v in range(1,4000,2):
    if (2**N*v-32)%11: continue
    x=(2**N*v-32)//11; L=it(x,N)[0]
    for n,r,d in [(16,51,7),(20,118,13),(20,354,13),(24,3,4)]:
        if (N-n)%12==0 and N>=n and L%2**d==r:
            y=(9*x-32)//128; assert 128*y==9*x-32
            assert it(9*x+2,11)[0]==it(9*y+2,4)[0]
            sx=it(x,N+d); sy=it(y,N+d-7); assert sx[0]==sy[0]>2 and sx[1]==sy[1]+2; cnt+=1
    if N%12==4 and L%256==101:
        y=(243*x-224)//2048; assert 2048*y==243*x-224
        sx=it(x,N+8); sy=it(y,N-3); assert sx[0]==sy[0]>2 and sx[1]==sy[1]+5; cnt+=1
print('ok',cnt)
