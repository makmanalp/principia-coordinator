import sys
K=196609
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
# 1. fixed-point identity: periodic word w (parities), c_w, d=3^q-2^j ; n=c(2^J-1)/d -> c(3^Q-1)/d
import itertools
def aff(w):
    # T_w(z)=(3^q z + c)/2^j
    q=0;c=0;j=0
    for b in w:
        if b: c=3*c+2**j; q+=1
        j+=1
    return q,c,j
bad=0;tot=0
for L in range(1,9):
    for w in itertools.product((0,1),repeat=L):
        q,c,j=aff(w); d=3**q-2**j
        if d<=0: continue
        for k in range(1,7):
            J=k*j
            if (c*(2**J-1))%d: continue
            n=c*(2**J-1)//d; x=n; ok=True
            for i in range(J):
                if (x&1)!=w[i%L]: ok=False;break
                x=T(x)
            tot+=1
            if not(ok and x*d==c*(3**(k*q)-1)): bad+=1
print('fixed-point identity cases',tot,'bad',bad)
# 2. row identities
for k in range(1,2000):
    B=10+144*k
    assert T(T(4*B-1))==9*B-1
    s=(B-2)//8; assert T(s)==T(T(T(T(B))))
print('row identities ok')
# 3. witness
B=2**85*395-6; s=(B-2)//8; assert s==2**82*395-1
x=s; live=all(True for _ in [0])
mn=None; x=s
for i in range(s.bit_length()+2):
    if x<s: print('source drops at',i);break
    x=T(x)
else: print('witness source live through size+1')
def pay(B,x,cap):
    mx=x
    for i in range(10**6):
        if x>cap: return ('cap',i)
        if 0<x and K*x<=B: return ('paid',i,mx.bit_length())
        x=T(x); mx=max(mx,x)
print('lower',pay(B,B,B*B),'upper',pay(B,9*B-1,B*B),'log2B+1',B.bit_length())
# 4. deficit: m0(a,i)=3^-a mod 2^i ; pure-even fall for n=2^a m-1 needs m=m0(i0)<2^(0.585a-2)
import math
hits=[]
for a in range(12,4000):
    i0=math.ceil(a*math.log2(1.5)+math.log2(K/8))
    m0=pow(3,-a,2**i0)
    if m0.bit_length()<=i0-17: hits.append((a,i0,m0.bit_length()))
print('a<4000 with 3^-a mod 2^i0 at least 17 bits short:',hits)
