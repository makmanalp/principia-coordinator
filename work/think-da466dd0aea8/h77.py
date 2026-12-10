#!/usr/bin/env python3
# Exact-integer checks at the height-77 clock-two parent (SynchronizedCollateral.Height77).
import sys, re
K=196609; L=77
src=open(sys.argv[1]).read()
parameter=int(re.search(r'def parameter : ℕ := (\d+)',src).group(1))
towerResidue=int(re.search(r'def towerResidue : ℕ := (\d+)',src).group(1))
shift=int(re.search(r'def shift : ℕ := (\d+)',src).group(1))
E=2*3**78*parameter
M=760
t=pow(2,E,3**M)
assert t%3**602==towerResidue
assert (t-1)%3**79==0
w=(t-1)//3**79            # w mod 3^(M-79)
Mw=M-79
assert w%3!=0
x=(pow(2,81)*w-2)
assert x%27==0
B=(x//27)%3**(Mw-3); MB=Mw-3     # B mod 3^MB
assert B%9==1                     # B = 10 mod 9 ; mod 16 it is -2/27 = 10
assert (-2*pow(27,-1,16))%16==10
U=(9*B-1)%3**MB; Z=(6*B-1)%3**MB
# size: B = (2^81 (2^E-1)/3^79 - 2)/27 ; log2 B = E + 81 - 82 log2 3 = E - 48.967..
# exact: 2^(E-49) <= B < 2^(E-48)  <=>  3^82 * 2^(E-49) <= 2^81(2^E-1) - 2*3^79 (approx) ; check leading constants
assert 3**82 < 2**130 and 2**129 < 3**82     # so 2^(E+81)/3^82 in (2^(E-49), 2^(E-48))
n=E-49
print('E bits',E.bit_length(),'n=E-49; n < 3^520:',n<3**520, ' n/3^520=%.4f'%(n/3**520))
# ---- ter/gain of the landed certificate
a,H=145,428
z=(2**(L+10)*2**L*w+21)
assert (2**a*z+1)%3**H==0 and 27*K*2**(H+L+6+a)<=3**H
print('certificate a=145,H=428 reproduced; v3(2^a z+1) >=',H)
# ---- discrete log of Z base 2 mod 3^m
def dlog(Zr,m):
    s=None
    for c in range(2):
        if pow(2,c,3)==Zr%3: s=c
    mod=2
    for i in range(2,m+1):
        P=3**i
        for c in range(3):
            if pow(2,s+c*mod,P)==Zr%P: s=s+c*mod; break
        else: raise Exception('dlog')
        mod*=3
    return s   # mod 2*3^(m-1)
M1=MB
s=dlog(Z,M1)
assert pow(2,s,3**M1)==Z%3**M1
print('arm = 2^shift mod 3^521 (landed shift):',pow(2,shift,3**521)==Z%3**521)
# bank(B,Z): exists d<h with 3^h | 2^d Z+1 (price forces d<h, lemma `bounds`).  3^h | 2^(d+s)+1 <=> d+s = 3^(h-1) mod 2*3^(h-1)
hits=[]
for h in range(1,M1+1):
    md=2*3**(h-1)
    d=(3**(h-1)-s)%md
    if d<h: hits.append((h,d))
print('pairs (h,d) with d<h, 3^h | 2^d Z+1, h<=%d:'%M1,hits)
dM=(3**(M1-1)-s)%(2*3**(M1-1))
print('least d with 3^%d | 2^d Z+1 exceeds n+2:'%M1, dM>n+2)
# price check for small hits
for h,d in hits:
    # y = 2^h u - 1, u=(2^d Z+1)/3^h ~ 2^d*6B/3^h ; K y <= B  needs 6K 2^(h+d) < 3^h (up to negligible)
    print('  h,d',h,d,'price possible:',6*K*2**(h+d)<3**h)
# ---- short ancestors of U to depth J
J=int(sys.argv[2]) if len(sys.argv)>2 else 100
D=max(e for e in range(J) if 9*K*2**J<3**(J-e))
print('J',J,'max doublings',D)
MU=J+2
P3=[3**i for i in range(MU+2)]
stack=[(U%P3[MU],MU,0,0)]
nodes=0; found=[]
while stack:
    x,m,e,o=stack.pop(); nodes+=1
    if 9*K*2**(e+o)<P3[o]: found.append((e,o)); continue
    if e+o>=J: continue
    r=x%3
    if r==0: continue
    if e<D: stack.append(((2*x)%P3[m],m,e+1,o))
    if r==2: stack.append((((2*x-1)//3)%P3[m-1],m-1,e,o+1))
print('nodes',nodes,'affordable ancestors of U with depth <=',J,':',found)
