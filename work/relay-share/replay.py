#!/usr/bin/env python3
"""Exact-integer replay of the certified families (class a=881 mod 2187).
For each example prefix r mod 2^ell (from arms.c) and random large lifts: n = r mod 2^ell, a = 881 mod 2187,
B=(n+1)/4, s=(B-126874)/314928, c=118810+294912 s.  Checks: T^12(4c-1)=6B-1, c<B, c=10 mod 144,
T^tB(B) <= B/K, T^tc(c) <= B/K (K=196609).  Also Theorem 1: random word with reserve R -> all class lifts in band are live."""
import sys, random
K=196609
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
def it(x,k):
    for _ in range(k): x=T(x)
    return x
def crt(r1,m1,r2,m2):
    return (r1 + m1*(((r2-r1)*pow(m1,-1,m2))%m2))
rng=random.Random(7); bad=0; tests=0
for line in open(sys.argv[1]):
    f=dict(kv.split("=") for kv in line.split()[1:]); r=int(f["r"]); ell=int(f["ell"]); tB=int(f["tB"]); tc=int(f["tc"])
    n0=crt(r,2**ell,(39+576*881)%(9*2187),9*2187); M=2**ell*9*2187
    for _ in range(5):
        n=n0+M*rng.randrange(1,2**rng.choice([8,40,200,900])); tests+=1
        B=(n+1)//4; assert 4*B-1==n and B%144==10 and ((B-10)//144)%2187==881
        s,rem=divmod(B-126874,314928); c=118810+294912*s
        ok = rem==0 and it(4*c-1,12)==6*B-1 and c<B and c%144==10 and K*it(B,tB)<=B and K*it(c,tc)<=B
        bad+= not ok
print("arm replays",tests,"failures",bad)
# Theorem 1 replay
def live(n):
    x=n
    for _ in range(n.bit_length()):
        x=T(x)
        if x<n: return False
    return True
def lift(w):
    n=0;x=0;p=1;pw=1
    for b in w:
        if (x&1)!=b: n+=pw;x+=p
        if b: x=(3*x+1)>>1;p*=3
        else: x>>=1
        pw<<=1
    return n
bad=0;tests=0;lifts=0
for trial in range(300):
    R=rng.choice([16,17,20]); m=rng.randrange(60,200)
    # random ballot word with greedy reserve: draw letters, force 1 when needed, then pad ones to reach reserve
    w=[1,1,1,0,1,1]; o=5
    while len(w)<m:
        j=len(w)+1; b=rng.randrange(2)
        if 3**(o+b)<2**j: b=1
        w.append(b); o+=b
    while 3**o<2**(len(w)+R):
        w.append(1); o+=1
    m=len(w); tests+=1; nr=lift(w); Lam=m+R
    cls=(39+576*881)%(9*2187)
    n=crt(nr,2**m,cls,9*2187); P=2**m*9*2187
    while n<2**(Lam-1): n+=P
    cnt=0
    while n<2**Lam:
        cnt+=1; lifts+=1
        if not live(n) or n%576!=39: bad+=1
        n+=P
    if cnt<2**(R-1)//19683: bad+=1
print("Theorem 1 replays: words",tests,"class lifts",lifts,"failures",bad)
