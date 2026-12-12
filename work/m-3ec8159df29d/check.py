#!/usr/bin/env python3 -I
"""Replay for m-3ec8159df29d (stdlib only, exact integers).
1. The section-5 Floor centre of n-1a5bf4e843 (b*=-206, C=2304, D=237094) lies in 370 mod 576,
   while Row314ResidualBuyerRank.live_facts gives Live b -> b % 576 = 82.
2. A positive caller in the first published ball / shell K=104 around the centre: residues, both arms reach 1.
3. Ray 40 (Row314Ray40ThreeGates.chain): residues of caller and helpers, and for t < T all eight arms reach 1,
   the three fixed-clock contacts replayed.
"""
import sys
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def it(x,n):
    for _ in range(n): x=T(x)
    return x
def reach1(x,cap=10**6):
    n=0
    while x!=1:
        x=T(x); n+=1
        if n>cap: return None
    return n
IC=2**4096*196609
# 1. centre
bs,C,D=-206,2304,237094
B3=bs+C*D
assert B3==546264370 and (D*pow(4,-1,3**13))%3**13==856435  # (B3+206)/9216 = 856435 mod 3^13, 3-adically
print("centre -206 mod 576 =",bs%576,"; Live class 82; v2(370-82) =",((370-82)&-(370-82)).bit_length()-1)
print("centre mod 64 =",bs%64,"; Live mod 64 =",82%64)
assert bs%576==370 and bs%64==50 and 82%64==18
assert (bs-82)//288==-1
# 2. a positive caller in the shell K=104 (H=96), 3-adically B3 mod 3^13
K=104
m2,m3=2**(K+1),3**13
r2=(bs+2**K)%m2          # exactly K binary digits agree with -206
b0=(r2+m2*(((B3-r2)*pow(m2,-1,m3))%m3))
assert b0%m2==r2 and b0%m3==B3%m3 and b0>0
print("shell caller b0 =",b0)
print("  b0 % 9 =",b0%9," b0 % 576 =",b0%576," bits =",b0.bit_length())
print("  steps to 1: lower arm",reach1(b0)," upper arm",reach1(9*b0-1))
assert b0%9==1 and b0%576==370 and reach1(b0) and reach1(9*b0-1)
# 3. ray 40
caller=(27023769890578,21134460321792)
hops=[((18448226911970002,14427791579676672),41,41),
      ((5597328698624379826,4377498837804122112),54,54),
      ((201503833150477668274,157589958160948396032),56,56)]
val=lambda f,t:f[0]+f[1]*t
print("caller mod 576: const",caller[0]%576,"slope",caller[1]%576,"; (const-82)/288 =",(caller[0]-82)//288,"slope/288 =",caller[1]//288)
for f,_,_ in hops: print("helper const mod 576 =",f[0]%576,"slope mod 576 =",f[1]%576,"const mod 9 =",f[0]%9)
Tn=int(sys.argv[1]) if len(sys.argv)>1 else 2000
mx=0
for t in range(Tn):
    b=val(caller,t)
    arms=[b,9*b-1]+[x for f,_,_ in hops for x in (val(f,t),9*val(f,t)-1)]
    for x in arms:
        n=reach1(x); assert n is not None; mx=max(mx,n)
    # fixed-clock path: lower(caller)^30 = entry(h1); exit(h_i)=entry(h_{i+1}); exit(h3)=upper(caller)^30
    cur=it(b,30)
    for f,i,o in hops:
        c=val(f,t); assert it(c,i)==cur,(t,f); cur=it(9*c-1,o)
    assert cur==it(9*b-1,30),t
    assert all(val(f,t)>b for f,_,_ in hops)
print("ray 40, t <",Tn,": chain contacts replay, all 8 arms reach 1 (max",mx,"steps); every helper is larger than the caller")
print("largest helper/caller ratio at t=0:",val(hops[2][0],0)/val(caller,0))
print("intervalCost bits:",IC.bit_length(),"; callers tested have at most",val(caller,Tn).bit_length(),"bits")
