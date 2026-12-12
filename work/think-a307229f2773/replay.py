#!/usr/bin/env python3 -I
"""think-a307229f2773 replay (stdlib, exact integers). Ray 40 of Row314Ray40ThreeGates.chain.
For t < T: all 8 arms reach 1 (shortcut map); Meets / equal-clock Merged (parity) for caller and helpers;
residue facts used by the paper proofs; Live314 (Guard) existential clause for caller and helper 1."""
import sys
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def steps(x,cap=10**6):
    n=0
    while x!=1:
        x=T(x); n+=1
        assert n<cap
    return n
caller=(27023769890578,21134460321792)
hops=[(18448226911970002,14427791579676672),(5597328698624379826,4377498837804122112),
      (201503833150477668274,157589958160948396032)]
val=lambda f,t:f[0]+f[1]*t
# residues valid for all t
assert caller[0]%576==82 and caller[1]%576==0
assert hops[0][0]%576==82 and hops[0][1]%576==0
assert all(h[0]%576==370 and h[1]%576==0 for h in hops[1:])      # helpers 2,3 never 82 mod 576 -> never Live
assert all(h[0]>caller[0] and h[1]>caller[1] for h in hops)      # every helper > caller for all t
assert all(h[0]%9==1 and h[1]%9==0 for h in hops)
print("helper1/caller ratio const, slope:",hops[0][0]/caller[0],hops[0][1]/caller[1])
def guard_clause(b):
    """exists g w: 3b = 278 + 4^(g+11) w and 3^(g+8) w % 32 == 19  (third disjunct of Live314/Open)"""
    g=0
    while 4**(g+11)<=3*b-278:
        q,r=divmod(3*b-278,4**(g+11))
        if r==0 and (3**(g+8)*q)%32==19: return True
        g+=1
    return False
N=int(sys.argv[1]) if len(sys.argv)>1 else 2000
merged_caller=[];cnt={}
gc=gh=0
for t in range(N):
    B=val(caller,t); a,a2=steps(B),steps(9*B-1)
    mB=(a-a2)%2==0                      # equal-clock merger <=> same parity (both arms reach 1)
    hs=[]
    for h in hops:
        c=val(h,t); hs.append((steps(c)-steps(9*c-1))%2==0)
    assert steps(val(hops[0],t))==a+11   # contact clocks 30/41
    key=(mB,hs[0]); cnt[key]=cnt.get(key,0)+1
    if mB: merged_caller.append(t)
    gc+=guard_clause(B); gh+=guard_clause(val(hops[0],t))
print("t <",N,": all 8 arms reach 1 for every t (so Meets x (9x-1) for caller and all helpers)")
print("(Merged caller, Merged helper1) counts:",cnt)
print("Merged(caller t) [=> not Live] for",len(merged_caller),"of",N,"; first not-Merged t:",[t for t in range(N) if t not in set(merged_caller)][:20])
for m in (2,4,8,16,32,64):
    s=set(merged_caller); cls=[r for r in range(m) if all((t in s) for t in range(r,N,m))]
    cls2=[r for r in range(m) if all((t not in s) for t in range(r,N,m))]
    print(" mod",m,": classes all Merged:",cls,"; classes none Merged:",cls2)
print("Live314 existential clause true: caller",gc,"helper1",gh)
