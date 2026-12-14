# Basin densities (reciprocal weights on [Y,3Y)) per cycle, and predicted limit of S/H = -sum d_C (q_C/l_C - 1/2).
import sys
from fractions import Fraction
def mk(world):
    if world=='3x+1': return lambda v: v//2 if v%2==0 else (3*v+1)//2
    if world=='T5=7': return lambda v: v//2 if v%2==0 else (7 if v==5 else (3*v+1)//2)
    if world=='3x+5': return lambda v: v//2 if v%2==0 else (3*v+5)//2
    if world=='3x-1': return lambda v: v//2 if v%2==0 else (3*v-1)//2
    if world=='3x+7': return lambda v: v//2 if v%2==0 else (3*v+7)//2
world=sys.argv[1]; Y=int(sys.argv[2]); T=mk(world)
memo={}; cyc={}
def cycle_of(x):
    path=[]; seen={}
    v=x
    while v not in memo and v not in seen:
        seen[v]=len(path); path.append(v); v=T(v)
        if v>10**30: break
    if v in memo: c=memo[v]
    elif v in seen:
        loop=path[seen[v]:]; m=min(loop)
        q=sum(1 for u in loop if u%2); c=(m,len(loop),q); cyc[c]=1
        for u in loop: memo[u]=c
    else: c=('esc?',0,0)
    for u in path: memo[u]=c
    return c
mass={}; H=0.0
for x in range(Y,3*Y):
    c=cycle_of(x); w=1.0/x; H+=w; mass[c]=mass.get(c,0)+w
pred=0.0
for c,mm in sorted(mass.items(),key=lambda t:-t[1]):
    d=mm/H
    if c[1]: pred-=d*(c[2]/c[1]-0.5)
    print(f"  cycle min={c[0]} l={c[1]} q={c[2]} q/l={c[2]/c[1] if c[1] else 0:.4f} d={d:.5f}")
print(f"{world} Y={Y}: predicted lim S/H = {pred:+.5f}")
