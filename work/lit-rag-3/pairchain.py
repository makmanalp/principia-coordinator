# Balanced coalescence of an affine pair (x, 9x+c): fraction of residues x mod 2^k (x in [2^k, 2^(k+1)) as
# representatives would bias; we use the exact residue-class rule) not absorbed within k shortcut steps.
# Pair state after n steps: y_n = 3^kn * x_n + B_n (Petojevic-Tamura Lemma 11.1 / Said Duran's chain),
# started at (k,B)=(2,c). Absorbed = state (0,0).  c=2: crest link y ~ 9y+2.  c=-1: B ~ 9B-1.  shift: (0,1).
from fractions import Fraction as F
import sys
def step(k,B,eps):
    A = F(3)**k
    b = B / (F(3)**min(k,0))          # integer
    assert b.denominator == 1
    if b.numerator % 2 == 0:
        return (k, B/2) if eps == 0 else (k, (3*B+1-A)/2)
    else:
        return (k+1, (3*B+1)/2) if eps == 0 else (k-1, (3*B-A)/6)
def surv(k0,B0,K):
    dist = {(k0,F(B0)):1}; out=[]
    for n in range(1,K+1):
        new = {}
        for (k,B),w in dist.items():
            if (k,B)==(0,0): new[(0,F(0))] = new.get((0,F(0)),0)+2*w; continue
            for eps in (0,1):
                s = step(k,B,eps); new[s] = new.get(s,0)+w
        dist = new
        out.append(1 - F(dist.get((0,F(0)),0), 2**n))
    return out
K = int(sys.argv[1])
for name,(k0,B0) in {'shift n,n+1':(0,1),'crest y,9y+2':(2,2),'arms B,9B-1':(2,-1),'tower n,3n+2':(1,2)}.items():
    s = surv(k0,B0,K)
    print(name, ' '.join(f"{n}:{float(s[n-1]):.4f}" for n in (4,8,12,16,K)), ' sqrt(n)*f at K: %.3f' % (float(s[-1])*K**0.5))
