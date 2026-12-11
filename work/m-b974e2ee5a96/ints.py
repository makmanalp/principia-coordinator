# integer replay: for u <= N classify the arms x = 9u-1 (= T^2(4u-1)), y = 729u-1 (= T^6(64u-1)).
import sys
from chain import step
N = int(sys.argv[1])
def T(x): return (3*x+1)//2 if x & 1 else x//2
def tau(n):
    t = 0
    while n != 1: n = T(n); t += 1
    return t
cls = pt = opp = 0; firstE = []; bybits = {}
for u in range(1, N + 1):
    x, y = 9*u - 1, 729*u - 1; k, m = 4, 80; merged = False; t = 0
    while not (x <= 2 and y <= 2):
        k, m = step(k, m, x & 1); x, y = T(x), T(y); t += 1
        j = max(-k, 0); assert y * 3**j == 3**(k + j) * x + m
        if (k, m) == (0, 0): merged = True; break
    par = (tau(64*u - 1) - tau(4*u - 1)) % 2
    b = u.bit_length(); bb = bybits.setdefault(b, [0, 0, 0])
    if merged: cls += 1; bb[0] += 1; assert par == 0
    elif x == y: pt += 1; bb[1] += 1; assert par == 0
    else:
        opp += 1; bb[2] += 1; assert par == 1
        if u % 3 and len(firstE) < 25: firstE.append(u)
print("u<=%d: class-merged %d, pointwise-only meeting %d, never meet at offset 4 (odd tau difference) %d" % (N, cls, pt, opp))
print("first u in E (3 not dividing u):", firstE)
for b in sorted(bybits):
    c = bybits[b]; s = sum(c); print("  bits %2d: class %.3f pointwise %.3f never %.3f" % (b, c[0]/s, c[1]/s, c[2]/s))
