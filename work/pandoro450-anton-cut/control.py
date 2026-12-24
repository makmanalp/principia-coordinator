"""Control for anton's cut identity (msg 78d59b3c): exact p=1 identity on the 3x+1 tree of 1.

Members: all n <= N (verified to reach 1). Clocks (a,b) = (shortcut steps to 1, odd steps).
ell(n) = 2^a 3^-b (L0 = 1, root 1).  Cycle 1->2->1 is cut at the root, so the identity
  F_{B+1} = 2^-s F_{B+1} + (3/2)^s G_B           (escaping component, anton)
acquires boundary terms: + ell(1)^-s (root has no successor in tree) and
  - (3/2)^s ell(2)^-s [the odd predecessor of 2 is the root, not a new member].
Truncation: sums over ell <= X, with 3X/2 <= N so every needed y is computed.
"""
import math
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
s = 1.5
a = [0] * (N + 1)
b = [0] * (N + 1)
for n in range(2, N + 1):
    x, h, o, path = n, 0, 0, []
    while x >= n:  # walk until below n (known)
        path.append(x)
        if x % 2:
            x = (3 * x + 1) // 2
            o += 1
        else:
            x //= 2
        h += 1
    a[n] = h + a[x]
    b[n] = o + b[x]
# note: n=2 -> 1 handled: x=1<2, h=1,o=0
X = 2 * N / 3
ell = [0.0] + [2.0 ** a[n] / 3.0 ** b[n] for n in range(1, N + 1)]
assert all(ell[n] >= n * (1 - 1e-12) for n in range(1, N + 1))
Bmax = 40


def F(B: int, cap: float, res: int | None = None) -> float:
    return sum(
        ell[n] ** -s
        for n in range(1, N + 1)
        if b[n] <= B and ell[n] <= cap and (res is None or n % 3 == res)
    )


c = (2**s - 1) / 3**s
print(f"c(3/2) = {c:.6f}; s* maximizing c = {math.log2(math.log(3)/math.log(1.5)):.4f}, c max = {(2/3)**1.438-(1/3)**1.438:.4f}")
worst = 0.0
for B in range(0, Bmax, 4):
    lhs = F(B + 1, X)
    rhs = 2**-s * F(B + 1, X / 2) + 1.5**s * (F(B, 1.5 * X, 2) - (2.0**-s if b[2] <= B else 0)) + 1.0
    worst = max(worst, abs(lhs - rhs))
    G = F(B, X, 2); D = F(B, X)
    Gx = sum(n ** -s for n in range(1, int(X) + 1) if b[n] <= B and n % 3 == 2)
    Dx = sum(n ** -s for n in range(1, int(X) + 1) if b[n] <= B)
    print(f"B={B:3d} identity resid={lhs-rhs:+.2e}  ell-share E/D={G/D:.4f}  x-share={Gx/Dx:.4f}  E_B-cD_(B+1)={G-c*lhs:+.4f}")
print("max identity residual", worst)
