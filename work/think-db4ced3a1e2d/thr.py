"""Test: gamma*(2^(h-k)-1) >= 2  ==> 4-phase gain 0 (and report violations)."""
from fractions import Fraction as F
import sys
sys.path.insert(0, ".")
from dp import run  # noqa: E402

R, K, H = map(int, sys.argv[1:4])
gs = [F(1, 200), F(1, 50), F(1, 20), F(1, 7), F(1, 4), F(2, 7), F(2, 5), F(1, 2), F(3, 5), F(13, 20), F(2, 3), F(7, 10), F(3, 4), F(8, 9), F(26, 27), F(80, 81), F(199, 200)]
for g in gs:
    res = run(g, R, K, H)
    viol = [(r, k, h, gain) for r, k, h, _, gain in res if gain > 0 and h >= k and g * (2 ** (h - k) - 1) >= 2]
    tight = [(r, k, h) for r, k, h, _, gain in res if gain > 0 and h >= k]
    mx = max((h - k for r, k, h in tight), default=None)
    gstar = next(G for G in range(0, 40) if g * (2 ** G - 1) >= 2)
    print(f"gamma={str(g):8s} g*={gstar:2d}  max(h-k) with gain>0: {mx}  violations: {len(viol)} {viol[:3]}")
