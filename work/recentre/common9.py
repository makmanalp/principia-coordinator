"""Line-nine constants and helpers (stdlib, exact).  B = A9 + S9 m."""
from fractions import Fraction as Fr
A9, S9 = 83382330748690, 190210142896128
def T(a, s):
    """forced shortcut steps of the affine a + s m until the slope is a pure power of 3: returns (a', k)"""
    while s % 2 == 0:
        if a % 2: a, s = 3 * a + 1, 3 * s
        a //= 2; s //= 2
    k = 0
    while s % 3 == 0: s //= 3; k += 1
    assert s == 1
    return a, k
ARMS = [T(A9, S9), T(9 * A9 - 1, 9 * S9)]
DS = (0, 1, -1, -5, -17)
def delta(X, Y, h):
    a, k = ARMS[h]
    return a - Fr(X * 3**k, Y)
def centred(X, Y):
    """DoC's centring (EXACT.md): some h and d in DS with |delta_h - d| < 1. Returns list of (h,d)."""
    return [(h, d) for h in (0, 1) for d in DS if abs(delta(X, Y, h) - d) < 1]
