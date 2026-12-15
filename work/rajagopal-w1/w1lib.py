"""Independent replay helpers for n-534c0a3749 (Dingus86). Stdlib, exact integers.

Written from the note's prose only; no code of the note's author was run.
T is the shortcut map; T_d the 3x+d world map (d=1 is Collatz).
"""

def T(x, d=1):
    return (3 * x + d) // 2 if x & 1 else x // 2


def tag_naive(z, h, d=1):
    """(T_d^h z, number of odd inputs). Works for any integer z (floor division)."""
    o = 0
    for _ in range(h):
        if z & 1:
            z = (3 * z + d) >> 1
            o += 1
        else:
            z >>= 1
    return z, o


_P3 = [3 ** i for i in range(129)]
BLK = 64
_MASK = (1 << BLK) - 1


def tag(z, h):
    """Same as tag_naive (d=1) but in blocks of 64 steps:
    z = low + 2^k*hi  =>  T^k z = T^k(low) + 3^(odds of low)*hi."""
    o = 0
    while h >= BLK:
        v = z & _MASK
        b = 0
        for _ in range(BLK):
            if v & 1:
                v = (3 * v + 1) >> 1
                b += 1
            else:
                v >>= 1
        z = v + _P3[b] * (z >> BLK)
        o += b
        h -= BLK
    if h:
        z, b = tag_naive(z, h)
        o += b
    return z, o


def hit(n, m, j, M, h, tagf=tag):
    """The note's test, re-implemented: compares 3^n - m with 3^(n-j) - M after h steps,
    on the residue z = 3^(n-max(0,j)) mod 2^h.  n may be any integer >= max(0,j)."""
    mod = 1 << h
    e = n - max(0, j)
    assert e >= 0
    z = pow(3, e, mod)
    x, p = tagf(3 ** max(j, 0) * z - m, h)
    y, q = tagf(3 ** max(-j, 0) * z - M, h)
    return x == y and q == p + j


def v2(x):
    assert x != 0
    return (x & -x).bit_length() - 1


def W1_row224(y):
    """ThreeLow224RankWindow.W 1 at a row-224 caller, from the landed statements
    (scaled224, ThreeExtendedSkipRank.low224, residueRank_224).  Returns None when
    y is not in the range where those statements give a closed value."""
    if y % 288 != 244:
        return None
    k = y // 288
    if v2(56 + 72 * k) >= 19:
        return None
    return 1000 * (128 if k % 12 == 9 else 81) * y
