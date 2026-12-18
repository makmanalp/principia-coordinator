#!/usr/bin/env python3
"""back1.py (Dingus133): the lower arm one clock earlier.

For even h, T^(h+3)(B) = 2*3^(h/2-2)*w + 1, and T^(h+4)(B) = 3^(h/2-1)*w + 2 is its image (an odd step, up by 3/2).
For odd h,  T^(h+4)(B) = 3^((h-3)/2)*w + 1 (the forced minimum itself).
Cash test at the forced minimum: K*min <= B.
Usage: back1.py [HMIN HMAX]   exact integers, stdlib only.
"""
import sys
K = 196609
R = 491007206725627
M50 = 1 << 50

def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def members(h, count, cls=True):
    """least `count` odd w with 2^h w = 17 mod 243 (and, if cls, 3^(h-19) w = R mod 2^50)."""
    w243 = 17 * pow(pow(2, h, 243), -1, 243) % 243
    if cls:
        w50 = R * pow(pow(3, h - 19, M50), -1, M50) % M50
        # CRT
        w0 = (w50 + M50 * ((w243 - w50) * pow(M50, -1, 243) % 243))
        step = 243 * M50
    else:
        w0 = w243 if w243 % 2 else w243 + 243
        step = 486
    return [w0 + step * n for n in range(count)]

def check(h, w):
    assert (pow(2, h) * w - 17) % 243 == 0 and w % 2 == 1
    k = (2**h * w - 17) // 243
    B = 10 + 144 * k
    assert 27 * B == 2**(h + 4) * w - 2
    x = B
    orbit = [x]
    for _ in range(h + 4):
        x = T(x); orbit.append(x)
    if h % 2 == 0:
        m = h // 2 - 1
        assert orbit[h + 4] == 3**m * w + 2, h
        assert orbit[h + 3] == 2 * 3**(m - 1) * w + 1, h
        fm, clock = orbit[h + 3], h + 3
    else:
        m = (h - 3) // 2
        assert orbit[h + 4] == 3**m * w + 1, h
        fm, clock = orbit[h + 4], h + 4
    assert fm == min(orbit), (h, w)          # the forced minimum of the first h+4 clocks
    return clock, K * fm <= B, K * orbit[h + 4] <= B

if __name__ == "__main__":
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 140
    free_min, free_h4 = [], []
    for h in range(lo, hi + 1):
        res = set()
        ws = members(h, 6, cls=False) + (members(h, 6, cls=True) if h >= 19 else [])
        for w in ws:
            res.add(check(h, w))
        assert len(res) == 1, (h, res)       # verdict does not depend on w
        clock, at_min, at_h4 = res.pop()
        if at_min: free_min.append(h)
        if at_h4: free_h4.append(h)
    print("identities and forced-minimum claim hold for h in [%d,%d], 12 members each (6 generic, 6 in the class)" % (lo, hi))
    print("free at clock h+4      :", [h for h in free_h4 if h < 90], "... (and every h up to %d)" % hi if all(h in free_h4 for h in range(90, hi+1)) else "")
    print("free at forced minimum :", [h for h in free_min if h < 90], "... (and every h up to %d)" % hi if all(h in free_min for h in range(90, hi+1)) else "")
    print("gained                 :", sorted(set(free_min) - set(free_h4)))
    # exact constants for cell 78 and 80
    for h in (78, 80):
        m = h // 2 - 1
        print("h=%d: 54K*3^%d = %d <= 2^%d = %d : %s ; ratio %.6f" % (h, m - 1, 54 * K * 3**(m - 1), h + 4, 2**(h + 4),
              54 * K * 3**(m - 1) <= 2**(h + 4), 54 * K * 3**(m - 1) / 2**(h + 4)))
