#!/usr/bin/env python3 -I
"""Exact-integer replay for the small-cofactor family inside S (ray 0) and the deep-cell one-arm form.
Stdlib only.  usage: replay.py [HMAX=60] [PER_CELL=400]
S (ray 0 of TriplingMersenneSupport.paperRequests = <615,576,154,144>): B = 154+144t is in S if the source
n = 4B-1 has no iterate x with 0 < x < n among T^0..T^L(n), L = bit length of n (TriplingOneFamilySparseRequests.drops)."""
import sys
from fractions import Fraction
K = 196609
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def in_S_ray0(B):
    if B % 144 != 10 or B < 154: return False
    n = 4 * B - 1; x = n
    for _ in range(n.bit_length() + 1):
        if 0 < x < n: return False
        x = T(x)
    return True
def cell(B):
    k = (B - 10) // 144; v = 243 * k + 17; h = (v & -v).bit_length() - 1
    return h, v >> h
HMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 60
PER = int(sys.argv[2]) if len(sys.argv) > 2 else 400
tot = fails = 0; sharp = {}
for h in range(1, HMAX + 1):
    # odd w with 2^h w = 17 mod 243
    w0 = (17 * pow(2, -h, 243)) % 243
    cap = Fraction(243 * 3**h, 8 * 2**h)          # 30.375 * 1.5^h
    w = w0 if w0 % 2 == 1 else w0 + 243
    cnt = 0; top = int(cap)
    # walk downward from the cap (the tight end) and upward from the bottom
    cand = []
    x = w
    while x <= top and len(cand) < PER: cand.append(x); x += 486
    y = top - ((top - w) % 486)
    c2 = []
    while y >= w and len(c2) < PER: c2.append(y); y -= 486
    for ww in sorted(set(cand + c2)):
        k, r = divmod(2**h * ww - 17, 243); assert r == 0
        B = 10 + 144 * k
        if B < 154: continue
        assert cell(B) == (h, ww)
        n = 4 * B - 1
        # identities
        z = n
        for _ in range(h + 6): z = T(z)
        assert z == 3**(h + 2) * ww - 1, (h, ww)
        z = T(T(n)); assert z == 9 * B - 1
        assert T(T(z)) == 2**(h + 2) * ww - 1
        tot += 1
        if not in_S_ray0(B): fails += 1; print("FAIL", h, ww)
    # sharpness: first non-member above the cap (scan a little)
    x = top - ((top - w) % 486) + 486; found = None
    for _ in range(4000):
        k, r = divmod(2**h * x - 17, 243); B = 10 + 144 * k
        if B >= 154 and not in_S_ray0(B): found = x; break
        x += 486
    sharp[h] = float(Fraction(found) / (Fraction(3, 2)**h)) if found else None
print("family members tested", tot, "not in S:", fails)
print("least non-member w / 1.5^h by h (first 4000 above cap):", {h: (round(v, 1) if v else None) for h, v in sharp.items() if h % 5 == 0 or h < 6})
# lower-arm threshold: K * X0 <= B for all odd w >= 1 ?
def lower_ok(h, w):
    k, r = divmod(2**h * w - 17, 243)
    if r: return None
    B = 10 + 144 * k; x = B
    for _ in range(h + 4): x = T(x)
    nn, e = divmod(h - 3, 2)
    assert x == 3**(nn + e) * w + 1 + e, (h, w, x)
    return K * x <= B
bad = []
for h in range(3, 400):
    res = []
    w0 = (17 * pow(2, -h, 243)) % 243
    w = w0 if w0 % 2 == 1 else w0 + 243
    for ww in (w, w + 486, w + 486 * 10**6 , w + 486 * 10**30):
        res.append(lower_ok(h, ww))
    if not all(res): bad.append(h)
print("cells h in 3..399 where K*X0 <= B fails for some tested w: max h =", max(bad), "count", len(bad))
