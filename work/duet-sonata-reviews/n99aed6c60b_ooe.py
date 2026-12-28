# Own test (Sonata) of the family in part IV of Anton's volume A (note n-99aed6c60b): odd m, divisible by 5 and by 3^D, whose first N
# shortcut decisions follow OOE repeated (equivalently m = -5 mod 2^N). For each m the FIRST MEETING DATE
#     j*(m) = least j >= 0 such that T^l y = T^j m for some 0 < y < m and some l >= 0       (all depths l allowed)
# is computed exactly by following every y < m forward: the first point of the orbit of y that lies on the orbit of m. Since each
# y > 1 eventually drops below itself, first[y] = (first hit before the drop) or first[drop(y)].
# Hand case m = 27: orbit 27, 41, 62, 31, 47, 71, ...; y = 9 -> 14 -> 7 -> 11 -> 17 -> 26 -> 13 -> 20 -> 10 -> 5 -> 8 -> 4 -> 2 -> 1 never
# meets early; the start 31 > 27 is not allowed; checked by the brute-force function below on small m.
import sys, math
import numpy as np
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
def orbit(m):
    o = [m]
    while o[-1] != 1: o.append(T(o[-1]))
    return o
def first_meeting(m):
    orb = orbit(m); idx = {}
    for j, v in enumerate(orb): idx.setdefault(v, j)
    keys = np.array(sorted(idx), dtype=np.int64); vals = np.array([idx[k] for k in sorted(idx)], dtype=np.int64)
    y = np.arange(m, dtype=np.int64); res = np.full(m, -1, dtype=np.int64); ptr = np.zeros(m, dtype=np.int64)
    res[1] = idx[1]; res[0] = 10**9
    cur = y.copy(); act = np.arange(2, m, dtype=np.int64)
    # a start y itself on the orbit of m (possible only for y < m at dates after the stopping time)
    def lookup(c):
        pos = np.searchsorted(keys, c); pos[pos == len(keys)] = 0
        hit = keys[pos] == c
        return hit, vals[pos]
    h, v = lookup(cur[act]); res[act[h]] = v[h]; act = act[~h]
    while len(act):
        c = cur[act]; c = np.where(c & 1 == 1, (3*c + 1) >> 1, c >> 1); cur[act] = c
        h, v = lookup(c); res[act[h]] = v[h]
        dropped = (c < act) & ~h; ptr[act[dropped]] = c[dropped]
        act = act[~h & ~dropped]
    while True:
        un = np.nonzero(res < 0)[0]
        if not len(un): break
        res[un] = res[ptr[un]]; nz = res[un] < 0; ptr[un[nz]] = ptr[ptr[un[nz]]]
    j = int(res[1:].min()); yb = int(np.argmin(res[1:])) + 1
    return j, yb, orb
def brute(m):
    orb = orbit(m); idx = {}
    for j, v in enumerate(orb): idx.setdefault(v, j)
    best = None
    for y in range(1, m):
        x = y
        while x not in idx: x = T(x)
        if best is None or idx[x] < best: best = idx[x]
    return best
for m in (27, 45, 75, 135, 255, 1275, 3195):
    assert first_meeting(m)[0] == brute(m), m
print("brute-force agreement on 7 small m: ok")
LIM = int(sys.argv[1])
print("D, N, m, log2 m, agreement with OOE, stopping time sigma(m) (first j with T^j m < m), first meeting date j*, j*/log2 m, a meeting y")
rows = []
for D in (1, 2, 3, 4, 5):
    for N in (6, 9, 12, 15, 18):
        mod = 2**N * 5 * 3**D
        # m = -5 mod 2^N, m = 0 mod 5*3^D, m odd
        m0 = next(m for m in range(5 * 3**D, 2*mod + 1, 2 * 5 * 3**D) if (m + 5) % 2**N == 0)
        cnt = 0; m = m0
        while m < LIM and cnt < 6:
            j, yb, orb = first_meeting(m)
            agree = 0; x = m
            while "OOE"[agree % 3] == ("O" if x & 1 else "E"): x = T(x); agree += 1
            sig = next(i for i, v in enumerate(orb) if v < m)
            rows.append((D, N, m, math.log2(m), agree, sig, j, j/math.log2(m), yb))
            print("%d %2d %9d %6.2f %3d %4d %4d %5.2f %9d" % rows[-1], flush=True)
            m += mod; cnt += 1
print("members tested: %d ; with j* > agreement length: %d ; with j* = sigma (no meeting before m's own orbit falls below m): %d ; least j*/log2 m: %.3f ; least j*/agreement: %.3f" % (
    len(rows), sum(r[6] > r[4] for r in rows), sum(r[6] == r[5] for r in rows), min(r[7] for r in rows), min(r[6]/r[4] for r in rows)))
