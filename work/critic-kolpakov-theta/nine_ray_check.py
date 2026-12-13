#!/usr/bin/env python3 -I
"""Independent check of the nine-ray tables of n-97483f3b05 (Dingus46; stdlib, exact integers; not Lean).
Reads @kolpakovalexander's 14-byte records and PORTS.json as DATA ONLY (no code of theirs is run or imported).
usage: nine_ray_check.py <dir with PORTS.json and data_positive/> [world sample size]

For each record (o, a, h, port, positions) with period delta = 3^(14+o-k) (k = 6 lower, 8 upper) it proves, by
forced-parity affine iteration (an identity in s over all of Z_2, hence in every world 3x+d):
   T^6(arm(82 + 576 t)) = T^(pre+h)(donor arm(da + ds*J)),   t = a + delta*s,  J = j0 + dj*s,
and checks: the residues tile 3^14 (lower) / 3^12 (upper) exactly once; j0, dj natural; the size ratio D/(2^98 B).
World control: the same table is evaluated at t = j/d in the worlds d = -1, 5, 7 (T_d(n) = n/2 or (3n+d)/2 on world
integers n = d*x) and the label (cycle entered) of the buyer arm is compared with that of the selected donor arm."""
import sys, json, struct, os
from fractions import Fraction as F
base = sys.argv[1]
NS = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
PORTS = json.load(open(os.path.join(base, 'PORTS.json')))
REC = struct.Struct('<IBB8B')

def aff(c0, c1, steps):
    """iterate T on the affine form c0 + c1*s, requiring the parity to be forced (c1 even) at every step."""
    for _ in range(steps):
        if c1 & 1: return None
        if c0 & 1: c0, c1 = (3 * c0 + 1) >> 1, (3 * c1) >> 1
        else: c0, c1 = c0 >> 1, c1 >> 1
    return c0, c1

# root identities
assert aff(82, 576, 6) == (107, 729) and aff(9 * 82 - 1, 9 * 576, 6) == (935, 6561)
# port identities: T^pre(arm(da + ds*J)) = seed + 3^14 J
for ray, side, da, ds, pre, seed in PORTS:
    c = (9 * da - 1, 9 * ds) if side else (da, ds)
    assert aff(c[0], c[1], pre) == (seed, 3 ** 14), ray
print('ports ok:', [(p[0], 'upper' if p[1] else 'lower', p[4]) for p in PORTS])

tables = {}
for upper in (False, True):
    k, b0 = (8, 935) if upper else (6, 107)
    arm0 = (9 * 82 - 1, 9 * 576) if upper else (82, 576)
    full = 3 ** (14 if not upper else 12)
    covered = 0; nrec = 0; maxclock = 0; worst = F(0); rays = {}; hist = {}
    seen_levels = []
    for o in range(7):
        delta = 3 ** (14 + o - k)
        path = os.path.join(base, 'data_positive', ('upp' if upper else 'low') + '-ports%d.bin' % o)
        raw = open(path, 'rb').read()
        assert len(raw) % REC.size == 0
        tab = {}
        for off in range(0, len(raw), REC.size):
            a, h1, i, *pos = REC.unpack_from(raw, off)
            h = h1 - 1
            assert 0 <= a < delta and a not in tab
            # disjointness from shallower levels: a mod delta' must not be an address there
            for (dl, tb) in seen_levels:
                assert a % dl not in tb
            odds = pos[:o]
            dnum = sum(3 ** j * 2 ** (h - 1 - e) for j, e in enumerate(odds))
            z0, z1 = b0 + 3 ** k * a, 3 ** k * delta          # target T^6(arm(B)) as a form in s
            y0, r = divmod(2 ** h * z0 - dnum, 3 ** o); assert r == 0
            y1, r = divmod(2 ** h * z1, 3 ** o); assert r == 0
            assert aff(y0, y1, h) == (z0, z1), (upper, o, a)    # T^h(y) = z for every s
            ray, side, da, ds, pre, seed = PORTS[i]
            j0, r = divmod(y0 - seed, 3 ** 14); assert r == 0 and j0 >= 0, (upper, o, a, j0)
            dj, r = divmod(y1, 3 ** 14); assert r == 0 and dj > 0
            # composed identity, checked directly once more from the donor arm
            D0, D1 = da + ds * j0, ds * dj
            c = (9 * D0 - 1, 9 * D1) if side else (D0, D1)
            assert aff(c[0], c[1], pre + h) == (z0, z1)
            assert aff(arm0[0] + arm0[1] * a, arm0[1] * delta, 6) == (z0, z1)
            B0, B1 = 82 + 576 * a, 576 * delta
            rr = max(F(D0, B0), F(D1, B1)); worst = max(worst, rr)
            bits = (rr.numerator // rr.denominator).bit_length()          # 0 means D < B for every s
            bk = 0 if bits == 0 else (1 if bits <= 30 else (2 if bits <= 64 else 3))
            hist[bk] = hist.get(bk, 0) + full // delta
            maxclock = max(maxclock, pre + h); rays[ray] = rays.get(ray, 0) + 1
            tab[a] = (h, i, j0, dj)
            nrec += 1
        covered += len(tab) * (full // delta)
        seen_levels.append((delta, tab))
    assert covered == full
    tables[upper] = seen_levels
    print('   residues by sup D/B: <1: %d, [1,2^30): %d, [2^30,2^64): %d, >=2^64: %d (of %d)'
          % (hist.get(0, 0), hist.get(1, 0), hist.get(2, 0), hist.get(3, 0), full))
    print('%s: %d records tile all %d residues exactly once; every identity holds for all s in Z_2; max donor clock %d; '
          'sup D/(2^98 B) = %.6f; records per ray %s' % ('upper' if upper else 'lower', nrec, full, maxclock,
          float(worst / 2 ** 98), dict(sorted(rays.items()))))

# ---- world control ----
def lookup(upper, tres):
    k = 8 if upper else 6
    for o, (delta, tab) in enumerate(tables[upper]):
        a = tres % delta
        if a in tab: return o, delta, a, tab[a]
    raise KeyError
for d in (1, -1, 5, 7):
    step = (lambda n, d=d: (3 * n + d) >> 1 if n & 1 else n >> 1)
    memo = {}
    def label(n):
        path, seen, x = [], {}, n
        while True:
            if x in memo: lab = memo[x]; break
            if x in seen: lab = min(path[seen[x]:], key=abs); break
            seen[x] = len(path); path.append(x); x = step(x)
        for y in path[:400]: memo[y] = lab
        return lab
    def it(n, m):
        for _ in range(m): n = step(n)
        return n
    tot = ident = 0; qfalse = 0; nonnat = 0; maxr = F(0); labs = {}
    dinv = pow(d % 3 ** 14, -1, 3 ** 14)
    for j in range(1, NS + 1):
        if abs(d) != 1 and j % d == 0: continue
        tot += 1
        nB = 82 * d + 576 * j
        lab2 = []
        for upper in (False, True):
            o, delta, a, (h, i, j0, dj) = lookup(upper, j * dinv)
            q, r = divmod(j - a * d, delta); assert r == 0            # s = q/d
            ray, side, da, ds, pre, seed = PORTS[i]
            Dw = d * da + ds * (d * j0 + dj * q)                        # world integer of the donor
            if (d * j0 + dj * q) * d < 0: nonnat += 1                  # donor parameter J = (d j0 + dj q)/d negative
            armB = 9 * nB - d if upper else nB
            armD = 9 * Dw - d if side else Dw
            assert it(armB, 6) == it(armD, pre + h), (d, j, upper)
            ident += 1
            lb, ld = label(armB), label(armD)
            assert lb == ld
            lab2.append(lb); labs[lb] = labs.get(lb, 0) + 1
            maxr = max(maxr, F(abs(Dw), abs(nB)))
        if lab2[0] != lab2[1]: qfalse += 1
    print('world d=%+d: %d buyers t=j/d, %d/%d selected identities hold and carry the arm label; '
          'false callers (the two arms enter different cycles) %d; donor parameter negative %d; max |D|/(2^98|B|) %.4f; labels %s'
          % (d, tot, ident, 2 * tot, qfalse, nonnat, float(maxr / 2 ** 98), dict(sorted(labs.items()))))
