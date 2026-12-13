#!/usr/bin/env python3 -I
"""Independent check of the 838-row child progressions of n-d9586ac061 (Dingus46; stdlib, exact integers; not Lean).
Reads anchor27.csv, GUARDED-RAY.json, ROWS.jsonl, LIVE-ROWS.jsonl, GUARDED-ANCHOR.json as DATA ONLY.
usage: anchor_children_check.py <.../family_closure/anchor>
Checks, per child, by forced-parity affine iteration (so for every cofactor k in Z_2, i.e. in every world):
   T^e(N(k)) = T^c(9 D(k) - 1),  0 < 2^g (9D-1) < N on both coefficients,
then reports the densities of the covered classes and decodes the 'Jacobi coefficient' as a residue-class lookup."""
import sys, json, os, math
from fractions import Fraction as F
A = sys.argv[1]; L = os.path.join(A, 'least_anchor')
chart = json.load(open(os.path.join(A, 'GUARDED-RAY.json')))
c0, cs = chart['B']; d0, ds = chart['ray29_physical']
rows = [tuple(int(x) for x in ln.split(',')) for ln in open(os.path.join(L, 'anchor27.csv')) if ln.strip()]
assert len(rows) == 981

def aff(a, b, steps):
    for _ in range(steps):
        if b & 1: return None
        if a & 1: a, b = (3 * a + 1) >> 1, (3 * b) >> 1
        else: a, b = a >> 1, b >> 1
    return a, b
def l10(f): return (math.log(f.numerator) - math.log(f.denominator)) / math.log(10)
def T(n): return (3 * n + 1) >> 1 if n & 1 else n >> 1
def it(n, m):
    for _ in range(m): n = T(n)
    return n

# the 981-row chart: disjoint classes N = n mod d inside N = 3 mod 4, total density
dens = sum(F(1, d) for n, d, *_ in rows)
active = [i for i, r in enumerate(rows) if r[2]]
print('chart: %d rows (%d active), sum 1/d = %s (the class 3 mod 4 has density 1/4); active rows carry %s'
      % (len(rows), len(active), dens, sum(F(1, rows[i][1]) for i in active)))
for n, d, w, ws, m, ms in rows:
    assert n % 4 == 3 and d % 4 == 0 and 0 < m < n and 0 < ms <= d

classes = []   # (r, p, code)
first = [json.loads(l) for l in open(os.path.join(L, 'ROWS.jsonl'))]
live = [json.loads(l) for l in open(os.path.join(L, 'LIVE-ROWS.jsonl'))]
assert len(first) == len(live) == len(active) == 838
gmin = {1: 10 ** 9, 2: 10 ** 9}; rel = {1: [], 2: []}; clocks = {1: set(), 2: set()}
for rec, lv, ix in zip(first, live, active):
    n, d, w, ws, m, ms = rows[ix]
    assert rec['index0'] == ix and lv['row'] == ix
    # first construction
    t0, ts = rec['input_child']; j0, j1 = rec['q13_cofactor']; cl = rec['clock_to_common']
    assert t0 >= 0 and ts > 0
    N0, N1 = n + d * t0, d * ts
    assert aff(27 * (w + ws * t0) + 2, 27 * ws * ts, cl[1]) == aff(N0, N1, cl[0])     # the high anchor meets N
    D0, D1 = d0 + ds * j0, ds * j1
    lhs = aff(N0, N1, cl[0]); rhs = aff(9 * D0 - 1, 9 * D1, cl[-1])
    assert lhs is not None and lhs == rhs, ix
    assert 0 < 9 * D0 - 1 and (9 * D0 - 1) << 339 < N0 and (9 * D1) << 339 < N1
    gmin[1] = min(gmin[1], (N0 // (9 * D0 - 1)).bit_length() - 1, (N1 // (9 * D1)).bit_length() - 1)
    rel[1].append(F(1, ts)); clocks[1].add(cl[-1]); classes.append((N0 % N1, N1, 4 * (ix + 1) + 1, N0))
    # second construction
    t0, s = lv['original_child']; j0, j1 = lv['q13_child']; e, H, c = lv['physical_clocks']
    N0, N1 = n + d * t0, d * s
    D0, D1 = d0 + ds * j0, ds * j1
    lhs = aff(N0, N1, e); rhs = aff(9 * D0 - 1, 9 * D1, c)
    assert lhs is not None and lhs == rhs, ix
    assert 0 < 9 * D0 - 1 and (9 * D0 - 1) << 417 < N0 and (9 * D1) << 417 < N1
    gmin[2] = min(gmin[2], (N0 // (9 * D0 - 1)).bit_length() - 1, (N1 // (9 * D1)).bit_length() - 1)
    rel[2].append(F(1, s)); clocks[2].add(c); classes.append((N0 % N1, N1, 2 * (4 * (ix + 1) + 1), N0))
for c in (1, 2):
    r = rel[c]
    print('construction %d: 838/838 identities T^e N = T^c(9D-1) hold for every cofactor in Z_2; min gain %d bits; '
          'donor clocks %d..%d; child density inside its row: max 10^%.1f, min 10^%.1f'
          % (c, gmin[c], min(clocks[c]), max(clocks[c]), l10(max(r)), l10(min(r))))
tot = sum(F(1, p) for r, p, *_ in classes)
print('all 1676 child classes together: natural density below float range (%.1f; log10 = %.1f); least member of any child class has %d bits'
      % (0.0, l10(tot), min(x[3] for x in classes).bit_length()))
# pairwise disjointness of the two children of each row
for a, b in zip(classes[0::2], classes[1::2]):
    g = math.gcd(a[1], b[1]); assert (a[0] - b[0]) % g != 0

# the selector, with the modular language removed: code(N) = sum of c_{r,p} over classes with N = r mod p
direct = [(rows[i][0], rows[i][1], 4 * (i + 1)) for i in range(981) if not rows[i][2]]
def code(N):
    if N % 2 == 0: return 4 * 982
    if N % 4 == 1: return 4 * 983
    return sum(c for r, p, c in direct if N % p == r) + sum(c for r, p, c, _ in classes if N % p == r)
zeros = [N for N in range(1, 2000) if code(N) == 0]
print('code(N) for N < 2000: %d zeros, first %s; share of N = 3 mod 4 below 10^5 with code 0: %.4f'
      % (len(zeros), zeros[:8], sum(1 for N in range(3, 100000, 4) if code(N) == 0) / 25000))
g = json.load(open(os.path.join(L, 'GUARDED-ANCHOR.json')))
N, W, C, D = g['least_start'], g['anchor'], g['active_q13_buyer'], g['ray29_donor']
assert N % 768 == 751 and W % 65536 == 64177 and (N - 751) // 768 == (W - 64177) // 65536
anc = 27 * W + 2
cl = g['individual_clocks']
v = it(N, cl[0])
assert v == it(anc, cl[1]) == it(9 * C - 1, cl[2]) == it(9 * D - 1, cl[3]) == g['common']
print('row-27 point: N has %d bits, code(N) = %d, T^%d N = T^%d(27w+2) = T^%d(9C-1) = T^%d(9D-1) holds; '
      'C > N: %s, 9D-1 < N/2^417: %s' % (N.bit_length(), code(N), cl[0], cl[1], cl[2], cl[3], C > N, (9 * D - 1) << 417 < N))
