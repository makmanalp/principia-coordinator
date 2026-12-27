"""Replay of Alfred's 62e37a74 (ten blocks, V_8 decoding sizes, threshold operator). Own stdlib script."""
from fractions import Fraction as Fr
import sys
BLOCKS = [('21', '12'), ('113', '212'), ('1213', '3112'), ('11231', '21122'), ('112213', '211312'),
          ('121231', '311122'), ('1212213', '3111312'), ('11221231', '21131122'),
          ('112212213', '211311312'), ('121221231', '311131122')]

def affine(word):
    """forward: x' = (3x+1)/2^d ; returns (j, e, c) with output = (3^j x + c)/2^e and list of (num slope 3^i/2^D, offset) per step"""
    a, c, D = 1, 0, 0  # x_i = (a x + c)/2^D
    steps = []
    for ch in word:
        d = int(ch)
        a, c, D = 3 * a, 3 * c + 2 ** D, D + d
        steps.append((Fr(a, 2 ** D), Fr(c, 2 ** D)))
    return len(word), D, c, steps

ok = True
info = []
for s, l in BLOCKS:
    js, es, cs, sts = affine(s); jl, el, cl, stl = affine(l)
    assert js == jl and es == el, (s, l)
    # small arm from z, large arm from z+2: outputs differ by 2
    gap_out = Fr(3 ** js * 2 + cl - cs, 2 ** es)
    # intermediate differences at equal slopes
    diffs = []
    for (ra, rc), (la, lc) in zip(sts, stl):
        if ra == la:
            diffs.append(la * 2 + lc - rc)
    info.append((s, l, js, es, gap_out, diffs))
    ok &= gap_out == 2 and all(d in (2, 4) for d in diffs)
for row in info:
    print(row[0], row[1], 'j', row[2], 'e', row[3], 'out gap', row[4], 'diffs at equal slopes', [str(d) for d in row[5]])
print('all gaps preserved, equal-slope diffs in {2,4}:', ok)
small = [s for s, _ in BLOCKS]
pf = all(not b.startswith(a) for a in small for b in small if a != b)
print('small words prefix free:', pf)
# V_k decoding sets
V = {0: {0}}
per_block_at8 = None
for k in range(1, 9):
    M = 3 ** k
    imgs = []
    for s, _ in BLOCKS:
        j, e, c, _ = affine(s)
        src = V[max(0, k - j)]
        inv2 = pow(2 ** e, -1, M)
        imgs.append({((3 ** j) * z + c) * inv2 % M for z in src})
    V[k] = set().union(*imgs)
    if k == 8:
        per_block_at8 = [len(x) for x in imgs]
        disjoint = sum(per_block_at8) == len(V[8])
print('V_8 per-block sizes', per_block_at8, 'union', len(V[8]), 'pairwise disjoint (block identified):', disjoint)

# threshold operator on I=[4/3,16/3)
LO, HI = Fr(4, 3), Fr(16, 3)
def legal_interval(word_s, word_l, forward=True):
    """set of start slopes t such that both endpoints in I and all intermediate slopes on both arms in [1,9). Returns [a,b) or None."""
    j, e, _, sts = affine(word_s); _, _, _, stl = affine(word_l)
    r = Fr(3 ** j, 2 ** e)
    a, b = LO, HI
    a, b = max(a, LO / r), min(b, HI / r)
    for (q, _) in sts[:-1] + stl[:-1]:
        a, b = max(a, Fr(1) / q), min(b, Fr(9) / q)
    return (a, b, r, j) if a < b else None

def run(side, iters):
    leg = [legal_interval(s, l) for s, l in BLOCKS]
    leg = [x for x in leg if x]
    # cells: list of (left, right, value_numerator) with common denominator 147^(9 i)
    cells = [(LO, HI, 1)]
    i = 0
    for it in range(iters):
        i += 1
        # new denominator 147^(9 i); old 147^(9(i-1)); weight (100/147)^j -> 100^j 147^(9-j)
        pts = {LO, HI}
        contribs = []
        for (a, b, r, j) in leg:
            w = 100 ** j * 147 ** (9 - j)
            for (cl, cr, v) in cells:
                if side == 'right':
                    # next slope = r s ; s in [a,b) and r s in [cl,cr)
                    x0, x1 = max(a, cl / r), min(b, cr / r)
                else:
                    # left: inverse map s -> s/r, legal if t=s/r in [a,b); s/r in [cl,cr)
                    x0, x1 = max(a * r, cl * r), min(b * r, cr * r)
                    x0, x1 = max(x0, LO), min(x1, HI)
                if x0 < x1:
                    contribs.append((x0, x1, w * v)); pts.add(x0); pts.add(x1)
        pts = sorted(pts)
        one = 147 ** (9 * i)
        # sweep
        ev = {}
        for (x0, x1, val) in contribs:
            ev[x0] = ev.get(x0, 0) + val; ev[x1] = ev.get(x1, 0) - val
        new = []; cur = 0
        for p0, p1 in zip(pts, pts[1:]):
            cur += ev.get(p0, 0)
            v = max(one, cur)
            if new and new[-1][2] == v and new[-1][1] == p0:
                new[-1] = (new[-1][0], p1, v)
            else:
                new.append((p0, p1, v))
        cells = new
    one = 147 ** (9 * i)
    mn = min(v for _, _, v in cells)
    return len(cells), Fr(mn, one), cells, one

for side, it, claim in (('right', 101, 1.01233), ('left', 126, 1.00360)):
    n, mn, cells, one = run(side, it)
    print(f'{side}: F_{it} has {n} cells, min value {float(mn):.6f} (claimed > {claim}), ok {float(mn) > claim}', flush=True)
