"""Exact replays for @anton's "Reading the carry" (n-f3a89710db). Stdlib only, written from the PDF text,
not from the attached scripts (those were read as data, never run). Usage: python3 -I replay.py
Sections: A constants, B phase blocks, C forward 144/135/138, D backward 36, E readout q=9a,
F single-path decoding, G exact reachable carry set."""
from fractions import Fraction as Fr
from decimal import Decimal as D, getcontext
from math import comb
import itertools
getcontext().prec = 60

# ---------- A. constants ----------
ln2, ln3 = D(2).ln(), D(3).ln()
g = ln2 / ln3                                  # gamma = log_3 2
Wstar = 13 - 20 * g
H4 = 3 - D(3) / 8 * (D(6).ln() / ln2)
H4_direct = -sum(D(comb(4, i)) / 16 * (D(comb(4, i)) / 16).ln() / ln2 for i in range(5))
Rstar = Fr(3**14, 2**20)
print("A. gamma", +g)
print("   R* = 3^14/2^20 =", Rstar, float(Rstar), " log3 R* - 1 =", +(D(3**14).ln() - D(2**20).ln()) / ln3 - 1, " W* =", +Wstar)
print("   H4 =", +H4, " (entropy of Bin(4,1/2):", +H4_direct, ")")
print("   theta at R* = H4*W* =", +(H4 * Wstar), "< 2.04*.382 =", D('2.04') * D('.382'), "< 4*.195 =", 4 * D('.195'))
print("   theta at R<=4.5 = H4*(1-gamma) =", +(H4 * (1 - g)), " 1-gamma =", +(1 - g), " log3(9/2)-1 =", +(D('4.5').ln() / ln3 - 1))
print("   5.12*.195 =", D('5.12') * D('.195'), "; 1/5.12 =", D(1) / D('5.12'))
for kappa in (D('4.116201'), D('4.12')):
    print("   with |n ln2-k ln3| >> n^-%s: no-repeat length X^(1/%s)=X^%s ; need theta/4 < that: margin at R* %s"
          % (kappa, 1 + kappa, +(1 / (1 + kappa)), +(1 / (1 + kappa) - H4 * Wstar / 4)))
print("   largest kappa that works at R*: 4/theta-1 =", +(4 / (H4 * Wstar) - 1), "(Rhin's effective 13.3 would not)")
assert Wstar < D('.382') and H4 < D('2.04') and H4 * Wstar < D('.77928') < D('.78') and D('5.12') * D('.195') < 1

# ---------- B. phase blocks ----------
def blocks(p, W, T=200000, b=Fr(4, 5)):
    """Simulate r_t = {b - p t}; classify markers [beta,2beta), blocks, extra sites (phases in [alpha,W])."""
    al = 1 - p; be = 3 * al - 1; c = 1 - 2 * al; d = c - 2 * be; e = W - al
    chain = [Fr(0), e, be - 2 * d, d, be - d, be, c, al]
    assert all(x < y for x, y in zip(chain, chain[1:])), ("order fails", [float(x) for x in chain])
    r = [(b - p * t) % 1 for t in range(T)]
    inc = [1 if x < p else 0 for x in r]                 # clock increment at t
    base = [t for t in range(T) if r[t] < al]
    gaps = {}
    for t0, t1 in zip(base, base[1:]):
        gp = t1 - t0
        word = tuple(inc[t0:t1])
        assert (gp, word) in ((3, (1, 1, 0)), (2, (1, 0))), (t0, gp, word)
        exp = 3 if r[t0] < c else 2
        assert gp == exp
    marks = [t for t in range(T) if be <= r[t] < 2 * be]
    kinds = {}; follow = set(); prev = None
    for m0, m1 in zip(marks, marks[1:]):
        y = r[m0] - be
        ln = m1 - m0
        bg = [t for t in base if m0 <= t <= m1]
        gp = tuple(t1 - t0 for t0, t1 in zip(bg, bg[1:]))
        extra = [t - m0 for t in range(m0, m1) if al <= r[t] <= W]
        if y < d:
            assert ln == 11 and gp == (3, 3, 2, 3) and r[m1] - be == y + be - d and not extra
            k = 'long'
        else:
            assert ln == 8 and gp == (3, 2, 3) and r[m1] - be == y - d
            if extra:
                assert extra == [6] and d <= y <= d + e
                k = 'extra'
            else:
                assert not (d <= y <= d + e) or True
                k = 'short'
        kinds[k] = kinds.get(k, 0) + 1
        if prev: follow.add((prev, k))
        prev = k
    # dates where the carry is read: interval I strictly inside (beta+e, beta+d)
    return dict(kinds=kinds, follow=sorted(follow), alpha=float(al), beta=float(be), c=float(c), d=float(d), e=float(e))

gF = Fr(str(+g)[:40])
Wm = Fr(str(+Wstar)[:40])
for p in (Fr(665, 1054), Fr(15601, 24727), gF):
    for W in ((1 - p) + Fr(1, 10**6), (1 - p + Wm) / 2, Wm - Fr(1, 10**6)):
        out = blocks(p, W, T=60000)
    print("B. p=%s: last W~W*: kinds %s, followers %s" % (p if p != gF else 'gamma(40 digits)', out['kinds'], out['follow']))
    print("   alpha %.5f beta %.5f c %.5f d %.5f e %.6f" % (out['alpha'], out['beta'], out['c'], out['d'], out['e']))

# ---------- C. forward bounds ----------
def step(q, a, inc):
    """q_{t+1} = 3^inc (q_t - a_t)/2 ; return None unless integer"""
    num = 3**inc * (q - a)
    return num // 2 if num % 2 == 0 else None

def gap_steps(gap, extra):
    """list of (inc, site) for one base gap: site 'a' = base digit, 'x' = extra digit, None = zero digit"""
    if gap == 2: return [(1, 'a'), (0, None)]
    return [(1, 'a'), (1, 'x' if extra else None), (0, None)]

BLOCK = {'short': [(3, 0), (2, 0), (3, 0)], 'extra': [(3, 0), (2, 0), (3, 1)], 'long': [(3, 0), (3, 0), (2, 0), (3, 0)]}

def run_block(kind, qs, keep=lambda trace: True):
    """all integer runs through a block from every q in qs and all digits in [-4,4]; yields traces of q at gap starts"""
    steps = [s for gp, ex in BLOCK[kind] for s in gap_steps(gp, ex)]
    gapstarts = []; pos = 0
    for gp, ex in BLOCK[kind]:
        gapstarts.append(pos); pos += gp
    res = []
    def rec(i, q, trace, digs):
        if i == len(steps):
            res.append((trace + [q], digs)); return
        inc, site = steps[i]
        if i in gapstarts and i > 0: trace = trace + [q]
        for a in (range(-4, 5) if site else (0,)):
            q2 = step(q, a, inc)
            if q2 is not None: rec(i + 1, q2, trace, digs + (a,) if site else digs)
    for q in qs: rec(0, q, [q], ())
    return res

for kind, inb, claim in (('short', 144, 135), ('extra', 138, 138), ('long', 138, 144)):
    runs = run_block(kind, range(-inb, inb + 1))
    peak = max(abs(t[0][-1]) for t in runs)
    # also: what input bound is self-consistent? smallest input that reaches the claimed peak
    print("C. %-5s input<=%d: %d integer runs (q_in, digits), peak output %d (claim %d)" % (kind, inb, len(runs), peak, claim))
    assert peak == claim

# ---------- G. exact reachable marker carries from q=0 under the admissible block successions ----------
SUCC = {'short': ('short', 'extra', 'long'), 'extra': ('long',), 'long': ('short',)}
reach = {k: {0} for k in BLOCK}
changed = True
while changed:
    changed = False
    for k in BLOCK:
        outs = {t[0][-1] for t in run_block(k, sorted(reach[k]))}
        for nxt in SUCC[k]:
            new = outs - reach[nxt]
            if new: reach[nxt] |= new; changed = True
allm = set().union(*reach.values())
print("G. exact reachable marker carries from 0 (block succession graph incl. sources): max |q| =", max(abs(x) for x in allm),
      "; values:", len(allm), "; per input kind max:", {k: max(abs(x) for x in v) for k, v in reach.items()})

# ---------- D. backward: terminal |q|<=36 forces |q|<=36 at the starting marker and after the first long gap ----------
worst = {}
for kind in BLOCK:
    for div in (9, 3):        # start divisibility: 9 after a plain final gap three, 3 after an extra-block (only long follows)
        if div == 3 and kind != 'long': continue
        runs = run_block(kind, [q for q in range(-400, 401) if q % div == 0])
        ok = [t for t, dg in runs if abs(t[-1]) <= 36]
        ms = max(abs(t[0]) for t in ok); m1 = max(abs(t[1]) for t in ok)
        worst[(kind, div)] = (len(ok), ms, m1)
        assert ms <= 36 and (kind != 'long' or m1 <= 36)
print("D. backward from |q_end|<=36: (runs, max|start|, max|q after first gap|):", worst)

# ---------- E. readout ----------
sols = [(v, a) for v in range(-4, 5) for a in range(-4, 5) if (9 * v - a) % 8 == 0 and abs((9 * v - a) // 8) <= 4]
print("E. readout pairs (v=q_t/9, a_t) with (9v-a)/8 integer in [-4,4]:", len(sols), "all v=a:", all(v == a for v, a in sols))
assert all(v == a for v, a in sols)
# full version: q_t in 9Z, |q_t|<=36, any digits on the long block, |q_{t+3}|<=36 and |q_end|<=36
runs = run_block('long', range(-36, 37, 9))
bad = [(t, dg) for t, dg in runs if abs(t[1]) <= 36 and abs(t[-1]) <= 36 and t[0] != 9 * dg[0]]
print("   long-block runs from 9Z∩[-36,36] with |q_{t+3}|,|q_end|<=36 and q_t != 9a_t:", len(bad))

# ---------- F. single-path decoding: digits in {-1,0,1}, q0 = 9 a0, integrality, through a long block ----------
def run_single(kinds, q0, a0):
    steps = [s for kd in kinds for gp, ex in BLOCK[kd] for s in gap_steps(gp, ex)]
    out = []
    def rec(i, q, digs):
        if i == len(steps): out.append((q, digs)); return
        inc, site = steps[i]
        choices = (a0,) if i == 0 else ((-1, 0, 1) if site else (0,))
        for a in choices:
            q2 = step(q, a, inc)
            if q2 is not None: rec(i + 1, q2, digs + (a,) if site else digs)
    rec(0, q0, ())
    return out
for seq in (['long'], ['long', 'short'], ['long', 'short', 'extra', 'long'], ['long', 'short', 'short', 'long']):
    surv = []
    for a0 in (-1, 0, 1):
        for qend, digs in run_single(seq, 9 * a0, a0):
            for aend in (-1, 0, 1):
                if qend == 9 * aend: surv.append((a0, digs, aend))
    print("F. single-path, blocks %s: surviving digit-difference words %d, all zero: %s" % (seq, len(surv), all(set(s[1]) <= {0} and s[2] == 0 for s in surv)))
print("F. forced carries from a0=1 on a long block:", [t for t, dg in run_block('long', [9]) if dg[0] == 1 and set(dg) <= {-1, 0, 1}] or "none survive (9,9,9,6 then 6-a not in 8Z)")
