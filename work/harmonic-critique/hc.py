#!/usr/bin/env python3 -I
"""Harmonic-criterion critique (part m-d81129a7cf86), Dingus76. Stdlib, exact integers.

Line x_t = 991 + 1458 t, t > 0. For a label P a forward failure is P(x_t)=1, P(9x_t)=0, a reverse
failure is P(x_t)=0, P(9x_t)=1.

Sections (python3 -I hc.py [TMAX]):
 A  one-point plants: label P_m = "the T-orbit does not visit m" (= reach-1 label of T_m, T_m(m)=2m),
    m prime to 3 and off the trunk 1,2,4,8,16. Counts of both failure kinds, t <= TMAX,
    with and without the cuts t mod 256 in {179,223}; dyadic block shares; sign of rev - fwd.
 B  world 3x+5, label "reaches 1" (cycle 1,4,2), same line.
 C  planted powers of 3 (T(3^j) = 3^(j+1), j >= 2): the series is empty on the line.
 D  finite identities of n-c607af73e6 under the planted label m=5: number of exceptional a.
 E  cycle sum rule: eps(l,q) = l ln2 - q ln3 against q/(3R) for the control cycles (floats, display only;
    the exact test is the integer inequality 2^l * prod(3n) vs prod(3n + c) printed beside it).
"""
import sys, math
from array import array

TMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
L = 1 << 20                      # cache bound for labels
MS = [5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 49, 65, 101, 257, 1001]   # prime to 3, off trunk
for m in MS:
    assert m % 3 != 0 and m not in (1, 2, 4, 8, 16) and m < L

def T(n):
    return n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1

def x(t):
    return 991 + 1458 * t

# ---------- cache: mask[v] has bit i set iff the T-orbit of v visits MS[i] -------------------
bit = {m: 1 << i for i, m in enumerate(MS)}
mask = array('L', [0]) * L
for v in range(1, L):
    acc = bit.get(v, 0)
    n = v
    if v > 2:
        while True:
            n = T(n)
            if n < v:
                acc |= mask[n]
                break
            b = bit.get(n)
            if b:
                acc |= b
    mask[v] = acc

def visits(n):
    """bitmask of the m in MS visited by the T-orbit of n (n may exceed L)."""
    while n >= L:
        n = T(n)
    return mask[n]

def section_A():
    print("== A. one-point plants P_m = 'orbit avoids m' on x_t = 991+1458t, 0 < t <= %d" % TMAX)
    k = len(MS)
    fwd = [0] * k; rev = [0] * k; fwdc = [0] * k; revc = [0] * k
    sf = [0.0] * k; sr = [0.0] * k
    blocks = {}        # j -> [count_t, fwd_m5, rev_m5]
    signch = [0] * k; last = [0] * k; maxabs = [0] * k
    for t in range(1, TMAX + 1):
        a = visits(x(t)); b = visits(9 * x(t))
        d = a ^ b
        j = t.bit_length() - 1
        blk = blocks.setdefault(j, [0, 0, 0]); blk[0] += 1
        if d:
            cut = t % 256 in (179, 223)
            for i in range(k):
                if d >> i & 1:
                    if b >> i & 1:      # 9x visits m (P=0), x avoids (P=1): forward failure
                        fwd[i] += 1; sf[i] += 1.0 / t
                        if not cut: fwdc[i] += 1
                        if i == 0: blk[1] += 1
                    else:
                        rev[i] += 1; sr[i] += 1.0 / t
                        if not cut: revc[i] += 1
                        if i == 0: blk[2] += 1
                    s = rev[i] - fwd[i]
                    if s and last[i] and (s > 0) != (last[i] > 0): signch[i] += 1
                    if s: last[i] = s
                    if abs(s) > maxabs[i]: maxabs[i] = abs(s)
    print("  m      fwd     rev   fwd(cut) rev(cut)  sum1/t fwd  rev   rev-fwd  signchanges max|rev-fwd|")
    for i, m in enumerate(MS):
        print("  %-5d %6d  %6d  %6d  %6d    %.3f  %.3f  %6d  %4d  %5d" % (
            m, fwd[i], rev[i], fwdc[i], revc[i], sf[i], sr[i], rev[i] - fwd[i], signch[i], maxabs[i]))
    print("  dyadic blocks for m=5: j, #t in [2^j,2^(j+1)), share fwd, share rev")
    for j in sorted(blocks):
        c, f, r = blocks[j]
        if c >= 512:
            print("   j=%2d  n=%6d  fwd %.4f  rev %.4f" % (j, c, f / c, r / c))
    return fwd, rev

# ---------- B: world 3x+5 ---------------------------------------------------------------------
def section_B():
    d = 5
    def Td(n):
        return n >> 1 if n & 1 == 0 else (3 * n + d) >> 1
    mins = {1: 1, 5: 0, 19: 0, 23: 0, 187: 0, 347: 0}      # cycle minima of 3x+5 -> reach-1 label
    LB = 1 << 20
    lab = bytearray(LB)       # 1 = reaches 1, 0 = does not
    for v in range(1, LB):
        n = v; steps = 0
        while True:
            if n in mins:
                lab[v] = mins[n]; break
            if n < v:
                lab[v] = lab[n]; break
            n = Td(n); steps += 1
            assert steps < 100000, ("unknown cycle or long orbit in 3x+5", v)
    def reach(n):
        while n >= LB:
            n = Td(n)
        return lab[n]
    fwd = rev = both0 = 0; sf = sr = 0.0
    for t in range(1, TMAX + 1):
        a = reach(x(t)); b = reach(9 * x(t))
        if a and not b: fwd += 1; sf += 1.0 / t
        elif b and not a: rev += 1; sr += 1.0 / t
        elif not a: both0 += 1
    dens = sum(lab[1:]) / (LB - 1)
    print("== B. world 3x+5, label 'reaches 1': share reaching 1 below 2^20 = %.4f" % dens)
    print("  fwd (x reaches, 9x not) %d  rev %d  both fail %d  of %d;  sum 1/t: %.3f, %.3f" % (
        fwd, rev, both0, TMAX, sf, sr))

# ---------- C: planted powers of 3 ---------------------------------------------------------------
def section_C():
    J = 2
    pw = set(3 ** j for j in range(J, 60))
    bad = 0
    for t in range(1, TMAX + 1):
        for n in (x(t), 9 * x(t)):
            # the planted map differs from T only at 3^j, j >= J; follow T and watch for those points
            if n in pw: bad += 1; continue
            n = T(n)
            assert n % 3 != 0     # after one step the orbit is prime to 3 for ever (n/2 only if n prime to 3 or..)
    print("== C. planted powers of 3 (T(3^j)=3^(j+1), j>=%d): starts on the line that are a planted point: %d" % (J, bad))
    print("  after one T-step every x_t and 9x_t is prime to 3 (asserted for t <= %d), so the planted orbit is never met;" % TMAX)
    print("  both failure sets are empty there as far as 3x+1 itself is verified, while the planted map has a divergent orbit.")

# ---------- D: identities of n-c607af73e6 under the planted label --------------------------------
def section_D():
    AMAX = 3000
    i5 = MS.index(5)
    def P(n): return 0 if (visits(n) >> i5) & 1 else 1
    exc = []
    for a in range(AMAX):
        y = 1 + 18 * a; z = 7 + 128 * a; w = 1 + 16 * a
        # exact T identities (hold for every a)
        n = 3 * z
        for _ in range(6): n = T(n)
        assert n == y
        n = z
        for _ in range(7): n = T(n)
        assert n == T(3 * y)
        p1 = (P(3 * y), P(y)); p2 = (P(z), P(3 * z)); p3 = (P(27 * w - 1), P(9 * w - 1))
        if not (p1 == p2 == p3): exc.append(a)
    print("== D. label identities (P(3y),P(y)) = (P(z),P(3z)) = (P(27w-1),P(9w-1)), planted label m=5, a < %d" % AMAX)
    print("  exceptional a (label not invariant at 5):", exc)
    ex2 = []
    for t in range(0, 3000):
        u = 87 + 128 * t
        assert 1 + 729 * u == 64 * x(t)
        n = 2 + 729 * u
        for _ in range(6): n = T(n)
        assert n == 2 * T(9 * x(t))
        if (P(1 + 729 * u), P(2 + 729 * u)) != (P(x(t)), P(9 * x(t))): ex2.append(t)
    print("  (P(1+729u),P(2+729u)) vs (P(x_t),P(9x_t)), u=87+128t, t<3000: exceptional t:", ex2)

# ---------- E: sum rule -------------------------------------------------------------------------
def cycle_of(start, step):
    c = [start]; n = step(start)
    while n != start:
        c.append(n); n = step(n)
    return c

def section_E():
    print("== E. cycle sum rule: sum over odd-type states of ln(1 + c(n)/(3n)) = l ln2 - q ln3 =: eps;")
    print("   with c = 1 and all states >= R it forces 0 < eps <= q/(3R). Exact identity: 2^l * prod(n) = prod(3n + c).")
    rows = []
    for m in (5, 7, 1001):
        # T_m: m -> 2m (increment c(m) = m), 2m -> m
        rows.append(("T_%d plant {m,2m}" % m, 2, [(m, m)]))
    for d, mn in ((5, 19), (5, 23), (5, 187), (5, 347), (-1, 5), (-1, 17), (-7153, 1568693)):
        st = (lambda n, d=d: n >> 1 if n & 1 == 0 else (3 * n + d) >> 1)
        c = cycle_of(mn, st)
        rows.append(("3x%+d cycle min %d" % (d, mn), len(c), [(n, d) for n in c if n & 1]))
    rows.append(("3x+1 cycle {1,2}", 2, [(1, 1)]))
    for name, l, odd in rows:
        q = len(odd)
        lhs = 1 << l; rhs = 1
        for n, c in odd:
            lhs *= n; rhs *= 3 * n + c
        assert lhs == rhs, name
        eps = l * math.log(2) - q * math.log(3)
        R = min(n for n, _ in odd)
        cap = q / (3.0 * R)
        ok = 0 < eps <= cap
        print("  %-28s l=%-3d q=%-3d eps=% .6f  q/(3R)=%.3e  c=1 window 0<eps<=q/(3R): %s" % (
            name, l, q, eps, cap, "inside" if ok else "VIOLATED (the rule sees it)"))

if __name__ == "__main__":
    assert 4880 * 5 == 6100 * 4      # (2^4880 y)^5 <= n^4 with y >= 1 forces n >= 2^6100
    section_A(); section_B(); section_C(); section_D(); section_E()
