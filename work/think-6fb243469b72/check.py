"""Exact small-case checks for the slack depth theorem and the real-place wedge (think-6fb243469b72).

stdlib only.  python3 -I check.py [A|B|C ...]
Walk: (x, y) -> (x+1, y+b), P(b) = (b-1)/2^b (b >= 2).  Weight at (x, y): 1/2 if b == 3 and (x, y) not Bad
(e^{-lam} = 1/2), else 1.  Q_K(x, y) = E prod of the K weights (Lean: Qrec (wt (WB Bad) lam) 1 K x y).
Fixed point with P bits; every DP returns a rigorous bracket (lo, hi) as integers / 2^P.
"""
import math
import sys

P = 160
ONE = 1 << P
BCAP = 70  # steps b > BCAP inside the row range are bracketed by their mass


def tail(m: int) -> tuple[int, int]:
    """sum_{b >= m} (b-1)/2^b = m / 2^(m-1), as (floor, ceil) fixed point (m >= 2)."""
    n = m * ONE
    return n >> (m - 1), -((-n) >> (m - 1))


def dp(K, x, y0, R, bad, beyond=None, exitset=None):
    """Bracket of Q_K(x, y0).  Rows above R: `beyond(k)` = exact value with k steps left (scaled int) or
    None for the bracket [0, 1].  With exitset(a, c) given, computes instead P(walk is in exitset at one
    of its K weight points); rows above R then count as exits."""
    lo = {}
    hi = {}
    for k in range(1, K + 1):  # k = steps left, column a
        a = x + K - k
        nlo, nhi = {}, {}
        for c in range(y0 + 2 * (a - x), R + 1):
            if exitset is not None and exitset(a, c):
                nlo[c] = nhi[c] = ONE
                continue
            white = exitset is None and not bad(a, c)
            sl = sh = 0
            top = min(R - c, BCAP)
            for b in range(2, top + 1):
                if k == 1:
                    vl = vh = 0 if exitset is not None else ONE
                else:
                    vl, vh = lo[c + b], hi[c + b]
                if b == 3 and white and exitset is None:
                    vl >>= 1
                    vh = -((-vh) >> 1)
                sl += ((b - 1) * vl) >> b
                sh += -((-(b - 1) * vh) >> b)
            m = max(top + 1, 2)
            tl, th = tail(m)
            if top < R - c:  # capped inside the range: bracket [0, mass]
                sh += th
            else:
                if exitset is not None:
                    v = ONE if k > 1 else 0
                    sl += (tl * v) >> P
                    sh += -((-th * v) >> P)
                elif beyond is not None:
                    v = beyond(k - 1)  # floor of the exact value; v + 1 is an upper bound
                    sl += (tl * v) >> P
                    sh += -((-th * (v + 1)) >> P)
                    if m <= 3 and white:  # the b = 3 step sits in the tail: its weight is 1/2, not 1
                        sl -= (v + 8) >> 3
                        sh -= v >> 3
                else:
                    sh += th
            nlo[c], nhi[c] = sl, min(sh, ONE)
        lo, hi = nlo, nhi
    return lo[y0], hi[y0]


def part_a():
    print("A. arithmetic of the induction step (exhaustive, K <= 300, S <= 30)")
    bad = 0
    wit = None
    wit14 = None
    for K in range(1, 301):
        for S in range(0, 31):
            smax = (16 * K + 5 * S - 1) // 5  # largest s with 5 s < 16 K + 5 S
            k = 4 * smax // 15  # largest horizon with 15 k <= 4 s
            ok = k < K and K <= 8 * (K - k)
            if 160 * S <= 13 * K and not ok:
                bad += 1
            if 160 * S > 13 * K and not ok and wit is None and k >= 1:
                wit = (K, S, smax, k)
            if 160 * S <= 14 * K and not ok and wit14 is None:
                wit14 = (K, S, smax, k)
    print(f"  5s<16K+5S, 15k<=4s, 160S<=13K  =>  k<K and K<=8(K-k): violations {bad}")
    print(f"  control (hypothesis 160S<=13K dropped): witness (K,S,s,k) = {wit}")
    print(f"  control (13 mutated to 14): witness (K,S,s,k) = {wit14}")
    assert bad == 0 and wit and wit14


def tri_family(S, K):
    """One triangle, corner (0, 0), all points with 2^(-c) <= 2^S 9^(K-a); start at the bottom of column 0."""
    n9 = [9 ** i for i in range(K + 1)]

    def bad(a, c):
        return 0 <= a and c <= 0 and (-c <= S or (a <= K and (1 << (-c - S)) <= n9[K - a]))

    depth0 = S + n9[K].bit_length() - 1
    for a in range(K):  # slack clause at every window point of the triangle (deepest point per column)
        d = S + n9[K - a].bit_length() - 1
        assert 5 * d < 16 * (K - a) + 5 * S
    return bad, -depth0


def part_b():
    print("B. one triangle of depth S + log2(9) K at the start: sup_K K^A Q_K grows like S^A (e^-lam = 1/2)")
    rho = lambda k: (ONE * 7 ** k) // 8 ** k  # all-white value with k steps left (floor)
    print("  S   argmax K   K*Q_K bracket (A=1)          K*Q_K / (S+1)")
    for S in (0, 8, 16, 32, 48):
        best = (0, 0, 0)
        for K in range(2, 2 * S + 72, 4):
            bad, y0 = tri_family(S, K)
            l, h = dp(K, 0, y0, 0, bad, beyond=rho)
            assert l <= h and (h - l) * 10**6 < ONE
            if K * l > best[0]:
                best = (K * l, K * h, K)
        print(f"  {S:<3} {best[2]:<10} [{best[0] / ONE:.6f}, {best[1] / ONE:.6f}]   {best[0] / ONE / (S + 1):.4f}")


def wedge_case(t: int) -> None:
    num, den = 1, 64
    sig = math.log2(9)
    d0 = t * math.log2(3) - 3
    K = round(d0 / (4 - sig))
    S = round(K ** 0.75)
    K = round((d0 - S / 2) / (4 - sig))
    x, y0, ew = 1, 3, 1 + K
    p3 = {a: 3 ** (t + 2 * a - 2) for a in range(1, ew + 1)}
    R = p3[ew].bit_length() + 300
    memo = {}

    def black(a, c):
        if (a, c) not in memo:
            r = p3[a] & ((1 << c) - 1)
            memo[(a, c)] = min(r, (1 << c) - r) * den <= num << c
        return memo[(a, c)]

    def below(a, c):  # raw > 1/2
        return 2 * p3[a] > (1 << c)

    def top(a, c):
        while black(a, c + 1):
            c += 1
        return c

    def badp(a, c):  # the shrunk set Bad'
        if not (black(a, c) and below(a, c)):
            return False
        lt = top(a, c)
        return (1 << (lt - c)) <= (9 ** (ew - a)) << S if a <= ew else False

    def inP(a, c):  # wedge: c < L(a) and c >= L(a) + 1 - S - log2(9)(ew - a)
        return (1 << c) < p3[a] and (9 ** (ew - a)) << (c + S) >= 2 * p3[a]

    def badmut(a, c):  # control: shrink with 8^(e-a) in place of 9^(e-a)
        return black(a, c) and below(a, c) and (1 << (top(a, c) - c)) <= (8 ** (ew - a)) << S

    mut = [(a, c) for a in range(x, ew) for c in range(1, R + 1) if inP(a, c) and black(a, c) != badmut(a, c)]
    w1 = c1 = c2 = npts = nblack = 0
    for a in range(x, ew):
        for c in range(1, R + 1):
            if black(a, c) and below(a, c):
                nblack += 1
                lt = top(a, c)
                w1 += not below(a, lt)
            if inP(a, c):
                npts += 1
                c1 += black(a, c) != badp(a, c)
            if badp(a, c):
                c2 += not 5 * (top(a, c) - c) < 16 * (ew - a) + 5 * S
    ql, qh = dp(K, x, y0, R, black)
    bl, bh = dp(K, x, y0, R, badp)
    el, eh = dp(K, x, y0, R, None, exitset=lambda a, c: not inP(a, c))
    cmp_ok = qh <= bl + el
    best = min(
        (math.exp(K * (-sig * th + 2 * th - 2 * math.log(2 - math.exp(th))) - th * d0)
         + math.exp(K * (2 * sig * th - 2 * math.log(2 * math.exp(th) - 1)) - th * (S + sig * K - 1 - d0)))
        for th in [i / 1000 for i in range(1, 300)])
    print(f"  t={t} K={K} S={S} black-below-line={nblack} wedge pts={npts}: (W1) fails {w1}, "
          f"wedge mismatches {c1}, clause fails {c2}")
    print(f"     Q_true in [{ql / ONE:.9f},{qh / ONE:.9f}]  Q_Bad' in [{bl / ONE:.9f},{bh / ONE:.9f}]  "
          f"P_exit in [{el / ONE:.9f},{eh / ONE:.9f}]")
    print(f"     Q_true <= Q_Bad' + P_exit: {cmp_ok};  P_exit <= Phi+ + Phi- = {best:.6f}: {eh / ONE <= best};"
          f"  control Q_true <= Q_Bad' (no exit term): {qh <= bl}")
    print(f"     control (shrink by 8^(e-a), not 9^(e-a)): wedge mismatches {len(mut)}, first {mut[:1]}")
    assert w1 == 0 and c1 == 0 and c2 == 0 and cmp_ok and eh / ONE <= best


def part_c():
    print("C. real place, test eps = 1/64: wedge agreement, slack clause for Bad', comparison with exit probability")
    for t in (12, 20, 30, 40, 60):
        wedge_case(t)


def part_d():
    print("D. planted deepest triangles under the line (t=40, K=58, S=25): steps (ii), (iii) of Theorem R, with controls")
    t, K, S, x = 40, 58, 25, 1
    ew = x + K
    p3 = {a: 3 ** (t + 2 * a - 2) for a in range(1, ew + 1)}
    U = 600  # u = 2^-U: deeper than any row in range

    def inP(a, c):
        return (1 << c) < p3[a] and (9 ** (ew - a)) << (c + S) >= 2 * p3[a]

    def run(shift, base):
        """Corners (j0, l0), l0 = (largest row < L(j0)+1) + shift.  Returns (#triangles, clause fails, wedge misses, first)."""
        fails = miss = ntri = 0
        first = None
        for j0 in range(x, ew):
            l0 = (2 * p3[j0]).bit_length() - 1 + shift
            ntri += 1
            for a in range(j0, ew):
                for c in range(1, l0 + 1):
                    if (9 ** (a - j0)) << (l0 - c) > 1 << U:
                        continue  # not in the triangle
                    shrunk = (1 << (l0 - c)) <= (base ** (ew - a)) << S
                    if shrunk and not 5 * (l0 - c) < 16 * (ew - a) + 5 * S:
                        fails += 1
                    if inP(a, c) and not shrunk:
                        miss += 1
                        first = first or (j0, l0, a, c)
        return ntri, fails, miss, first

    for shift in (0, -1, -7):
        n, f, m, _ = run(shift, 9)
        print(f"  corner row = top-under-line {shift:+d}: {n} triangles, clause fails {f}, wedge points lost {m}")
        assert f == 0 and m == 0
    n, f, m, w = run(0, 8)
    print(f"  control (shrink by 8^(e-a)): wedge points lost {m}, first (j0,l0,a,c) = {w}")
    assert m > 0
    n, f, m, w = run(3, 9)
    print(f"  control ((W1) dropped: corner 3 rows higher): wedge points lost {m}, first (j0,l0,a,c) = {w}")
    assert m > 0
    n, f, m, w = run(0, 10)
    print(f"  control (shrink by 10^(e-a)): clause fails {f}")
    assert f > 0


if __name__ == "__main__":
    which = sys.argv[1:] or ["A", "B", "C", "D"]
    if "A" in which:
        part_a()
    if "B" in which:
        part_b()
    if "C" in which:
        part_c()
    if "D" in which:
        part_d()
