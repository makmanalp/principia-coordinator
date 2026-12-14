#!/usr/bin/env python3
"""Replay of kolpakovalexander's thermal-window bound at R = 2^71, plus an inverse-tree extension (stdlib, exact integers;
the exponential weights in decimal at 60 digits, which is not directed rounding but is ~1e-50 accurate, far below the
9-decimal readings compared here).

Our reimplementation from the baseline's PROOF.md, read as a specification only (none of its code was run):
  candidate odd w in [R, 2R), all states >= R  =>  2^j R <= u (3 + 1/R)^(o_j) for 1 <= j <= b     (u = bin upper end)
  bins of width P*2^b, P = 3^M: every b-step parity word (first step odd) occurs once per residue class mod P
  a residue class r mod P is discarded in a bin if some inverse path with <= M odd steps, valid on r, maps the bin's upper
  end to a predecessor < R (that predecessor would be rooted, hence so would w)
  per candidate: 17 (w/X)^3 exp(-2 pi w/X), taken at the bin's lower end; tail above 2R: 34 R (2R/X)^3 exp(-4 pi R/X)
  pi is taken as the baseline's lower value 3.14159 (column 'pi=3.14159'), and also as true pi.
Usage: replay3.py base | inv [M b] | worlds
"""
import sys, math
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60
R = 1 << 71
PI_LO = Decimal(314159) / Decimal(100000)
PI = Decimal("3.14159265358979323846264338327950288419716939937510582097494")

def thresholds(R, steps, c=1):
    """t[j][k]: least integer u with u (3R + c)^k >= 2^j R * R^k, i.e. the word cap holds iff u >= t[j][k]."""
    t = []
    for j in range(steps + 1):
        row = []
        for k in range(j + 1):
            num = (R << j) * R**k; den = (3 * R + c)**k
            row.append(-(-num // den))
        t.append(row)
    return t

def words(u, steps, t):
    """number of parity words of length `steps`, first step odd, with u >= t[j][o_j] for every prefix j (two-choice recurrence)."""
    cnt = [0, 1]
    for j in range(1, steps + 1):
        if j > 1: cnt = [x + y for x, y in zip(cnt + [0], [0] + cnt)]
        tj = t[j]
        for k in range(j + 1):
            if cnt[k] and u < tj[k]: cnt[k] = 0
    return sum(cnt)

def inverse_paths(M, c=1):
    """inverse paths with <= M odd steps that can end below R from w in [R, 2R): (P-residue class r mod 3^m, A, B, m) meaning
    the predecessor is p = (A w - B) / 3^m, valid exactly for w = r mod 3^m (A = 2^k).  Odd inverse step: x -> (2x - c)/3."""
    out = []
    # state: x = (A w - B)/3^m as an affine form, plus the congruence class of w mod 3^m on which it is integral
    stack = [(1, 0, 0, 0, 1)]    # (A, B, m, r, mod)
    while stack:
        A, B, m, r, mod = stack.pop()
        if m and A < 3**m:                                              # p(R) < R: can end below R in some bin
            out.append((r, mod, A, B, m))
        if A * 2**(M - m) >= 3**M:                                      # even M - m more odd steps (x 2/3 each) cannot bring it below w
            continue
        stack.append((2 * A, 2 * B, m, r, mod))                         # even inverse step x -> 2x
        if m < M:                                                       # odd inverse step x -> (2x - c)/3, needs 2x - c = 0 mod 3
            nmod = mod * 3                                              # 2(A w - B)/3^m - c = 0 mod 3  <=>  2 A w = 2 B + c 3^m mod 3^(m+1)
            for rr in range(r, nmod, mod):
                if (2 * A * rr - 2 * B - c * 3**m) % (3**(m + 1)) == 0:
                    stack.append((2 * A, 2 * B + c * 3**m, m + 1, rr, nmod))
    return out

BASELINE_PATHS = [(2, 3, 2, 1, 1), (4, 9, 8, 5, 2)]                     # (2w-1)/3 on w = 2 mod 3, (8w-5)/9 on w = 4 mod 9

def discard_rows(M, b, c=1, paths=None):
    """per bin (lower end, word count, surviving residues mod 3^M); bins of width 3^M 2^b over [R, 2R), last bin whole."""
    P = 3**M; width = P << b
    t = thresholds(R, b, c)
    paths = inverse_paths(M, c) if paths is None else paths
    rows = []
    for lower in range(R, 2 * R, width):
        u = lower + width - 1
        n = words(u, b, t)
        keep = set(range(P))
        for r, mod, A, B, m in paths:
            if A * u - B < R * 3**m:                                   # predecessor of the bin's largest w is < R
                keep -= {v for v in range(r, P, mod)}
        rows.append((lower, n, len(keep)))
    return rows

def bound(rows, ratio, pi):
    """sum over bins of count * 17 x^3 e^{-2 pi x}, x = ratio * lower / R, plus the tail above 2R."""
    ratio = Decimal(ratio.numerator) / Decimal(ratio.denominator) if isinstance(ratio, Fraction) else Decimal(ratio)
    tot = Decimal(0)
    for lower, n, keep in rows:
        x = ratio * Decimal(lower) / Decimal(R)
        tot += 17 * n * keep * x**3 * (-2 * pi * x).exp()
    return tot + 34 * Decimal(R) * (2 * ratio)**3 * (-4 * pi * ratio).exp()

def crossing(rows, pi, target=Decimal("0.01")):
    """X/R at which the bound equals the target (the bound decreases in R/X here); bisection on R/X in [8, 9]."""
    lo, hi = Decimal(8), Decimal(9)
    for _ in range(80):
        mid = (lo + hi) / 2
        if bound(rows, mid, pi) > target: lo = mid
        else: hi = mid
    return 1 / hi

def ceil9(d):
    return "%.9f" % (math.ceil(d * 10**9) / 10**9) if d < 1e3 else "%.6g" % d

def base():
    ratios = [Fraction(9), Fraction(17, 2), Fraction(25, 3), Fraction(33, 4), Fraction(8)]
    paths6 = [(lo, words(lo + (R >> 6) - 1, 65, thresholds(R, 65)), 1) for lo in range(R, 2 * R, R >> 6)]
    flat6 = [(lo, (R >> 6) // 2, 1) for lo in range(R, 2 * R, R >> 6)]
    trit = discard_rows(2, 59, paths=BASELINE_PATHS)
    print("== R = 2^71; baseline rows (paths: 64 bins, 65-step words; +predecessors: bins 9*2^59, 59-step words, 2 inverse odd steps)")
    print("  ratio R/X   max integer X              with_paths     with_paths_and_predecessors   prefix_only   [pi = 3.14159]")
    for r in ratios:
        print(f"  {str(r):6s} {R * r.denominator // r.numerator:24d}  {ceil9(bound(paths6, r, PI_LO))}  {ceil9(bound(trit, r, PI_LO))}  {ceil9(bound(flat6, r, PI_LO))}")
    print("  same with true pi:", ", ".join(f"{r}: {ceil9(bound(trit, r, PI))}" for r in ratios))
    for g in (0, 56, 227, 455):
        lo, n, k = trit[g]; print(f"  group {g}: words {n}, surviving residues mod 9: {k}")
    for pi, tag in ((PI_LO, "pi=3.14159"), (PI, "true pi")):
        print(f"  +predecessor bound = 0.01 at X = {crossing(trit, pi):.9f} R ({tag}); at X = 0.120231R: {ceil9(bound(trit, 1 / Decimal('0.120231'), pi))},"
              f" 0.120233R: {ceil9(bound(trit, 1 / Decimal('0.120233'), pi))}, 0.121R: {ceil9(bound(trit, 1 / Decimal('0.121'), pi))}")

def inv():
    Ms = [int(sys.argv[2])] if len(sys.argv) > 2 else [2, 3, 4]
    bs = [int(sys.argv[3])] if len(sys.argv) > 3 else [59]
    for M in Ms:
        print(f"  M = {M}: {len(inverse_paths(M))} inverse paths; residues mod {3**M} that some path can discard: {len({v for r, mod, *_ in inverse_paths(M) for v in range(r, 3**M, mod)})}")
        for b in bs:
            rows = discard_rows(M, b)
            print(f"  M = {M}, bins {3**M}*2^{b} ({len(rows)} bins): bound at 0.121R {ceil9(bound(rows, 1 / Decimal('0.121'), PI_LO))} (pi lo),"
                  f" {ceil9(bound(rows, 1 / Decimal('0.121'), PI))} (true pi); = 0.01 at X = {crossing(rows, PI_LO):.9f} R (pi lo)")

def worlds():
    sys.path.insert(0, __file__.rsplit('/', 1)[0])
    import kp
    print("== true deficit D(X) in each control at X = 0.120231R, 0.120233R, 0.121R (missing odd heads up to 12R)")
    for a, d, N in kp.WORLDS:
        memo, cyc = kp.classify(a, d, N)
        root = memo[1]
        miss = [n for n in range(1, N + 1, 2) if memo[n] != root]
        w0 = miss[0]
        print(f"  {a}x{d:+d}: R = {w0}: " + ", ".join(f"{x}R: {kp.deficit(miss, x * w0):.3e}" for x in (0.120231, 0.120233, 0.121)))
    w = 1568693
    print(f"  3x-7153, one-class label, R = {w}: head alone at 0.121R: {kp.weight(w, 0.121 * w):.3e}; 8 odd class members in [R, 1.47R]"
          f" give at most 8 x that ({8 * kp.weight(w, 0.121 * w):.3e}); members above 1.47R weigh < e^(-2 pi 0.47/0.121) = {math.exp(-2*math.pi*0.47/0.121):.1e} of it each")

if __name__ == "__main__":
    {"base": base, "inv": inv, "worlds": worlds}[sys.argv[1]]()
