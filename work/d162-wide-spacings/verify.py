"""Replay for the wide-spacing note (r > 2s).  Stdlib only; run: python3 verify.py  (about a minute).

Blocks: A = 1^(s-1) 2 (short spacing s), B = 1^(r-1) 2 (long spacing r).
 1. full language, root 2: exhaustive count of visitors of degree <= d (0 expected for r > 2s;
    exactly the shifts z^m * (z^r + 2^(r-s) z^s - 2^(r+1)) of anton's visitor for r <= 2s).
 2. T1: on A^inf B A^inf every signed schedule (no root asked) is a monomial when r > 2s;
    control: for r <= 2s non-monomials exist.
 3. T2: on B^inf A B^inf there is no root-2 schedule when r > 2s; without the root condition
    non-monomials exist there (so T2 needs the root); control r <= 2s.
 4. the no-AA visitor  P2 = z^(r+s) + 2^(s+1) z^r - 2^(r+s+2): every window of every tail without two
    adjacent short spacings gives a power of two with increasing dates; it fails on AA (witness shown),
    and a mutated constant fails.
"""
from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import blocks as BL  # noqa: E402
import search as S  # noqa: E402
import sub as SUB  # noqa: E402


def nonmono(sols, d):
    return [S.poly(g, d)[0] for g, _ in sols if sum(1 for c in S.poly(g, d)[0] if c) > 1]


def anton(s, r, m, d):
    c = [0] * (d + 1)
    c[m] = -2 ** (r + 1)
    c[m + s] = 2 ** (r - s)
    c[m + r] = 1
    return c


ok = True
print("1. full two-distance language, root 2 (exhaustive in degree <= d)")
for s, r, dmax in [(1, 3, 10), (1, 4, 9), (2, 5, 11), (2, 6, 11), (3, 7, 12), (3, 8, 12)]:
    cnt = [len(S.search(s, r, d)[2]) for d in range(r, dmax + 1)]
    print(f"   (s,r)=({s},{r}) r>2s   d={r}..{dmax}: visitors {cnt}")
    ok &= not any(cnt)
for s, r in [(1, 2), (2, 3), (2, 4), (3, 5), (3, 6), (4, 7)]:
    d = r + 2
    sols = S.search(s, r, d)[2]
    got = sorted(S.poly(g, d)[0] for g, _ in sols)
    want = sorted(anton(s, r, m, d) for m in range(3))
    print(f"   (s,r)=({s},{r}) r<=2s  d={d}: visitors {len(sols)}; all are z^m*anton: {got == want}")
    ok &= got == want

print("2. T1: A^inf B A^inf, any signed schedule (root-free): non-monomials")
for s, r, d in [(1, 3, 7), (1, 4, 7), (2, 5, 8), (2, 6, 9), (3, 7, 10)]:
    sols = SUB.run(s, r, d, ["A:B:A"], free=True, quiet=True)
    nm = nonmono(sols, d)
    print(f"   (s,r)=({s},{r}) r>2s  d={d}: schedules {len(sols)} non-monomial {len(nm)}")
    ok &= not nm and len(sols) == d + 1
for s, r, d in [(1, 2, 4), (2, 3, 5), (2, 4, 6)]:
    nm = nonmono(SUB.run(s, r, d, ["A:B:A"], free=True, quiet=True), d)
    print(f"   control (s,r)=({s},{r}) r<=2s d={d}: non-monomial {len(nm)} e.g. {nm[0]}")
    ok &= bool(nm)

print("3. T2: B^inf A B^inf, root 2")
for s, r, d in [(1, 3, 9), (1, 4, 9), (2, 5, 11), (2, 6, 11), (3, 7, 12)]:
    root = SUB.run(s, r, d, ["B:A:B"], quiet=True)
    print(f"   (s,r)=({s},{r}) r>2s  d={d}: root-2 schedules {len(root)}")
    ok &= not root
for s, r, d in [(1, 3, 6), (2, 5, 8)]:
    nm = nonmono(SUB.run(s, r, d, ["B:A:B"], free=True, quiet=True), d)
    print(f"   root dropped (s,r)=({s},{r}) d={d}: non-monomial schedules {len(nm)} e.g. {nm[0]}")
    ok &= bool(nm)
for s, r, d in [(1, 2, 4), (2, 4, 6)]:
    root = SUB.run(s, r, d, ["B:A:B"], quiet=True)
    print(f"   control (s,r)=({s},{r}) r<=2s d={d}: root-2 schedules {len(root)}")
    ok &= bool(root)

print("4. P2 = z^(r+s) + 2^(s+1) z^r - 2^(r+s+2) on tails with no two adjacent short spacings")


def p2_check(s, r, F, const_shift=0):
    """F: factors of length r+s+1.  Returns (number checked, first failure or None)."""
    d = r + s
    bad = None
    for f in sorted(F):
        t = [0]
        for g in f:
            t.append(t[-1] + g)
        vals = []
        for i in (0, 1):
            v = 2 ** t[i + d] + 2 ** (s + 1) * 2 ** t[i + r] - 2 ** (r + s + 2 + const_shift) * 2 ** t[i] if i + d <= len(f) else None
            vals.append(v)
        v0 = vals[0]
        if v0 <= 0 or v0 & (v0 - 1):
            bad = bad or (f, "value", v0)
            continue
        w0 = v0.bit_length() - 1
        if w0 != t[r] + t[r + s] - t[0] - r - 1:
            bad = bad or (f, "date formula", w0)
    return len(F), bad


def p2_gaps(s, r, F2):
    """F2: factors of length r+s+2; check w_{i+1} > w_i."""
    for f in sorted(F2):
        t = [0]
        for g in f:
            t.append(t[-1] + g)
        w = [t[i + r] + t[i + r + s] - t[i] - r - 1 for i in (0, 1)]
        if w[1] <= w[0]:
            return f
    return None


for s, r in [(1, 2), (1, 3), (2, 3), (2, 5), (2, 6), (3, 7), (3, 10), (4, 9)]:
    d = r + s
    F = BL.lang_factors(s, r, d + 1, ["B", "AB"])
    n, bad = p2_check(s, r, F)
    gapbad = p2_gaps(s, r, BL.lang_factors(s, r, d + 2, ["B", "AB"]))
    P3 = 3 ** (r + s) + 2 ** (s + 1) * 3 ** r - 2 ** (r + s + 2)
    Fall = S.factors(s, r, d + 1)
    _, wit = p2_check(s, r, Fall)
    _, mut = p2_check(s, r, F, const_shift=1)
    print(f"   (s,r)=({s},{r}): {n} windows ok={bad is None} dates increase={gapbad is None} P2(3)={P3}>0 | "
          f"AA witness {''.join(map(str, wit[0]))} -> {wit[2]} | mutant (constant doubled) rejected at "
          f"{''.join(map(str, mut[0]))} -> {mut[2]}")
    ok &= bad is None and gapbad is None and P3 > 0 and wit is not None and mut is not None
    ok &= "2" * 1 in "".join(map(str, wit[0]))

print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
