"""Independent finite check of the reversed-span mechanism, restated for (qx+1)/2^e, q = 3, 5, 7.

Written from the statements (HLScopeLagScore.Spans / Schedule, HLScopeFilter.Marks), not from the proofs.
  Marks_q:   2^(e_i) x_(i+1) = q x_i + 1,   S_i = 2^(date_i) x_i,   S_(i+1) = q S_i + 2^(date_i)
  numerator: N_i = S_(i+r+h) - 2^a S_(i+r) + 2^(a+b) S_i
  claim A (powers of two only):  Spans clause at i  =>  2^date(i+r+h) - 2^a 2^date(i+r) + 2^(a+b) 2^date(i) = 2^(w_i),
           w_i = date(i+r+h) - date(i+r) + date(i) + b,  and clauses at i, i+1  =>  w_(i+1) > w_i.
  claim B (any odd q): N_(i+1) = q N_i + 2^(w_i);  y_i = N_i / 2^(w_i) is an integer whose q-orbit has the
           gaps f_i = e_i + e_(i+r+h) - e_(i+r).
  claim C: at w_0 = a + b the obstruction  2^a q^r + 2^(w_0) <= q^(r+h) + 2^(a+b)  is false iff q^h < 2^a.
  claim D: every cycle with n odd steps and A halvings satisfies Spans(n, r, A, b) at every i, for all r, b.
Negative controls at the end.  Run:  python3 -I mech.py
"""
from __future__ import annotations

import itertools
import random


def dates(e: list[int]) -> list[int]:
    d = [0]
    for g in e:
        d.append(d[-1] + g)
    return d


def clause(e: list[int], d: list[int], i: int, h: int, r: int, a: int, b: int, second: bool = True) -> bool:
    alt = d[i + r + h] == d[i + r] + a or d[i + r] == d[i] + b
    return alt and (not second or e[i + r] < e[i] + e[i + r + h])


def wdate(d: list[int], i: int, h: int, r: int, b: int) -> int:
    return d[i + r + h] - d[i + r] + d[i] + b


def claim_a() -> int:
    n = 0
    for h in (1, 2, 3):
        for r in (1, 2, 3):
            for e in itertools.product((1, 2, 3, 4), repeat=r + h + 2):
                e = list(e)
                d = dates(e)
                for a in range(1, 13):
                    for b in range(1, 13):
                        if not clause(e, d, 0, h, r, a, b):
                            continue
                        w0 = wdate(d, 0, h, r, b)
                        assert 2 ** d[r + h] - 2**a * 2 ** d[r] + 2 ** (a + b) == 2**w0, (e, h, r, a, b)
                        n += 1
                        if clause(e, d, 1, h, r, a, b):
                            assert wdate(d, 1, h, r, b) > w0, (e, h, r, a, b)
    return n


def twoadic_start(q: int, e: list[int], extra: int, rng: random.Random) -> int:
    """A positive integer whose q-orbit has the gap sequence e (solved backwards modulo 2^M)."""
    m = sum(e) + extra
    mod = 1 << m
    qi = pow(q, -1, mod)
    x = 1
    for g in reversed(e):
        x = ((x << g) - 1) * qi % mod
    return x + mod * rng.randrange(1, 8)


def orbit(q: int, x: int, n: int) -> tuple[list[int], list[int]]:
    xs, gs = [x], []
    for _ in range(n):
        y = q * x + 1
        g = (y & -y).bit_length() - 1
        gs.append(g)
        x = y >> g
        xs.append(x)
    return xs, gs


def diag_words(h: int, a: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    c = a - h + 1
    return (1,) * h + (c,) + (1,) * (h - 1) + (c,), (1,) * (h + 1) + (c,) + (1,) * (h - 1) + (c,)


def claim_b(q: int, h: int, a: int, rng: random.Random, coeff_shift: int = 0, mult: int | None = None) -> tuple[int, str]:
    """Returns (number of verified y-gaps, status).  coeff_shift / mult mutate the rule (negative controls)."""
    r, b = h, a
    u, v = diag_words(h, a)
    e = [g for _ in range(8) for g in rng.choice((u, v))]
    d = dates(e)
    n = len(e)
    for i in range(n - r - h):
        assert clause(e, d, i, h, r, a, b), "construction"
    x0 = twoadic_start(q, e, 8, rng)
    xs, gs = orbit(q, x0, n)
    assert gs == e, "orbit does not follow e"
    qq = q if mult is None else mult
    s = [(1 << d[i]) * xs[i] for i in range(n + 1)]
    num = [s[i + r + h] - (1 << a) * s[i + r] + (1 << (a + b + coeff_shift)) * s[i] for i in range(n - r - h)]
    w = [wdate(d, i, h, r, b) for i in range(n - r - h)]
    for i in range(len(num) - 1):
        if num[i + 1] != qq * num[i] + (1 << w[i]):
            return i, f"recurrence fails at i = {i}"
    if num[0] <= 0 or num[0] % (1 << w[0]):
        return 0, "y_0 not a positive integer"
    y0 = num[0] >> w[0]
    f = [e[i] + e[i + r + h] - e[i + r] for i in range(n - r - h - 1)]
    _ys, fg = orbit(q, y0, len(f))
    good = 0
    while good < len(f) and fg[good] == f[good]:
        good += 1
    # the start is known modulo 2^(date_n + 8) only: y's gaps are forced while w_(i+1) stays below that
    forced = max(i for i in range(len(w)) if w[i] < d[n]) - 1
    if good < forced:
        return good, f"y-orbit leaves f at {good} (forced through {forced})"
    return forced, "ok"


def obstruction_false(q: int, h: int, r: int, a: int, b: int) -> bool:
    """True when the necessary inequality at w_0 = a + b fails, i.e. the rule excludes."""
    return not (2**a * q**r + 2 ** (a + b) <= q ** (r + h) + 2 ** (a + b))


def cycle_gaps(q: int, d: int, x: int) -> list[int]:
    gs, y = [], x
    while True:
        z = q * y + d
        g = (z & -z).bit_length() - 1
        gs.append(g)
        y = z >> g
        if y == x:
            return gs


def main() -> None:
    rng = random.Random(161)
    print("claim A: identity and monotone dates on", claim_a(), "cases (h, r <= 3, gaps <= 4, a, b <= 12): ok")
    for q, h, a in ((3, 3, 5), (3, 5, 8), (3, 10, 16), (5, 3, 7), (5, 6, 14), (7, 2, 6), (7, 5, 15)):
        assert q**h < 2**a
        res = [claim_b(q, h, a, rng) for _ in range(200)]
        assert all(st == "ok" for _n, st in res), res[:3]
        c_num = q ** (2 * h) - 2**a * q**h + 2 ** (2 * a)
        print(f"claim B: q = {q}, Spans({h},{h},{a},{a}): 200 integer starts, y_0 integer, y-orbit follows f for"
              f" {min(n for n, _ in res)}..{max(n for n, _ in res)} gaps; score ratio {c_num}/2^{2*a} = {c_num / 2**(2*a):.6f}")
    n_c = 0
    for q in (3, 5, 7):
        for h in range(1, 9):
            for r in range(1, 9):
                for a in range(1, 30):
                    for b in range(1, 30):
                        assert obstruction_false(q, h, r, a, b) == (q**h < 2**a)
                        n_c += 1
    print("claim C: exclusion at w_0 = a+b holds iff q^h < 2^a:", n_c, "cases ok")
    for q, d, x in ((3, 1, 1), (3, 5, 19), (3, 5, 23), (3, 5, 187), (3, 5, 347), (5, 1, 13), (5, 1, 17), (5, 1, 1), (7, 1, 1)):
        g = cycle_gaps(q, d, x)
        n, big_a = len(g), sum(g)
        e = g * 12
        dd = dates(e)
        ok = all(clause(e, dd, i, n, r, big_a, b) for r in range(1, 9) for b in range(1, 40)
                 for i in range(len(e) - r - n))
        print(f"claim D: {q}x+{d} cycle of {x}: gaps {g if n < 9 else str(g[:8]) + '...'}, (h, a) = ({n}, {big_a}),"
              f" q^h < 2^a: {q**n < 2**big_a}, Spans(h, r, a, b) at every i for all r <= 8, b < 40: {ok}")
        assert ok
    print("negative controls (each must be rejected):")
    print("  N1 thresholds of 3 used in the 5-world: (q, h, a) = (5, 1, 2), 3 < 4 but 5 > 4:"
          " exclusion derived?", obstruction_false(5, 1, 1, 2, 3))
    e = [1, 2, 1, 2]
    dd = dates(e)
    print("  N2 clause 2 dropped: e = (1,2,1,..), Spans(1,1,2,2) first clause at i = 0, 1:",
          clause(e, dd, 0, 1, 1, 2, 2, second=False), clause(e, dd, 1, 1, 1, 2, 2, second=False),
          "; dates w_0, w_1 =", wdate(dd, 0, 1, 1, 2), wdate(dd, 1, 1, 1, 2), "(not increasing);",
          "with clause 2 the window is rejected:", clause(e, dd, 0, 1, 1, 2, 2))
    print("  N3 coefficient 2^(a+b) -> 2^(a+b+1):", claim_b(3, 3, 5, rng, coeff_shift=1))
    print("  N4 multiplier 3 in the recurrence on a 5x+1 orbit:", claim_b(5, 3, 7, rng, mult=3))
    # N5: criticality at i = 0 dropped: second alternative at i = 0, w_0 = date(r+h)
    q, h, r, a, b = 3, 1, 1, 2, 2
    w0 = 2 + 1  # e_0 = 2 = b (not critical: 4 > 3), e_1 = 1
    print("  N5 start not critical (e_0 = 2, e_1 = 1, Spans(1,1,2,2) by its second alternative): necessary inequality"
          f" 2^a q^r + 2^w0 <= q^(r+h) + 2^(a+b): {2**a * q**r + 2**w0} <= {q**(r+h) + 2**(a+b)}:"
          f" {2**a * q**r + 2**w0 <= q**(r+h) + 2**(a+b)} (no exclusion)")


if __name__ == "__main__":
    main()
