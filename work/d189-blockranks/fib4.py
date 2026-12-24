"""Four-row fiber engine for the block certificates of n-141b239d75, with
general offsets (0, 1, beta, gamma) taken mod 3^l (stdlib, exact integers).

Written from the statement of the note, not from its tag recipe and not from
work/p397-fourranks/fibers.py: a block is a clock word 12122 (l=5) or
1212122 (l=7); a row is F in {1,2}^l, nondecreasing across each clock-1
date; a word is the difference triple of rows (F^1-F^0, F^beta-F^0,
F^gamma-F^0); its fiber is

  C = ( I(F^beta-F^0) - beta*I(F^1-F^0),  I(F^gamma-F^0) - gamma*I(F^1-F^0) )
      mod 3^l,       I(X) = sum_i 3^(l-1-i) 2^(B_i) X_i,

B_i = sum of the clocks before date i.  For (beta, gamma) = (3, 7) this is
the certificate of the note.  The engine returns, per block,
  N_s  = number of fibers holding s distinct words (the note's histogram),
  the mass of each fiber under "four independent uniform rows" (floor).

Runs under CPython 3.15 and PyPy 3.11 (same file).
"""
from __future__ import annotations

import math
from collections import Counter
from itertools import product

CLOCKS = {5: (1, 2, 1, 2, 2), 7: (1, 2, 1, 2, 1, 2, 2)}
NOTE_SIZES = {
    5: [13387, 9655, 7863, 4723, 2024, 930, 262, 79, 29, 1],
    7: [772858, 610421, 507607, 348379, 185904, 114872, 54881, 30462, 13372,
        6554, 2601, 1344, 392, 129, 75, 11, 5, 1],
}
A_LOG = math.log2(3)
F_DENS = {5: 7 * A_LOG - 11, 7: 8 - 5 * A_LOG}  # blocks per date at sigma = log_2 3


def units(
    l: int, rows_n: int = 4, free: bool = False, clocks: tuple[int, ...] | None = None
) -> list[list[tuple[tuple[int, ...], int]]]:
    """Per unit (a 12 pair or a single 2): the distinct difference tuples
    (I-contributions of rows 1..R-1 minus row 0) with the number of row
    tuples giving each.  free=True drops the row constraint (a broken input)."""
    clocks = clocks or CLOCKS[l]
    l = len(clocks)
    B = [sum(clocks[:i]) for i in range(l)]
    w = [3 ** (l - 1 - i) * 2 ** B[i] for i in range(l)]
    out = []
    i = 0
    while i < l:
        if clocks[i] == 1:
            pats = [(1, 1), (1, 2), (2, 2)] + ([(2, 1)] if free else [])
            vals = [w[i] * p[0] + w[i + 1] * p[1] for p in pats]
            i += 2
        else:
            vals = [w[i], 2 * w[i]]
            i += 1
        c: Counter[tuple[int, ...]] = Counter()
        for t in product(vals, repeat=rows_n):
            c[tuple(x - t[0] for x in t[1:])] += 1
        out.append(sorted(c.items()))
    return out


def fibers(
    l: int,
    beta: int,
    gamma: int,
    want_mass: bool = True,
    free: bool = False,
    clocks: tuple[int, ...] | None = None,
) -> tuple[list[int], list[int], int]:
    """Return (count array, mass array, total mass) indexed by p*M+q."""
    us = units(l, free=free, clocks=clocks)
    M = 3 ** (len(clocks) if clocks else l)
    half: list[list[tuple[int, int, int]]] = []
    for grp in (us[: len(us) // 2], us[len(us) // 2:]):
        acc = [(0, 0, 1)]
        for u in grp:
            ul = [((t[1] - beta * t[0]) % M, (t[2] - gamma * t[0]) % M, m) for t, m in u]
            acc = [((p + p2) % M, (q + q2) % M, m * m2) for p, q, m in acc for p2, q2, m2 in ul]
        half.append(acc)
    h1, h2 = half
    cnt = [0] * (M * M)
    mass = [0] * (M * M) if want_mass else []
    tot = 0
    for p, q, m in h1:
        for p2, q2, m2 in h2:
            pp = p + p2
            if pp >= M:
                pp -= M
            qq = q + q2
            if qq >= M:
                qq -= M
            idx = pp * M + qq
            cnt[idx] += 1
            if want_mass:
                mass[idx] += m * m2
    if want_mass:
        tot = sum(mass)
    return cnt, mass, tot


def hist(cnt: list[int]) -> list[int]:
    c = Counter(cnt)
    return [c.get(s, 0) for s in range(1, max(c) + 1)]


def log3Z(ns: list[int], alpha: float) -> float:
    return math.log(sum(n * s ** (1 + 1 / alpha) for s, n in enumerate(ns, 1)), 3)


def coefficient(hs: dict[int, list[int]], alpha: float) -> float:
    return sum(F_DENS[l] * alpha * log3Z(hs[l], alpha) for l in hs)


def alpha_star(hs: dict[int, list[int]]) -> float:
    lo, hi = 0.05, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if coefficient(hs, mid) < 1 else (lo, mid)
    return lo


def uniform_terms(l: int, cnt: list[int], mass: list[int], tot: int) -> tuple[float, float]:
    """(H(w), H(w|C)) in trits for four independent uniform rows on the block."""
    us = units(l)
    hw = 0.0  # words carry multiplicity m (constant row tuples merge)
    for u in us:
        t = sum(m for _, m in u)
        hw += -sum((m / t) * math.log(m / t, 3) for _, m in u)
    hc = -sum((x / tot) * math.log(x / tot, 3) for x in mass if x)
    return hw, hw - hc


def floor_coefficient(terms: dict[int, tuple[float, float]], alpha: float) -> float:
    return sum(F_DENS[l] * (alpha * terms[l][0] + terms[l][1]) for l in terms)


def floor_alpha(terms: dict[int, tuple[float, float]]) -> float:
    lo, hi = 0.05, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if floor_coefficient(terms, mid) < 1 else (lo, mid)
    return lo


def report(beta: int, gamma: int, ls=(5, 7)) -> dict[str, object]:
    hs = {}
    terms = {}
    for l in ls:
        cnt, mass, tot = fibers(l, beta, gamma)
        hs[l] = hist(cnt)
        terms[l] = uniform_terms(l, cnt, mass, tot)
    return {"hist": hs, "terms": terms}


if __name__ == "__main__":
    import sys
    import time

    b, g = (int(x) for x in (sys.argv[1:3] or ("3", "7")))
    t0 = time.time()
    r = report(b, g)
    hs, terms = r["hist"], r["terms"]
    for l in (5, 7):
        print(f"l={l}: words={sum(s * n for s, n in enumerate(hs[l], 1))} fibers={sum(hs[l])} N_s={hs[l]}")
        if (b, g) == (3, 7):
            print(f"   matches n-141b239d75: {hs[l] == NOTE_SIZES[l]}")
        print(f"   3/8*log3 Z = {0.375 * log3Z(hs[l], 0.375):.6f};  uniform rows: H(w)={terms[l][0]:.6f} H(w|C)={terms[l][1]:.6f} trits")
    print(f"offsets (1,{b},{g}): coefficient(3/8)={coefficient(hs, 0.375):.6f}  alpha*={alpha_star(hs):.6f}")
    print(f"   floor (uniform rows): coefficient(3/8)={floor_coefficient(terms, 0.375):.6f}  alpha_floor={floor_alpha(terms):.6f}")
    print(f"   [{time.time() - t0:.1f}s]")
