"""Independent recomputation of the integers N_55, N_57, N_75 of n-f892b33831 s.4
(stdlib, exact integers), from the per-word data of enum_words.py.

Definitions used (from the note's statement, s.2-4):
  fiber of type A over C: words u with C_A(u) = C; size s.
  z_A(C) = 2^(-t_A) C mod 243 (both coordinates)  [= 2^(-t_A) R_A(u) mod 243].
  B_z = sum over A-fibers at z of ceil(10^6 s^(7/2));  L_A(z) = ceil((10^12 B_z)^(1/6)).
  T(C,y) = sum_{v in B-fiber C} L_A(y - d_B(v)),  y in (Z/243)^2.
  N_AB = sum_C ceil(10^6 m_B(C)^(-5/2)) * sum_y T(C,y)^6.
sum_y T(C,y)^6 is invariant under a common translation of the d's: fibers are
grouped by the lexicographically least translate of their d-multiset (my
canonical form, coarser than the note's "subtract the first sorted entry").
usage: python3 -I cert402.py W5.bin W7.bin [--sign -1|+1] [--pairs 55,57,75] [--jobs 2]
"""
from __future__ import annotations

import marshal
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from math import isqrt
from operator import add

G = 243


def ceil_sqrt(x: int) -> int:
    return 0 if x <= 0 else isqrt(x - 1) + 1


def ceil_root6(x: int) -> int:
    r = max(1, int(round(x ** (1 / 6))))
    while r**6 < x:
        r += 1
    while r > 1 and (r - 1) ** 6 >= x:
        r -= 1
    return r


def load(path: str) -> dict:
    with open(path, "rb") as fh:
        return marshal.load(fh)


def weights(data: dict) -> list[int]:
    """L_A(z) for z = z3*243 + z7 (0 off the occupied set)."""
    t = data["t"]
    inv = pow(2, -t, G)
    Bz = [0] * (G * G)
    for c3, c7, ds in data["fibers"]:
        s = len(ds)
        z = (inv * c3 % G) * G + inv * c7 % G
        Bz[z] += ceil_sqrt(10**12 * s**7)
    return [ceil_root6(10**12 * b) if b else 0 for b in Bz]


def canon(ds: list[int]) -> tuple[int, ...]:
    pts = [(x // G, x % G) for x in ds]
    best: tuple[int, ...] | None = None
    for a3, a7 in set(pts):
        cand = tuple(sorted(((p3 - a3) % G) * G + (p7 - a7) % G for p3, p7 in pts))
        if best is None or cand < best:
            best = cand
    assert best is not None
    return best


def note_canon(ds: list[int]) -> tuple[int, ...]:
    """The note's form: sort (lexicographic on (d3, d7)), subtract the first entry."""
    pts = sorted((x // G, x % G) for x in ds)
    a3, a7 = pts[0]
    return tuple(((p3 - a3) % G) * G + (p7 - a7) % G for p3, p7 in pts)


_LD: list[list[int]] = []


def _init(L: list[int]) -> None:
    global _LD
    _LD = [L[r * G:(r + 1) * G] * 2 for r in range(G)]


def sum6(ms: tuple[int, ...], sign: int) -> int:
    """sum_y T(y)^6 with T(y) = sum_e L(y - sign*e) over the multiset ms."""
    LD = _LD
    pts = [((-sign * (e // G)) % G, (-sign * (e % G)) % G) for e in ms]
    cnt: Counter[int] = Counter()
    for y3 in range(G):
        row: list[int] | None = None
        for e3, e7 in pts:
            sl = LD[(y3 - e3) % G][G - e7:2 * G - e7]
            row = sl if row is None else list(map(add, row, sl))
        assert row is not None
        cnt.update(row)
    return sum(c * v**6 for v, c in cnt.items())


def _work(args: tuple[list[tuple[int, ...]], int]) -> list[int]:
    chunk, sign = args
    return [sum6(ms, sign) for ms in chunk]


def classes(data: dict) -> Counter[tuple[int, ...]]:
    return Counter(canon(ds) for _, _, ds in data["fibers"])


def N_pair(LA: list[int], cls: Counter[tuple[int, ...]], sign: int, jobs: int) -> int:
    keys = list(cls)
    chunks = [keys[i::64] for i in range(64)]
    with ProcessPoolExecutor(jobs, initializer=_init, initargs=(LA,)) as ex:
        res = list(ex.map(_work, [(ch, sign) for ch in chunks]))
    tot = 0
    for ch, vals in zip(chunks, res):
        for ms, v in zip(ch, vals):
            m = len(ms)
            tot += cls[ms] * ceil_sqrt(-(-(10**12) // m**5)) * v
    return tot


def main() -> None:
    a = sys.argv[1:]
    sign = int(a[a.index("--sign") + 1]) if "--sign" in a else -1
    pairs = a[a.index("--pairs") + 1].split(",") if "--pairs" in a else ["55", "57", "75"]
    jobs = int(a[a.index("--jobs") + 1]) if "--jobs" in a else 2
    D = {5: load(a[0]), 7: load(a[1])}
    L = {A: weights(D[A]) for A in (5, 7)}
    for A in (5, 7):
        occ = sum(1 for x in L[A] if x)
        print(f"A={A}: occupied z = {occ}, max L = {max(L[A])}")
    C = {}
    for B in (5, 7):
        C[B] = classes(D[B])
        nc = len({note_canon(ds) for _, _, ds in D[B]["fibers"]})
        print(f"B={B}: fibers={len(D[B]['fibers'])} my classes={len(C[B])} note-form classes={nc}")
    for p in pairs:
        A, B = int(p[0]), int(p[1])
        N = N_pair(L[A], C[B], sign, jobs)
        print(f"N_{p} (sign {sign:+d}) = {N}", flush=True)


if __name__ == "__main__":
    main()
