"""Exact integer bounds for the pair matrices of the overlapping four-rank count (n-f892b33831 s.2-4),
at recent exponent t = p/2 (p = 5 is the note's 7/5 certificate; p = 4, 6 are t = 2, 3).

Per-word data: work/p402-overlap/enum_words.py (Pandoro402's independent enumeration; credit).  The
class grouping and the row-slicing trick are Pandoro402's cert402.py; this file only lets p vary.

  fiber of type A over C: words u with C_A(u) = C, size s;  z_A(C) = 2^(-t_A) C mod 243.
  B_z = sum over A-fibers at z of ceil(10^6 s^((p+2)/2));   L_A(z) = ceil((10^(3p-3) B_z)^(1/(p+1)))
        (0 where no fiber sits), so   10^(3p+3) rho_A(z) <= L_A(z)^(p+1),  rho_A(z) = sum s^(1+t).
  T(C,y) = sum_{v in B-fiber C} L_A(y - d_B(v)),  y in (Z/243)^2.
  N_AB = sum_C ceil(10^6 m_B(C)^(-p/2)) * sum_y T(C,y)^(p+1).
Then, for W_AB(u,v) = p(u,v)^(-t) (m_A(u)/m_B(v))^(t/2), p(u,v) = L_A(z_A(u)) / T(C_B(v), z_A(u)+d_B(v)):
      ||W_AB||_F^2 <= 10^-(3p+9) N_AB.
usage: python3 -I cert75.py W5.bin W7.bin OUT.json [--p 5[,4,6]] [--jobs 2]
"""
from __future__ import annotations

import json
import os
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from operator import add

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "p402-overlap"))
import cert402 as c4  # noqa: E402

G = 243
_LD: list[list[int]] = []
_Q = 6


def ceil_root(x: int, k: int) -> int:
    if x <= 0:
        return 0
    r = max(1, int(round(x ** (1.0 / k))))
    while r**k < x:
        r += 1
    while r > 1 and (r - 1) ** k >= x:
        r -= 1
    return r


def weights(data: dict, p: int) -> list[int]:
    inv = pow(2, -data["t"], G)
    bz = [0] * (G * G)
    for c3, c7, ds in data["fibers"]:
        s = len(ds)
        bz[(inv * c3 % G) * G + inv * c7 % G] += c4.ceil_sqrt(10**12 * s ** (p + 2))
    return [ceil_root(10 ** (3 * p - 3) * b, p + 1) if b else 0 for b in bz]


def _init(L: list[int], q: int) -> None:
    global _LD, _Q
    _LD = [L[r * G:(r + 1) * G] * 2 for r in range(G)]
    _Q = q


def sum_pow(ms: tuple[int, ...]) -> int:
    """sum_y T(y)^q, T(y) = sum_{e in ms} L(y - e)."""
    pts = [(e // G, e % G) for e in ms]
    cnt: Counter[int] = Counter()
    for y3 in range(G):
        row: list[int] | None = None
        for e3, e7 in pts:
            sl = _LD[(y3 - e3) % G][G - e7:2 * G - e7]
            row = sl if row is None else list(map(add, row, sl))
        assert row is not None
        cnt.update(row)
    return sum(c * v**_Q for v, c in cnt.items())


def _work(chunk: list[tuple[int, ...]]) -> list[int]:
    return [sum_pow(ms) for ms in chunk]


def n_pair(LA: list[int], cls: Counter, p: int, jobs: int) -> int:
    keys = list(cls)
    chunks = [keys[i::64] for i in range(64)]
    with ProcessPoolExecutor(jobs, initializer=_init, initargs=(LA, p + 1)) as ex:
        res = list(ex.map(_work, chunks))
    tot = 0
    for ch, vals in zip(chunks, res):
        for ms, v in zip(ch, vals):
            tot += cls[ms] * c4.ceil_sqrt(-(-(10**12) // len(ms) ** p)) * v
    return tot


def main() -> None:
    a = sys.argv[1:]
    ps = [int(x) for x in a[a.index("--p") + 1].split(",")] if "--p" in a else [5]
    jobs = int(a[a.index("--jobs") + 1]) if "--jobs" in a else 2
    D = {5: c4.load(a[0]), 7: c4.load(a[1])}
    out: dict = {"nwords": {str(l): D[l]["nwords"] for l in (5, 7)},
                 "maxfiber": {str(l): max(len(f[2]) for f in D[l]["fibers"]) for l in (5, 7)}}
    cls = {B: c4.classes(D[B]) for B in (5, 7)}
    print("classes", {B: len(cls[B]) for B in cls}, flush=True)
    for p in ps:
        L = {A: weights(D[A], p) for A in (5, 7)}
        rec: dict = {"scale_exp": 3 * p + 9}
        for A in (5, 7):
            occ = [x for x in L[A] if x]
            rec[f"L{A}"] = {"occupied": len(occ), "min": min(occ), "max": max(occ), "sum": sum(occ)}
        for pair in ("55", "57", "75"):
            A, B = int(pair[0]), int(pair[1])
            rec[f"N{pair}"] = str(n_pair(L[A], cls[B], p, jobs))
            print(f"p={p} N_{pair} = {rec[f'N{pair}']}", flush=True)
        out[str(p)] = rec
        with open(a[2], "w") as fh:
            json.dump(out, fh, indent=1)


if __name__ == "__main__":
    main()
