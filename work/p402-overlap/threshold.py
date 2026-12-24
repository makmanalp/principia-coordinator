"""Where the overlapping-block certificate of n-f892b33831 stops working.

For a target exponent 1+alpha put beta = 1/alpha (recent weight p^-beta, so that
beta*k = n-k).  The note's recipe at general alpha:
  rho_A(z) = sum over A-fibers at z of s^(1+beta),  L_A(z) = rho_A(z)^(1/(2beta+1)),
  ||W_AB||_F^2 = sum_C m_B(C)^(-beta) sum_y T(C,y)^(2beta+1)   (equality for this L),
  coefficient(alpha) = alpha * sum_AB f_AB * log_3 ||W_AB||_F,  at sigma = log_2 3,
  f_55 = 12a-19, f_57 = f_75 = 8-5a.
alpha = 2/5 reproduces the note's recipe without the integer ceilings.  Floats
(double) here; the exact-integer check at alpha = 2/5 is cert402.py.
usage: python3 -I threshold.py W5.bin W7.bin alpha[,alpha...] [--jobs 2]
"""
from __future__ import annotations

import math
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from itertools import repeat
from operator import add

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cert402 as c  # noqa: E402

G = 243
_LD: list[list[float]] = []
_P = 6.0


def _init(L: list[float], p: float) -> None:
    global _LD, _P
    _LD = [L[r * G:(r + 1) * G] * 2 for r in range(G)]
    _P = p


def _sum_p(ms: tuple[int, ...]) -> float:
    LD = _LD
    pts = [(e // G, e % G) for e in ms]  # T(y) = sum L(y - d)
    tot = 0.0
    for y3 in range(G):
        row: list[float] | None = None
        for e3, e7 in pts:
            sl = LD[(y3 - e3) % G][G - e7:2 * G - e7]
            row = sl if row is None else list(map(add, row, sl))
        assert row is not None
        tot += math.fsum(map(pow, row, repeat(_P)))
    return tot


def _work(chunk: list[tuple[int, ...]]) -> list[float]:
    return [_sum_p(ms) for ms in chunk]


def weights(data: dict, beta: float) -> list[float]:
    inv = pow(2, -data["t"], G)
    rho = [0.0] * (G * G)
    for c3, c7, ds in data["fibers"]:
        s = len(ds)
        rho[(inv * c3 % G) * G + inv * c7 % G] += s ** (1 + beta)
    return [r ** (1 / (2 * beta + 1)) for r in rho]


def log3_norm2(L: list[float], cls: dict, beta: float, jobs: int) -> float:
    keys = list(cls)
    chunks = [keys[i::64] for i in range(64)]
    with ProcessPoolExecutor(jobs, initializer=_init, initargs=(L, 2 * beta + 1)) as ex:
        res = list(ex.map(_work, chunks))
    tot = math.fsum(
        cls[ms] * len(ms) ** (-beta) * v for ch, vals in zip(chunks, res) for ms, v in zip(ch, vals)
    )
    return math.log(tot, 3)


def main() -> None:
    a = sys.argv[1:]
    jobs = int(a[a.index("--jobs") + 1]) if "--jobs" in a else 2
    D = {5: c.load(a[0]), 7: c.load(a[1])}
    cls = {B: c.classes(D[B]) for B in (5, 7)}
    la = math.log2(3)
    f = {"55": 12 * la - 19, "57": 8 - 5 * la, "75": 8 - 5 * la}
    for alpha in (float(x) for x in a[2].split(",")):
        beta = 1 / alpha
        L = {A: weights(D[A], beta) for A in (5, 7)}
        coef = 0.0
        parts = []
        for p in ("55", "57", "75"):
            A, B = int(p[0]), int(p[1])
            v = alpha * 0.5 * log3_norm2(L[A], cls[B], beta, jobs)
            parts.append(f"{p}:{v:.6f}")
            coef += f[p] * v
        print(f"alpha={alpha:.6f} exponent={1 + alpha:.6f} {' '.join(parts)} coefficient={coef:.6f}",
              flush=True)


if __name__ == "__main__":
    main()
