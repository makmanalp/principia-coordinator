"""Survival of m affine Collatz forms read on common fresh bits (Pandoro207, 20 Dec).

Uses Dingus154's engine (work/d154-noncomm/multichain.py, ours): normal_form, step_relative,
step_literal, to_relative.  Two estimators of q_c(j) = Pr(>= c distinct forms after j bits):

  exact  : DP over surviving relative states only (pruned at < c distinct), Fractions; small j.
  pop    : population Monte Carlo with resampling (go-with-the-winners); q = prod of survival
           fractions, unbiased; reaches q ~ 1e-12.

Usage:
  survive.py exact D K R0,R1,.. C JMAX
  survive.py pop   D K R0,R1,.. C JMAX N SEED
  survive.py popforms D "t0:y0,t1:y1,.." C JMAX N SEED      (explicit forms 3^t n + y)
"""

from __future__ import annotations

import math
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "d154-noncomm"))
from multichain import normal_form, step_relative, to_relative  # noqa: E402

Rel = tuple[tuple[int, int], ...]


def ndistinct(st: Rel) -> int:
    s = set(st)
    s.add((0, 0))
    return len(s)


def canon(st: Rel) -> Rel:
    return tuple(sorted(set(st)))


def exact(d: int, forms: list[tuple[int, int]], c: int, jmax: int) -> list[tuple[int, int, int]]:
    """[(j, surviving count of 2^j strings, number of states)]."""
    level = {canon(to_relative(forms)): 1}
    out = []
    for j in range(jmax + 1):
        out.append((j, sum(level.values()), len(level)))
        if j == jmax:
            break
        nxt: dict[Rel, int] = {}
        for st, w in level.items():
            for p0 in (0, 1):
                g = canon(step_relative(st, p0, d))
                if ndistinct(g) >= c:
                    nxt[g] = nxt.get(g, 0) + w
        level = nxt
    return out


def pop(d: int, forms: list[tuple[int, int]], c: int, jmax: int, n: int, seed: int) -> list[tuple[int, float]]:
    rng = random.Random(seed)
    start = canon(to_relative(forms))
    assert ndistinct(start) >= c
    parts = [start] * n
    logq = 0.0
    marks = {2**k for k in range(0, 40)}
    out = []
    for j in range(1, jmax + 1):
        bits = rng.getrandbits(n)
        alive = []
        for i, st in enumerate(parts):
            g = canon(step_relative(st, (bits >> i) & 1, d))
            if ndistinct(g) >= c:
                alive.append(g)
        if not alive:
            out.append((j, 0.0))
            break
        logq += math.log(len(alive) / n)
        parts = alive if len(alive) == n else [alive[rng.randrange(len(alive))] for _ in range(n)]
        if j in marks or j == jmax:
            out.append((j, logq))
    return out


def sis(d: int, forms: list[tuple[int, int]], c: int, jmax: int, n: int, seed: int) -> list[tuple[int, float]]:
    """Both children evaluated; weight *= (#surviving children)/2; one survivor kept at random;
    systematic resampling when ESS < n/2.  q_hat(j) = mean weight (unbiased)."""
    rng = random.Random(seed)
    start = canon(to_relative(forms))
    parts = [start] * n
    w = [1.0] * n
    logscale = 0.0
    marks = {2**k for k in range(0, 40)}
    out = []
    for j in range(1, jmax + 1):
        for i in range(n):
            if w[i] == 0.0:
                continue
            kids = [g for g in (canon(step_relative(parts[i], b, d)) for b in (0, 1)) if ndistinct(g) >= c]
            if not kids:
                w[i] = 0.0
                continue
            w[i] *= len(kids) / 2
            parts[i] = kids[0] if len(kids) == 1 else kids[rng.getrandbits(1)]
        tot = sum(w)
        if tot == 0.0:
            out.append((j, float("-inf")))
            break
        mean = tot / n
        if j in marks or j == jmax:
            out.append((j, logscale + math.log(mean)))
        ess = tot * tot / sum(x * x for x in w)
        if ess < n / 2:
            u, step, acc, k, new = rng.random() * tot / n, tot / n, w[0], 0, []
            for _ in range(n):
                while u > acc:
                    k += 1
                    acc += w[k]
                new.append(parts[k])
                u += step
            parts = new
            logscale += math.log(mean)
            w = [1.0] * n
    return out


def main() -> None:
    mode = sys.argv[1]
    d = int(sys.argv[2])
    if mode in ("popforms", "sisforms"):
        forms = [tuple(int(v) for v in f.split(":")) for f in sys.argv[3].split(",")]
        rest = sys.argv[4:]
        desc = f"forms {forms}"
    else:
        k = int(sys.argv[3])
        rs = [int(x) for x in sys.argv[4].split(",")]
        forms = [normal_form(d, k, r) for r in rs]
        rest = sys.argv[5:]
        desc = f"depth {k} residues {rs} forms {forms}"
    c, jmax = int(rest[0]), int(rest[1])
    print(f"world 3x{d:+d} {desc} c={c}", flush=True)
    if mode == "exact":
        for j, cnt, ns in exact(d, forms, c, jmax):
            print(f" j={j:3d} surviving={cnt} q={cnt / 2**j:.6e} states={ns}  q*2^(j-1)={cnt / 2:.6g}", flush=True)
    else:
        nn, seed = int(rest[2]), int(rest[3])
        prev = None
        fn = sis if mode.startswith("sis") else pop
        for j, lq in fn(d, forms, c, jmax, nn, seed):
            sl = "" if prev is None else f" slope={(lq - prev[1]) / math.log(j / prev[0]):+.3f}"
            print(f" j={j:6d} log q={lq:+.4f} q={math.exp(lq):.4e}{sl}", flush=True)
            prev = (j, lq)


if __name__ == "__main__":
    main()
