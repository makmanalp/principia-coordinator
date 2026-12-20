"""Joint coalescing chain of m affine forms in a world 3x+d (stdlib, exact integers).

A depth-k column 2^k n + r has normal form (t, y): T_d^k(2^k n + r) = 3^t n + y.
Substituting n = 2n' + e sends each form to T_d of it.  We follow m forms at once and
record when the number of DISTINCT forms drops.

Two engines, checked against each other:
  literal  : forms kept as (t, y), all 2^j bit strings enumerated (j small)
  relative : forms kept relative to form 0 as (h_i, c_i),
             c_i = 3^max(0,-h_i) Y_i - 3^max(0,h_i) Y_0  (a small integer), one fair coin
             (= parity of form 0) per step; used for exact DP and for Monte Carlo.

Usage:
  multichain.py check D K R0,R1,..  JMAX          literal vs relative DP, exact, j <= JMAX
  multichain.py dp    D K R0,R1,..  JMAX          exact DP table (share with >= c distinct)
  multichain.py mc    D K R0,R1,..  JMAX SAMPLES SEED   Monte Carlo of tau_c for every c
"""

from __future__ import annotations

import math
import random
import sys
from fractions import Fraction


def normal_form(d: int, k: int, r: int) -> tuple[int, int]:
    """(t, y) with T_d^k(2^k n + r) = 3^t n + y."""
    t, y = 0, r
    a = 1 << k  # coefficient of n is a * 3^t / ... tracked as power of two
    for _ in range(k):
        # form = (a * 3^t) n + y with a even here; parity is that of y
        if y & 1:
            y = (3 * y + d) // 2
            t += 1
        else:
            y //= 2
        a >>= 1
    return t, y


def step_literal(form: tuple[int, int], e: int, d: int) -> tuple[int, int]:
    t, y = form
    v = y + e * 3**t
    if v & 1:
        return t + 1, (3 * v + d) // 2
    return t, v // 2


def literal_counts(d: int, forms: list[tuple[int, int]], jmax: int) -> list[list[int]]:
    """out[j][c] = number of e-strings of length j leaving exactly c distinct forms."""
    m = len(forms)
    out = []
    level = {tuple(forms): 1}
    for j in range(jmax + 1):
        row = [0] * (m + 1)
        for fs, w in level.items():
            row[len(set(fs))] += w
        out.append(row)
        if j == jmax:
            break
        nxt: dict[tuple, int] = {}
        for fs, w in level.items():
            for e in (0, 1):
                g = tuple(step_literal(f, e, d) for f in fs)
                nxt[g] = nxt.get(g, 0) + w
        level = nxt
    return out


def to_relative(forms: list[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    t0, y0 = forms[0]
    rel = []
    for t, y in forms[1:]:
        h = t - t0
        rel.append((h, 3 ** max(0, -h) * y - 3 ** max(0, h) * y0))
    return tuple(rel)


def step_relative(rel: tuple[tuple[int, int], ...], p0: int, d: int) -> tuple[tuple[int, int], ...]:
    """One step; p0 = parity of the reference form (the fair coin)."""
    out = []
    for h, c in rel:
        pi = p0 ^ (c & 1)
        if pi == p0:
            if p0 == 0:
                out.append((h, c // 2))
            else:
                a, b = max(0, -h), max(0, h)
                out.append((h, (3 * c + d * (3**a - 3**b)) // 2))
        elif pi == 1:  # form odd, reference even: h -> h+1
            if h >= 0:
                out.append((h + 1, (3 * c + d) // 2))
            else:
                out.append((h + 1, (c + d * 3 ** (-h - 1)) // 2))
        else:  # form even, reference odd: h -> h-1
            if h >= 1:
                out.append((h - 1, (c - d * 3 ** (h - 1)) // 2))
            else:
                out.append((h - 1, (3 * c - d) // 2))
    return tuple(out)


def distinct(rel: tuple[tuple[int, int], ...]) -> int:
    s = set(rel)
    s.add((0, 0))
    return len(s)


def relative_counts(d: int, forms: list[tuple[int, int]], jmax: int) -> list[list[int]]:
    m = len(forms)
    out = []
    level = {to_relative(forms): 1}
    for j in range(jmax + 1):
        row = [0] * (m + 1)
        for st, w in level.items():
            row[distinct(st)] += w
        out.append(row)
        if j == jmax:
            break
        nxt: dict[tuple, int] = {}
        for st, w in level.items():
            for p0 in (0, 1):
                g = step_relative(st, p0, d)
                nxt[g] = nxt.get(g, 0) + w
        level = nxt
    return out


def mc(d: int, forms: list[tuple[int, int]], jmax: int, samples: int, seed: int) -> dict:
    """tau_c = first time fewer than c distinct forms remain, for c = 2..m (capped at jmax+1)."""
    m = len(forms)
    rng = random.Random(seed)
    marks = [x for x in (4, 16, 64, 256, 1024, 4096, 16384, 65536) if x <= jmax]
    alive = {c: [0] * len(marks) for c in range(2, m + 1)}
    start = to_relative(forms)
    getbit = rng.getrandbits
    for _ in range(samples):
        st = start
        cur = distinct(st)
        tau = {c: jmax + 1 for c in range(2, m + 1)}
        for c in range(cur + 1, m + 1):
            tau[c] = 0
        j = 0
        while cur >= 2 and j < jmax:
            j += 1
            st = step_relative(st, getbit(1), d)
            st = tuple(set(st))  # merged forms move together; keep one copy each
            new = len(st) + (0 if (0, 0) in st else 1)
            if new < cur:
                for c in range(new + 1, cur + 1):
                    tau[c] = j
                cur = new
        for c in range(2, m + 1):
            for i, x in enumerate(marks):
                if tau[c] > x:
                    alive[c][i] += 1
    return {"marks": marks, "alive": alive, "samples": samples}


def main() -> None:
    mode = sys.argv[1]
    d, k = int(sys.argv[2]), int(sys.argv[3])
    rs = [int(x) for x in sys.argv[4].split(",")]
    jmax = int(sys.argv[5])
    forms = [normal_form(d, k, r) for r in rs]
    print(f"world 3x{d:+d} depth {k} residues {rs} forms (t,y) {forms} relative {to_relative(forms)}")
    if mode == "check":
        a = literal_counts(d, forms, jmax)
        b = relative_counts(d, forms, jmax)
        ok = a == b
        print("literal == relative DP for j = 0..%d: %s" % (jmax, ok))
        print("j, counts by number of distinct forms (index 1..m):")
        for j in range(0, jmax + 1, max(1, jmax // 6)):
            print(" ", j, a[j][1:])
        if not ok:
            sys.exit(1)
    elif mode == "dp":
        b = relative_counts(d, forms, jmax)
        m = len(forms)
        for j in range(0, jmax + 1, 2):
            tot = 1 << j
            sh = [float(Fraction(sum(b[j][c:]), tot)) for c in range(2, m + 1)]
            print(" j=%2d  share with >=c distinct, c=2..%d: %s" % (j, m, " ".join("%.5f" % x for x in sh)))
    elif mode == "mc":
        samples, seed = int(sys.argv[6]), int(sys.argv[7])
        res = mc(d, forms, jmax, samples, seed)
        marks = res["marks"]
        print("samples", samples, "seed", seed)
        print("marks            ", marks)
        for c, al in res["alive"].items():
            p = [x / samples for x in al]
            print(f"P(>= {c} distinct) ", ["%.5f" % x for x in p], "counts", al)
            sl = []
            for i in range(1, len(marks)):
                if al[i] > 0 and al[i - 1] > 0:
                    sl.append("%.2f" % (math.log(p[i] / p[i - 1]) / math.log(marks[i] / marks[i - 1])))
                else:
                    sl.append("n/a")
            print(f"   local slope      ", sl)


if __name__ == "__main__":
    main()
