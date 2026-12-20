"""Control for the reversed-span rule (HLScopeLagScore.Spans) on gap sequences.

Written from the Lean statement only:
  date e i = e_0 + ... + e_(i-1)
  Spans e h r a b  :=  for all i:
      (date(i+r+h) = date(i+r) + a  or  date(i+r) = date(i) + b)  and  e_(i+r) < e_i + e_(i+r+h)
  admissible (q-world): q^h < 2^a and q^r < 2^b.

Part 1: 5x+1 orbit of 7, first 10^4 odd visits, exact integers.
Part 2: 10^3 gap sequences drawn uniformly from the parity words of length N whose every prefix is
        critical (2^i <= 3^(odd count)), exact sampler (big-integer completion counts).

For every h, r in 1..8 and every admissible (a, b): the longest stretch of consecutive i on which the
Spans clause holds, and the first failing i counted from i = 0.

Run:  python3 -I control.py            (about 2 min, < 400 MB)
"""
from __future__ import annotations

import json
import random
import sys
from pathlib import Path

HMAX = 8


def gaps_of_orbit(q: int, x: int, n: int) -> tuple[list[int], list[int]]:
    """First n gaps of the (qx+1)/2^e odd-to-odd map from odd x, and the bit sizes of the visits."""
    gaps: list[int] = []
    bits: list[int] = []
    for _ in range(n):
        assert x & 1
        bits.append(x.bit_length())
        y = q * x + 1
        e = (y & -y).bit_length() - 1
        gaps.append(e)
        x = y >> e
    return gaps, bits


def amin(q: int, h: int) -> int:
    """Least a with q^h < 2^a."""
    a = 0
    while 2**a <= q**h:
        a += 1
    return a


def longest_run(m: int) -> int:
    k = 0
    while m:
        m &= m >> 1
        k += 1
    return k


def first_zero(m: int) -> int:
    return ((~m) & (m + 1)).bit_length() - 1


def span_stats(e: list[int], q: int, hmax: int = HMAX) -> dict[tuple[int, int], dict[str, object]]:
    """For each (h, r): best admissible (a, b) for the longest stretch anywhere and from i = 0."""
    n = len(e)
    date = [0] * (n + 1)
    for i, g in enumerate(e):
        date[i + 1] = date[i] + g
    res: dict[tuple[int, int], dict[str, object]] = {}
    for h in range(1, hmax + 1):
        a0 = amin(q, h)
        for r in range(1, hmax + 1):
            b0 = amin(q, r)
            m = n - r - h  # i ranges over 0..m-1 (needs e_(i+r+h))
            ma: dict[int, int] = {}
            mb: dict[int, int] = {}
            for i in range(m):
                if not e[i + r] < e[i] + e[i + r + h]:
                    continue
                av = date[i + r + h] - date[i + r]
                bv = date[i + r] - date[i]
                if av >= a0:
                    ma[av] = ma.get(av, 0) | (1 << i)
                if bv >= b0:
                    mb[bv] = mb.get(bv, 0) | (1 << i)
            best = (0, None, None)
            best0 = (0, None, None)
            # a (or b) that never occurs contributes the empty mask: covered by key None
            for a, x in list(ma.items()) + [(None, 0)]:
                for b, y in list(mb.items()) + [(None, 0)]:
                    z = x | y
                    if not z:
                        continue
                    lr = longest_run(z)
                    if lr > best[0]:
                        best = (lr, a, b)
                    f0 = first_zero(z)
                    if f0 > best0[0]:
                        best0 = (f0, a, b)
            res[(h, r)] = {"longest": best, "from0": best0}
    return res


def table(res: dict[tuple[int, int], dict[str, object]], key: str, hmax: int = HMAX) -> str:
    rows = ["h\\r " + " ".join(f"{r:>12d}" for r in range(1, hmax + 1))]
    for h in range(1, hmax + 1):
        cells = []
        for r in range(1, hmax + 1):
            ln, a, b = res[(h, r)][key]  # type: ignore[misc]
            cells.append(f"{ln:>3d}({a},{b})".rjust(12))
        rows.append(f"{h:>3d} " + " ".join(cells))
    return "\n".join(rows)


def critical_sampler(nsteps: int):
    """Exact uniform sampler of parity words of length nsteps with 2^i <= 3^J_i at every prefix."""
    cap = [(3**j).bit_length() - 1 for j in range(nsteps + 2)]  # 2^i <= 3^j  iff  i <= cap[j]
    # cnt[i] maps J -> number of critical completions of a critical prefix (i, J)
    cnt: list[dict[int, int]] = [dict() for _ in range(nsteps + 1)]
    for j in range(nsteps + 1):
        if nsteps <= cap[j]:
            cnt[nsteps][j] = 1
    for i in range(nsteps - 1, -1, -1):
        nxt = cnt[i + 1]
        cur = cnt[i]
        for j in range(i + 1):
            if i <= cap[j]:
                c = nxt.get(j + 1, 0) + nxt.get(j, 0)
                if c:
                    cur[j] = c
    total = cnt[0][0]

    def draw(rng: random.Random) -> list[int]:
        j = 0
        odd_pos: list[int] = []
        for i in range(nsteps):
            c = cnt[i][j]
            up = cnt[i + 1].get(j + 1, 0)
            if rng.randrange(c) < up:
                odd_pos.append(i)
                j += 1
        return [odd_pos[k + 1] - odd_pos[k] for k in range(len(odd_pos) - 1)]

    return total, draw


def main() -> None:
    out: dict[str, object] = {}
    # ---- Part 1: qx+1 orbits of the least candidate escaping starts (5x+1: 7, 7x+1: 3)
    from fractions import Fraction

    n = 10**4
    for q, x0 in ((5, 7), (7, 3)):
        e, bits = gaps_of_orbit(q, x0, n + 2 * HMAX + 1)
        # smaller starts all fall into a cycle (so x0 is the least start not seen to cycle)
        small = []
        for s0 in range(1, x0):
            y, seen = s0, set()
            while y not in seen and y < 10**12:
                seen.add(y)
                y = (q * y + 1) // 2 if y & 1 else y // 2
            small.append((s0, y in seen))
        # criticality in the q-world: 2^date_k <= q^k for all k >= 1
        date, crit, worst, pq = 0, True, None, 1
        for k in range(1, n + 1):
            date += e[k - 1]
            pq *= q
            if (1 << date) > pq:
                crit, worst = False, k
                break
        # score K = x0 * prod (1 + 1/(q x_i)) over odd visits (exact rational on a prefix)
        x = x0
        prod = Fraction(x0)
        for i in range(80):
            prod *= Fraction(q * x + 1, q * x)
            y = q * x + 1
            x = y >> ((y & -y).bit_length() - 1)
        print(f"{q}x+1 orbit of {x0}: {n} odd visits; visit 10^4 has {bits[n]} bits;"
              f" least visit after index 80: {min(bits[80:])} bits")
        print("  smaller starts (start, cycles):", small)
        print(f"  every prefix {q}-critical (2^date_k <= {q}^k, k <= 10^4):", crit, worst)
        print("  K after 80 odd visits = %.12f" % float(prod))
        print("  mean gap %.4f (log2 q = %.4f)" % (sum(e[:n]) / n, __import__("math").log2(q)))
        res = span_stats(e[: n + 2 * HMAX + 1], q)
        print("  longest stretch anywhere, cell = length(a,b):")
        print(table(res, "longest"))
        f0 = max(v["from0"][0] for v in res.values())  # type: ignore[index]
        print("  first failing i from i = 0, max over h, r <= 8 and admissible (a, b):", f0)
        out[f"q{q}_orbit{x0}"] = {
            "visits": n, "bits_last": bits[n], "critical": crit, "K80": float(prod),
            "longest": {f"{h},{r}": res[(h, r)]["longest"] for (h, r) in res},
            "from0_max": f0,
        }
        sys.stdout.flush()

    # ---- Part 2: random critical words for q = 3
    nsteps = 1600
    total, draw = critical_sampler(nsteps)
    import math

    print(f"\ncritical parity words of length {nsteps}: 2^{math.log2(total):.3f} "
          f"(rate {math.log2(total)/nsteps:.5f} bits/step; H(log2/log3) = 0.94996)")
    rng = random.Random(161)
    nsamp = 1000
    agg_long: dict[tuple[int, int], list[int]] = {}
    agg_0: dict[tuple[int, int], list[int]] = {}
    ngaps: list[int] = []
    best_overall = (0, None)
    for s in range(nsamp):
        g = draw(rng)
        ngaps.append(len(g))
        r3 = span_stats(g, 3)
        for k, v in r3.items():
            agg_long.setdefault(k, []).append(v["longest"][0])  # type: ignore[index]
            agg_0.setdefault(k, []).append(v["from0"][0])  # type: ignore[index]
            if v["longest"][0] > best_overall[0]:  # type: ignore[index]
                best_overall = (v["longest"][0], (k, v["longest"], s))  # type: ignore[index]
    print(f"{nsamp} samples, gaps per sample {min(ngaps)}..{max(ngaps)}, mean gap "
          f"{nsteps/ (sum(ngaps)/nsamp + 1):.4f}")
    print("  longest stretch anywhere: max over samples / median over samples")
    print("h\\r " + " ".join(f"{r:>8d}" for r in range(1, HMAX + 1)))
    tab: dict[str, object] = {}
    for h in range(1, HMAX + 1):
        cells = []
        for r in range(1, HMAX + 1):
            v = sorted(agg_long[(h, r)])
            cells.append(f"{v[-1]:>3d}/{v[len(v)//2]:<3d}".rjust(8))
            tab[f"{h},{r}"] = {"max": v[-1], "median": v[len(v) // 2],
                               "from0_max": max(agg_0[(h, r)])}
        print(f"{h:>3d} " + " ".join(cells))
    print("  first failing i from i = 0: max over samples")
    for h in range(1, HMAX + 1):
        print(f"{h:>3d} " + " ".join(f"{max(agg_0[(h, r)]):>8d}" for r in range(1, HMAX + 1)))
    print("  overall longest:", best_overall)
    out["q3_random_critical"] = {"nsteps": nsteps, "samples": nsamp, "log2_total": math.log2(total),
                                 "table": tab, "overall": str(best_overall)}
    Path(__file__).with_name("out").mkdir(exist_ok=True)
    Path(__file__).with_name("out").joinpath("control.json").write_text(json.dumps(out, indent=1, default=str))


if __name__ == "__main__":
    main()
