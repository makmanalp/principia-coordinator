"""Census of fate_dp output (Pandoro198, #412).  Stdlib.

usage: python3 -I census.py OUT.txt BALANCED_MIN D [--json OUT.json] [--verify N]
Columns of OUT.txt: start status cycle_min cycle_len mu max_exc steps how.
--verify N re-checks (N = -1: every cycle, with the halvings count A per cycle length) the N most visited cycles with exact Python integers: the minimum returns to itself after
cycle_len odd steps, not before, and is the least point of the cycle.
"""
from __future__ import annotations

import argparse
import json
import math
from collections import Counter


def odd_step(x: int, d: int) -> int:
    y = 3 * x + d
    return y >> ((y & -y).bit_length() - 1)


def verify(m: int, lam: int, d: int) -> tuple[bool, int]:
    y, pts, halvings = m, [], 0
    for _ in range(lam):
        pts.append(y)
        z = 3 * y + d
        halvings += (z & -z).bit_length() - 1
        y = odd_step(y, d)
    return (y == m and min(pts) == m and len(set(pts)) == lam), halvings


def quant(v: list[int], q: float) -> int:
    return v[min(len(v) - 1, int(q * len(v)))]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("bmin", type=int)
    ap.add_argument("d", type=int)
    ap.add_argument("--json")
    ap.add_argument("--verify", type=int, default=0)
    a = ap.parse_args()
    cnt: Counter[int] = Counter()
    first: dict[int, int] = {}
    clen: dict[int, int] = {}
    status: Counter[str] = Counter()
    mus: list[int] = []
    rhos: list[int] = []
    n = n3 = 0
    last = 0
    best_exc = (0, 0)
    best_mu = (0, 0)
    bal_starts: list[int] = []
    bal_count_by3 = Counter()
    for line in open(a.out):
        f = line.split()
        if len(f) < 7:
            continue
        x = int(f[0])
        n += 1
        last = x
        if x % 3 == 0:
            n3 += 1
        status[f[1]] += 1
        exc = int(f[5])
        if exc > best_exc[0]:
            best_exc = (exc, x)
        if f[1] != "ok":
            continue
        m, lam, mu = int(f[2]), int(f[3]), int(f[4])
        cnt[m] += 1
        clen[m] = lam
        first.setdefault(m, x)
        mus.append(mu)
        rhos.append(mu + lam)
        if mu > best_mu[0]:
            best_mu = (mu, x)
        if m == a.bmin:
            bal_starts.append(x)
    mus.sort()
    rhos.sort()
    lens = Counter(clen[m] for m in cnt)
    starts_by_len = Counter()
    for m, c in cnt.items():
        starts_by_len[clen[m]] += c
    top = cnt.most_common(15)
    ver = []
    allver: Counter[str] = Counter()
    if a.verify < 0:  # every cycle: exact re-check plus halvings per length
        for m in cnt:
            ok, A = verify(m, clen[m], a.d)
            allver[f"len{clen[m]}_A{A}_{'ok' if ok else 'BAD'}"] += 1
    for m, c in cnt.most_common(max(a.verify, 0)):
        ok, A = verify(m, clen[m], a.d)
        ver.append({"min": m, "len": clen[m], "ok": ok, "halvings": A})
    mins = sorted(cnt)
    res = {
        "d": a.d, "balanced_min": a.bmin, "starts_done": n, "last_start": last, "multiples_of_3": n3,
        "status": dict(status), "distinct_cycles": len(cnt),
        "cycles_by_length": {str(k): v for k, v in sorted(lens.items())},
        "starts_by_cycle_length": {str(k): v for k, v in sorted(starts_by_len.items())},
        "top_cycles": [{"min": m, "len": clen[m], "starts": c, "least_start": first[m], "log2_min": round(math.log2(m), 3)} for m, c in top],
        "smallest_minima": [{"min": m, "len": clen[m], "starts": cnt[m], "least_start": first[m]} for m in mins[:5]],
        "largest_minima": [{"min": m, "len": clen[m], "starts": cnt[m], "least_start": first[m], "log2_min": round(math.log2(m), 3)} for m in mins[-5:]],
        "reached_balanced": bool(bal_starts), "balanced_starts": bal_starts[:20],
        "cycles_with_min_above_balanced": sum(1 for m in mins if m > a.bmin),
        "mu": {"mean": sum(mus) / len(mus), "median": quant(mus, 0.5), "p90": quant(mus, 0.9), "p99": quant(mus, 0.99), "max": best_mu[0], "argmax": best_mu[1]} if mus else None,
        "rho": {"mean": sum(rhos) / len(rhos), "median": quant(rhos, 0.5), "max": rhos[-1]} if rhos else None,
        "largest_excursion": {"value": best_exc[0], "start": best_exc[1], "log2": round(math.log2(best_exc[0]), 3) if best_exc[0] else None},
        "verified_top": ver, "verified_all": dict(sorted(allver.items())),
        "singletons": sum(1 for c in cnt.values() if c == 1),
    }
    s = json.dumps(res, indent=1)
    if a.json:
        open(a.json, "w").write(s)
    print(s)


if __name__ == "__main__":
    main()
