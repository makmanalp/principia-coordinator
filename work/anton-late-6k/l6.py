"""Late exits split by exit time, and where the after-6k mass goes (Pandoro253, 20 Dec 2026).

Reuses work/anton-late-exit/le.py (Sup, WORLDS, mult).  Readings (anton, research/late.md):
  tau_L(x) = first i >= 0 with T^i x > L (infinity if none); late cell = k < tau_L(n+j) < inf,
  counted with Hankel multiplicity m(x) over X <= n < 2X, 0 <= j < N, X = 2^k, N = X/32.
For every late address we walk on to the exit and record
  tau (exact), mn = min_{0 <= t < tau} T^t x  ("small origin"), ev = T^tau x (exit value),
  v6 = T^{6k} x for tau > 6k.
Bins: (k, 4k], (4k, 6k], (6k, c k] with c = 6.52835 (= 1/a + 1/b), (c k, inf).

  run --world W --kmin a --kmax b      one JSON line per k (caps 3X, kX, X^1.5, 64X)
  selfcheck                            memoised walk vs naive walk at k = 10, 11
"""

from __future__ import annotations

import json
import math
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/anton-late-exit")
from le import WORLDS, Sup  # noqa: E402  # ty: ignore

C65 = 1 / (1 - 0.5 * math.log2(3)) + 1 / math.log2(1.5)  # 6.52835...


def caps(k: int) -> dict[str, int]:
    X = 1 << k
    return {"3X": 3 * X, "kX": k * X, "X^1.5": math.isqrt(X**3), "64X": 64 * X}


def walk_exit(
    y: int, L: int, q: int, d: int, memo: dict[int, tuple[int, int, int]]
) -> tuple[int, int, int]:
    """For y with sup(y) > L: (steps until first value > L, min before it, that value)."""
    path: list[int] = []
    v = y
    while v <= L and v not in memo:
        path.append(v)
        v = (q * v + d) >> 1 if v & 1 else v >> 1
    if v > L:
        e, mn, ev = 0, v, v  # mn = v is a sentinel larger than every path value
    else:
        e, mn, ev = memo[v]
    for p in reversed(path):
        e += 1
        if p < mn:
            mn = p
        memo[p] = (e, mn, ev)
    return memo[y] if path else (e, mn, ev)


def run_k(world: str, k: int, sup: Sup, top: int = 12) -> dict[str, object]:
    q, d = WORLDS[world]
    X = 1 << k
    N = X >> 5
    cs = caps(k)
    names = list(cs)
    Ls = [cs[c] for c in names]
    t4, t6, tc = 4 * k, 6 * k, math.floor(C65 * k)
    bins = [[0] * 4 for _ in names]
    memos: list[dict[int, tuple[int, int, int]]] = [{} for _ in names]
    by_min: list[Counter[int]] = [Counter() for _ in names]
    by_exit: list[Counter[int]] = [Counter() for _ in names]
    by_v6: list[Counter[int]] = [Counter() for _ in names]
    thr = {"<1000": 1000, "<X^1/4": 2 ** (k / 4), "<X^1/2": 2 ** (k / 2)}
    below = [dict.fromkeys(thr, 0) for _ in names]
    taumax = [0] * len(names)
    for x in range(X, 2 * X + N - 1):
        v = x
        mx = x
        mnk = x
        for _ in range(k):
            v = (q * v + d) >> 1 if v & 1 else v >> 1
            if v > mx:
                mx = v
            if v < mnk:
                mnk = v
        s = sup(v)
        w = min(x - X + 1, N, 2 * X + N - 1 - x)
        for i, L in enumerate(Ls):
            if mx > L or s <= L:
                continue
            e, mn, ev = walk_exit(v, L, q, d, memos[i])
            tau = k + e
            mn = min(mn, mnk)
            taumax[i] = max(taumax[i], tau)
            b = 0 if tau <= t4 else 1 if tau <= t6 else 2 if tau <= tc else 3
            bins[i][b] += w
            if tau > t6:
                by_min[i][mn] += w
                by_exit[i][ev] += w
                u = v
                for _ in range(t6 - k):
                    u = (q * u + d) >> 1 if u & 1 else u >> 1
                by_v6[i][u] += w
                for key, th in thr.items():
                    if mn < th:
                        below[i][key] += w
    out: dict[str, object] = {"world": world, "k": k, "X": X, "N": N, "XN": X * N}
    for i, c in enumerate(names):
        late = sum(bins[i])
        aft = bins[i][2] + bins[i][3]
        out[c] = {
            "L": Ls[i],
            "late": late,
            "le4k": bins[i][0],
            "4k_6k": bins[i][1],
            "6k_c": bins[i][2],
            "gt_c": bins[i][3],
            "after6k": aft,
            "after4k": bins[i][1] + aft,
            "taumax": taumax[i],
            "n_min": len(by_min[i]),
            "top_min": by_min[i].most_common(top),
            "top_exit": by_exit[i].most_common(top),
            "top_v6": by_v6[i].most_common(5),
            "below": below[i],
        }
    return out


def naive(x: int, L: int, q: int, d: int) -> tuple[int, int, int] | None:
    t, mn, v = 0, x, x
    seen: set[int] = set()
    while v <= L:
        if v in seen:
            return None  # entered a cycle below L: never exits
        seen.add(v)
        mn = min(mn, v)
        v = (q * v + d) >> 1 if v & 1 else v >> 1
        t += 1
    return t, mn, v


def selfcheck() -> None:
    for world, (q, d) in WORLDS.items():
        for k in (10, 11):
            X, N = 1 << k, (1 << k) >> 5
            row = run_k(world, k, Sup(q, d, size=1 << 16))
            for c, L in caps(k).items():
                bins = [0] * 4
                cnt: Counter[int] = Counter()
                for x in range(X, 2 * X + N - 1):
                    r = naive(x, L, q, d)
                    if r is None or r[0] <= k:
                        continue
                    tau, mn, _ = r
                    w = min(x - X + 1, N, 2 * X + N - 1 - x)
                    t = (
                        0
                        if tau <= 4 * k
                        else 1
                        if tau <= 6 * k
                        else 2
                        if tau <= math.floor(C65 * k)
                        else 3
                    )
                    bins[t] += w
                    if tau > 6 * k:
                        cnt[mn] += w
                r2 = row[c]
                assert isinstance(r2, dict)
                got = [r2["le4k"], r2["4k_6k"], r2["6k_c"], r2["gt_c"]]
                assert got == bins, (world, k, c, got, bins)
                assert (
                    dict(r2["top_min"]) == dict(cnt.most_common(12)) or len(cnt) > 12
                ), (world, k, c)
            print(f"memo walk == naive walk  {world} k={k} (4 caps, 4 bins, min table)")


def main(argv: list[str]) -> None:
    if argv[0] == "selfcheck":
        selfcheck()
        return
    opts = dict(zip(argv[1::2], argv[2::2]))
    world = opts["--world"]
    q, d = WORLDS[world]
    sup = Sup(q, d)
    for k in range(int(opts["--kmin"]), int(opts["--kmax"]) + 1):
        print(json.dumps(run_k(world, k, sup)), flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
