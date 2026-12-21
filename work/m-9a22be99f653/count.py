"""Count trunks of K chained excursions with EVERY launch clean against second rays (Pandoro257, m-9a22be99f653).

Two independent counting paths over the same exact predicate (chain.py):
  dfs  : exact count, no locality assumption: extend letter by letter, check every new point from every launch,
         prune as soon as some launch is undercut (an undercut is permanent).  Streaming DFS, counters only.
  tm   : transfer matrix / sliding window of radius r: launch j is judged on the window of letters j..j+r.
         Valid if no first merge reaches more than r excursions past its launch (checked by dfs and sampling).
         State carried = the last r letters.
  sample: draw words uniformly from the tm-allowed set at large K and run the full exact check on them; any
         undercut is a locality violation (reported).

python3 -I count.py dfs   SETTING Kmax [q]
python3 -I count.py tm    SETTING Kmax r [q]
python3 -I count.py sample SETTING K r N seed [q]
SETTING: const14 | band8 | band24 | const10 | rising (see ALPHABETS).
"""

from __future__ import annotations

import itertools
import math
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chain import Pow, Trunk, cap_memory, full_check  # noqa: E402

Letter = tuple[int, int]


def alphabet(name: str) -> list[Letter]:
    if (
        name == "const14"
    ):  # one height, eight escape-like run lengths (k >= 1.71 (H - 2.2) keeps mean exponent < log2 3)
        return [(14, k) for k in range(24, 32)]
    if name == "const10":
        return [(10, k) for k in range(16, 24)]
    if name == "band8":  # eight heights, k = 2H
        return [(H, 2 * H) for H in range(8, 16)]
    if name == "band24":  # eight heights x three run lengths
        return [(H, math.ceil(u * H)) for H in range(8, 16) for u in (1.8, 2.4, 3.0)]
    if name == "short8":  # non-escape-like control: short runs
        return [(H, 6) for H in range(8, 16)]
    raise SystemExit(f"unknown setting {name}")


def dfs_counts(
    alph: list[Letter], Kmax: int, q: int
) -> tuple[list[int], int, dict[int, int]]:
    """Exact counts N_1..N_Kmax, nodes visited, and histogram of reach (merge excursion - launch) of pruning cuts."""
    pw = Pow(q)
    counts = [0] * (Kmax + 1)
    reach: dict[int, int] = {}
    nodes = 0

    def rec(tr: Trunk, K: int) -> None:
        nonlocal nodes
        for a in alph:
            nodes += 1
            t2 = tr.copy()
            cuts = t2.extend(a[0], a[1], pw, stop_at_first=True)
            if cuts:
                r = cuts[0].at_exc - cuts[0].launch
                reach[r] = reach.get(r, 0) + 1
                continue
            counts[K + 1] += 1
            if K + 1 < Kmax:
                rec(t2, K + 1)

    rec(Trunk(q), 0)
    return counts[1:], nodes, reach


def window_clean(win: tuple[Letter, ...], q: int) -> bool:
    """Launch 0 of the window is clean through the end of the window."""
    return not any(u.launch == 0 for u in full_check(list(win), q))


def tm_counts(
    alph: list[Letter], Kmax: int, r: int, q: int
) -> tuple[list[int], dict[tuple[int, ...], int]]:
    """Counts by sliding window of radius r.  State = indices of the last r letters (fewer at the start)."""
    A = len(alph)
    full: dict[tuple[int, ...], bool] = {}
    for w in itertools.product(range(A), repeat=r + 1):
        full[w] = window_clean(tuple(alph[i] for i in w), q)
    part: dict[tuple[int, ...], bool] = {}
    for ln in range(1, r + 1):
        for w in itertools.product(range(A), repeat=ln):
            part[w] = window_clean(tuple(alph[i] for i in w), q)
    # DP over words; layer[s] = number of length-K prefixes ending in state s (last min(K, r) letters) whose
    # launches 1..K-r are already judged on full windows.
    layer: dict[tuple[int, ...], int] = {(): 1}
    counts = []
    for K in range(1, Kmax + 1):
        new: dict[tuple[int, ...], int] = {}
        for s, c in layer.items():
            for a in range(A):
                w = s + (a,)
                if len(w) == r + 1:
                    if not full[w]:
                        continue
                    w = w[1:]
                new[w] = new.get(w, 0) + c
        layer = new
        # close: the last min(K, r) launches are judged on truncated windows
        tot = 0
        for s, c in layer.items():
            if all(part[s[i:]] for i in range(len(s))):
                tot += c
        counts.append(tot)
    return counts, layer


def spectral_radius(alph: list[Letter], r: int, q: int, iters: int = 400) -> float:
    """Power iteration on the window graph (states = r-tuples, edge s -> s[1:]+(a,) if full[s+(a,)])."""
    A = len(alph)
    states = list(itertools.product(range(A), repeat=r))
    ok = {
        w: window_clean(tuple(alph[i] for i in w), q)
        for w in itertools.product(range(A), repeat=r + 1)
    }
    v = {s: 1.0 for s in states}
    lam = 0.0
    for _ in range(iters):
        nv = {s: 0.0 for s in states}
        for s, x in v.items():
            for a in range(A):
                if ok[s + (a,)]:
                    nv[s[1:] + (a,)] += x
        tot = sum(nv.values())
        if tot == 0:
            return 0.0
        lam = tot / sum(v.values())
        v = {s: x / tot for s, x in nv.items()}
    return lam


def sample_check(
    alph: list[Letter], K: int, r: int, N: int, seed: int, q: int
) -> tuple[int, list[str]]:
    """Uniform samples from the tm-allowed words of length K (backward-count sampling), full exact check each."""
    A = len(alph)
    ok = {
        w: window_clean(tuple(alph[i] for i in w), q)
        for w in itertools.product(range(A), repeat=r + 1)
    }
    part = {
        w: window_clean(tuple(alph[i] for i in w), q)
        for ln in range(1, r + 1)
        for w in itertools.product(range(A), repeat=ln)
    }
    # suffix counts: cnt[k][s] = number of completions of k more letters from state s (s = last r letters)
    states = list(itertools.product(range(A), repeat=r))

    def closing(s: tuple[int, ...]) -> bool:
        return all(part[s[i:]] for i in range(len(s)))

    cnt: list[dict[tuple[int, ...], int]] = [
        {s: (1 if closing(s) else 0) for s in states}
    ]
    for _ in range(K - r):
        prev = cnt[-1]
        cnt.append(
            {
                s: sum(prev[s[1:] + (a,)] for a in range(A) if ok[s + (a,)])
                for s in states
            }
        )
    rnd = random.Random(seed)
    bad: list[str] = []
    for _ in range(N):
        # first r letters: weight by completions
        starts = [(s, cnt[K - r][s]) for s in states]
        tot = sum(c for _, c in starts)
        x = rnd.randrange(tot)
        for s, c in starts:
            if x < c:
                break
            x -= c
        word = list(s)
        for k in range(K - r, 0, -1):
            s = tuple(word[-r:]) if r else ()
            opts = [(a, cnt[k - 1][s[1:] + (a,)]) for a in range(A) if ok[s + (a,)]]
            tot = sum(c for _, c in opts)
            x = rnd.randrange(tot)
            for a, c in opts:
                if x < c:
                    break
                x -= c
            word.append(a)
        spec = [alph[i] for i in word]
        cuts = full_check(spec, q)
        if cuts:
            bad.append(f"{spec} -> {cuts[:2]}")
    return N, bad


def main() -> None:
    cap_memory()
    mode, setting = sys.argv[1], sys.argv[2]
    alph = alphabet(setting)
    t0 = time.time()
    if mode == "dfs":
        Kmax = int(sys.argv[3])
        q = int(sys.argv[4]) if len(sys.argv) > 4 else 3
        counts, nodes, reach = dfs_counts(alph, Kmax, q)
        ratios = [
            f"{counts[i + 1] / counts[i]:.4f}" if counts[i] else "-"
            for i in range(len(counts) - 1)
        ]
        print(f"dfs {setting} q={q} |A|={len(alph)} counts={counts} ratios={ratios}")
        print(
            f"   nodes={nodes} reach-of-first-cuts={dict(sorted(reach.items()))} {time.time() - t0:.1f}s"
        )
    elif mode == "tm":
        Kmax, r = int(sys.argv[3]), int(sys.argv[4])
        q = int(sys.argv[5]) if len(sys.argv) > 5 else 3
        counts, _ = tm_counts(alph, Kmax, r, q)
        ratios = [
            f"{counts[i + 1] / counts[i]:.4f}" if counts[i] else "-"
            for i in range(len(counts) - 1)
        ]
        lam = spectral_radius(alph, r, q)
        print(f"tm {setting} q={q} r={r} |A|={len(alph)} counts={counts}")
        print(f"   ratios={ratios} spectral radius={lam:.6f} {time.time() - t0:.1f}s")
    elif mode == "sample":
        K, r, N, seed = (int(v) for v in sys.argv[3:7])
        q = int(sys.argv[7]) if len(sys.argv) > 7 else 3
        n, bad = sample_check(alph, K, r, N, seed, q)
        print(
            f"sample {setting} q={q} K={K} r={r}: {n} words, locality violations {len(bad)} {time.time() - t0:.1f}s"
        )
        for b in bad[:5]:
            print("   ", b)


if __name__ == "__main__":
    main()
