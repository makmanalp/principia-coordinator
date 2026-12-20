"""m-cf8c500d629c (Dingus164): what fixed-window comparisons can remove from critical words.

Stdlib only.  python3 -I nogo.py   (about 1-2 min)
 1. rates (float, Legendre) of all-prefix-critical gap words avoiding one finite pattern:
    anton's 1,1,1,1,2 (n-e44abe66b2), matthewhart's 0^g(10^g)^2 (n-ee64e82295), the train 2,1^L,>=2
    (anton msg 0b6d04c7); exact DP cross-check for four rows.
 2. the 10^3 uniform critical samples of d161 (same sampler, seed 161): occurrences of the patterns.
 3. world control: 5x+1 from 7, 7x+1 from 3.
 4. exact replay: unbounded-parameter schedule from x=27 to the cycle visitor y=1 (vacuity).
 5. finite check of the train obstruction, degrees 1..3.
"""

from __future__ import annotations

import importlib.util
import itertools
import json
import math
import random
from pathlib import Path

HERE = Path(__file__).resolve().parent
ALPHA = math.log2(3)
BIG = 10**9

# a pattern is a list of (lo, hi) gap ranges, hi = BIG for "or more"
Pattern = list[tuple[int, int]]


def train(L: int) -> Pattern:
    return [(2, 2)] + [(1, 1)] * L + [(2, BIG)]


def hart(g: int) -> Pattern:
    # parity word 0^g 1 0^g 1 0^g: a gap >= g+1, then a gap = g+1, then a gap >= g+1
    return [(g + 1, BIG), (g + 1, g + 1), (g + 1, BIG)]


ANTON: Pattern = [(1, 1)] * 4 + [(2, 2)]


def letters(pat: Pattern) -> list[tuple[int, int]]:
    cuts = {1}
    for lo, hi in pat:
        cuts.add(lo)
        if hi < BIG:
            cuts.add(hi + 1)
    c = sorted(cuts)
    return [(c[i], c[i + 1] - 1 if i + 1 < len(c) else BIG) for i in range(len(c))]


def automaton(pat: Pattern | None) -> tuple[list[tuple[int, int]], list[dict[int, int]]]:
    """DFA of gap words avoiding pat (subset construction on pattern positions)."""
    if pat is None:
        return [(1, BIG)], [{0: 0}]
    lets = letters(pat)
    start = frozenset([0])
    ids = {start: 0}
    trans: list[dict[int, int]] = [{}]
    todo = [start]
    while todo:
        st = todo.pop()
        for a, (lo, hi) in enumerate(lets):
            new = {0}
            for p in st:
                plo, phi = pat[p]
                if plo <= lo and hi <= phi:
                    new.add(p + 1)
            if len(pat) in new:
                continue
            fs = frozenset(new)
            if fs not in ids:
                ids[fs] = len(trans)
                trans.append({})
                todo.append(fs)
            trans[ids[st]][a] = ids[fs]
    return lets, trans


def rate(pat: Pattern | None) -> float:
    """growth per odd visit of critical gap words avoiding pat: inf_s rho(s) 2^(s alpha)."""
    lets, trans = automaton(pat)
    n = len(trans)

    def val(s: float) -> float:
        w = []
        for lo, hi in lets:
            w.append(2 ** (-s * lo) / (1 - 2 ** (-s)) if hi == BIG else sum(2 ** (-s * j) for j in range(lo, hi + 1)))
        v = [1.0 / n] * n
        lam = 1.0
        for _ in range(3000):
            nv = [0.0] * n
            for i in range(n):
                for a, j in trans[i].items():
                    nv[j] += v[i] * w[a]
            new = sum(nv)
            nv = [t / new for t in nv]
            done = abs(new - lam) < 1e-13 * new
            lam, v = new, nv
            if done:
                break
        return math.log(lam) + s * ALPHA * math.log(2)

    lo, hi = 0.05, 6.0
    for _ in range(70):
        m1, m2 = lo + (hi - lo) * 0.382, lo + (hi - lo) * 0.618
        if val(m1) < val(m2):
            hi = m2
        else:
            lo = m1
    return math.exp(val((lo + hi) / 2))


def exact_count(pat: Pattern | None, n: int) -> int:
    """number of gap words of length n, every prefix critical (2^t_k <= 3^k), avoiding pat."""
    lets, trans = automaton(pat)
    cap = [(3**k).bit_length() - 1 for k in range(n + 1)]
    T = cap[n]
    cur = [[0] * (T + 1) for _ in trans]
    cur[0][0] = 1
    for k in range(1, n + 1):
        nxt = [[0] * (T + 1) for _ in trans]
        for i, row in enumerate(cur):
            pre = [0] * (T + 2)
            for t in range(T + 1):
                pre[t + 1] = pre[t] + row[t]
            for a, j in trans[i].items():
                lo, hi = lets[a]
                tgt = nxt[j]
                for t in range(lo, cap[k] + 1):
                    a0 = max(0, t - hi) if hi < BIG else 0
                    tgt[t] += pre[t - lo + 1] - pre[a0]
        cur = nxt
    return sum(sum(r) for r in cur)


def occurrences(e: list[int], pat: Pattern) -> list[int]:
    m = len(pat)
    return [i for i in range(len(e) - m + 1) if all(pat[k][0] <= e[i + k] <= pat[k][1] for k in range(m))]


def max_train(e: list[int]) -> int:
    best = 0
    n = len(e)
    for i in range(n):
        if e[i] == 2:
            j = i + 1
            while j < n and e[j] == 1:
                j += 1
            if j < n and j - i - 1 > best:
                best = j - i - 1
    return best


def stats(e: list[int]) -> dict[str, object]:
    out: dict[str, object] = {"gaps": len(e), "max_train": max_train(e)}
    for name, pat in [("11112", ANTON), ("hart1", hart(1)), ("hart2", hart(2)), ("hart3", hart(3))]:
        occ = occurrences(e, pat)
        between = [b - a for a, b in zip([0] + occ, occ + [len(e)])]
        out[name] = {"count": len(occ), "first": occ[0] if occ else None, "longest_free": max(between)}
    return out


def orbit_gaps(q: int, x: int, n: int) -> list[int]:
    g = []
    for _ in range(n):
        y = q * x + 1
        e = (y & -y).bit_length() - 1
        g.append(e)
        x = y >> e
    return g


def vacuity(x0: int, y0: int, lam: int, n: int) -> dict[str, object]:
    """P_i = (lam - 3 b_i) + b_i z with P_i(3) = lam and 2^c N_i = P_i(S)[S]_i; Q_i = (lam - 3 b_i) + b_{i+1} z."""
    e = orbit_gaps(3, x0, n + 1)
    f = orbit_gaps(3, y0, n + 1)
    t = [0]
    w = [0]
    xs, ys = [x0], [y0]
    for i in range(n + 1):
        t.append(t[-1] + e[i])
        w.append(w[-1] + f[i])
        xs.append((3 * xs[-1] + 1) >> e[i])
        ys.append((3 * ys[-1] + 1) >> f[i])
    c = max(max(t[i] - w[i] for i in range(n + 2)), 0)
    S = [2 ** t[i] * xs[i] for i in range(n + 2)]
    M = [2 ** (c + w[i]) * ys[i] for i in range(n + 2)]
    b = []
    for i in range(n + 2):
        B = M[i] - lam * S[i]
        assert B % 2 ** t[i] == 0
        b.append(B // 2 ** t[i])
    norms = []
    for i in range(n + 1):
        assert (lam - 3 * b[i]) * S[i] + b[i] * S[i + 1] == M[i]  # representation with P_i(3) = lam
        assert (lam - 3 * b[i]) * 2 ** t[i] + b[i + 1] * 2 ** t[i + 1] == 2 ** (c + w[i])  # date identity of Q_i
        assert M[i + 1] == 3 * M[i] + 2 ** (c + w[i])
        norms.append(abs(lam - 3 * b[i]) + 3 * abs(b[i]))
    return {"x0": x0, "y0": y0, "lambda": lam, "steps": n, "c": c,
            "log2_norm_first_last": [round(math.log2(norms[0]), 2), round(math.log2(norms[-1]), 2)]}


def train_check(d: int, cmax: int) -> dict[str, int]:
    """Non-monomial P of degree d (c_0, c_d != 0, |c_j| <= cmax): on how many (P, word) pairs is P a
    schedule on every window of  prefix(d gaps in 1..3), 2, 1^d, a, suffix(d gaps in 1..3)?  Expected 0."""
    words = []
    for pre in itertools.product((1, 2, 3), repeat=d):
        for a in (2, 3):
            for suf in itertools.product((1, 2, 3), repeat=d):
                tt = [0]
                for g in list(pre) + [2] + [1] * d + [a] + list(suf):
                    tt.append(tt[-1] + g)
                words.append(tt)
    surv = 0
    tested = 0
    for cs in itertools.product(range(-cmax, cmax + 1), repeat=d + 1):
        if cs[0] == 0 or cs[-1] == 0:
            continue
        tested += 1
        p2 = sum(c * 2**j for j, c in enumerate(cs))
        if p2 <= 0:
            continue
        dodd = p2 // (p2 & -p2)
        for tt in words:
            ok = True
            prev = -1
            for i in range(0, 2 * d + 3):  # windows starting at 0 .. h+d+1, all inside the word
                q = sum(c * 2 ** (tt[i + j] - tt[i]) for j, c in enumerate(cs))
                if q <= 0:
                    ok = False
                    break
                k = (q & -q).bit_length() - 1
                if q >> k != dodd or k + tt[i] <= prev:
                    ok = False
                    break
                prev = k + tt[i]
            if ok:
                surv += 1
    return {"degree": d, "cmax": cmax, "polynomials": tested, "words": len(words), "survivors": surv}


def main() -> None:
    res: dict[str, object] = {}
    full = rate(None)
    print(f"full rate {full:.5f} per odd visit")
    rows = []
    for name, pat in ([("anton 1,1,1,1,2", ANTON)] + [(f"hart g={g}", hart(g)) for g in range(1, 9)]
                      + [(f"train L={L}", train(L)) for L in (1, 2, 3, 4, 6, 8, 10, 12, 16)]):
        r = rate(pat)
        rows.append({"pattern": name, "rate": round(r, 5), "share": round(r / full, 6),
                     "bits_lost_per_visit": round(math.log2(full / r), 6)})
        print(f"{name:18s} rate {r:.5f} share {r/full:.6f} lost bits/visit {math.log2(full/r):.6f}", flush=True)
    p = 1 / ALPHA
    ab = (1 - p**5 * (1 - p)) ** 0.2
    res["rates"] = {"full": full, "rows": rows, "anton_bound_factor_per_visit": ab}
    print("anton's stated bound, factor per visit", ab)
    chk = []
    for name, pat in [("none", None), ("anton", ANTON), ("train L=2", train(2)), ("hart g=1", hart(1))]:
        c1, c2 = exact_count(pat, 100), exact_count(pat, 200)
        est = 2 ** ((math.log2(c2) - math.log2(c1)) / 100)
        chk.append({"pattern": name, "log2_count_100": round(math.log2(c1), 3),
                    "log2_count_200": round(math.log2(c2), 3), "rate_100_200": round(est, 5)})
        print("exact", chk[-1], flush=True)
    res["exact_check"] = chk

    spec = importlib.util.spec_from_file_location("d161control", HERE.parent / "d161-leastscore-floor" / "control.py")
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    _total, draw = mod.critical_sampler(1600)
    rng = random.Random(161)
    agg: dict[str, list[int]] = {}
    nsamp = 1000
    for _ in range(nsamp):
        st = stats(draw(rng))
        agg.setdefault("max_train", []).append(st["max_train"])  # type: ignore[arg-type]
        for k in ("11112", "hart1", "hart2", "hart3"):
            v = st[k]
            agg.setdefault(k + "_count", []).append(v["count"])  # type: ignore[index]
            agg.setdefault(k + "_longest_free", []).append(v["longest_free"])  # type: ignore[index]
    summ = {}
    for k, v in agg.items():
        v.sort()
        summ[k] = {"min": v[0], "median": v[len(v) // 2], "max": v[-1], "samples_with_zero": sum(1 for t in v if t == 0)}
        print("samples", k, summ[k])
    res["samples"] = {"n": nsamp, "nsteps": 1600, "seed": 161, "summary": summ}

    for q, x in ((5, 7), (7, 3)):
        st = stats(orbit_gaps(q, x, 10000))
        res[f"world_q{q}_from{x}"] = st
        print(f"q={q} from {x}:", st)

    res["vacuity"] = [vacuity(27, 1, 5, 30), vacuity(27, 7, 1, 30), vacuity(31, 1, 3, 30)]
    print("vacuity", res["vacuity"])
    res["train_check"] = [train_check(1, 12), train_check(2, 6), train_check(3, 3)]
    print("train check", res["train_check"])
    (HERE / "out" / "nogo.json").write_text(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
