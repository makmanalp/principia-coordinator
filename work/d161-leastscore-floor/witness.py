"""Explicit infinite witnesses: all-prefix-critical gap sequences satisfying Spans(h, r, a, b) at EVERY i.

For a rule (h, r, a, b) the script finds a preamble P and two loop words u, v (same window before and
after, mean gap below log2 3) and then checks, with a checker written from the definitions, that every
sequence P u^m X with X in {u, v}^k (k <= KMAX, all 2^k words) is critical at every prefix and satisfies
the Spans clause at every testable i.  Paper step (in the note): since the window state repeats and each
loop gains slack, every infinite word P u^m {u, v}^N is then critical with Spans at every i.

Also: growth rate of the loop component by the Legendre formula (float), a lower bound for the family.
Run:  python3 -I witness.py
"""
from __future__ import annotations

import itertools
import json
import math
from pathlib import Path

MU = math.log2(3)
GMAX = 14


def cap(k: int) -> int:
    return (3**k).bit_length() - 1


def check(e: list[int], h: int, r: int, a: int, b: int) -> tuple[bool, str]:
    """Definition-level checker: critical at every prefix, Spans clause at every testable i."""
    date = [0]
    for g in e:
        if g < 1:
            return False, "gap"
        date.append(date[-1] + g)
    for k in range(1, len(e) + 1):
        if 2 ** date[k] > 3**k:
            return False, f"not critical at {k}"
    for i in range(len(e) - r - h):
        alt = date[i + r + h] == date[i + r] + a or date[i + r] == date[i] + b
        if not (alt and e[i + r] < e[i] + e[i + r + h]):
            return False, f"Spans fails at {i}"
    return True, "ok"


def succ(win: tuple[int, ...], h: int, r: int, a: int, b: int) -> list[int]:
    """Gaps g that may follow a full window (date-free)."""
    if not (sum(win[r:]) == a or sum(win[:r]) == b):
        return []
    return list(range(max(1, win[r] - win[0] + 1), GMAX + 1))


def reach(h: int, r: int, a: int, b: int, depth: int) -> dict[tuple[int, ...], tuple[int, tuple[int, ...]]]:
    """Exact critical transfer keeping, per window, the least date (it dominates) and one path."""
    w = r + h
    level: dict[tuple[int, ...], tuple[int, tuple[int, ...]]] = {(): (0, ())}
    for k in range(depth):
        new: dict[tuple[int, ...], tuple[int, tuple[int, ...]]] = {}
        lim = cap(k + 1)
        for win, (date, path) in level.items():
            if len(win) == w:
                gs = succ(win, h, r, a, b)
                base = win[1:]
            else:
                gs = list(range(1, GMAX + 1))
                base = win
            for g in gs:
                if date + g > lim:
                    break
                key = base + (g,)
                if key not in new or new[key][0] > date + g:
                    new[key] = (date + g, path + (g,))
        level = new
        if not level:
            break
    return level


def loops(win: tuple[int, ...], h: int, r: int, a: int, b: int, lmax: int) -> list[tuple[int, ...]]:
    """First-return loop words from window win in the date-free window graph, length <= lmax."""
    found: list[tuple[int, ...]] = []

    def dfs(cur: tuple[int, ...], word: tuple[int, ...]) -> None:
        if len(found) > 4000 or len(word) >= lmax:
            return
        for g in succ(cur, h, r, a, b):
            if g > 6:
                break
            nxt = cur[1:] + (g,)
            if nxt == win:
                found.append(word + (g,))
            else:
                dfs(nxt, word + (g,))

    dfs(win, ())
    return found


def need(word: tuple[int, ...]) -> float:
    s, worst = 0, 0.0
    for t, g in enumerate(word, 1):
        s += g
        worst = max(worst, s - MU * t)
    return worst


def component_rate(win: tuple[int, ...], h: int, r: int, a: int, b: int) -> tuple[float, float, int]:
    """Legendre rate of the forward closure of win (gaps <= 8), trimmed to nodes that can return.

    Raises RuntimeError when the closure exceeds 60000 windows (rate then not reported)."""
    nodes = {win}
    stack = [win]
    edges: dict[tuple[int, ...], list[tuple[int, tuple[int, ...]]]] = {}
    while stack:
        cur = stack.pop()
        out = []
        for g in succ(cur, h, r, a, b):
            if g > 8:
                break
            nxt = cur[1:] + (g,)
            out.append((g, nxt))
            if nxt not in nodes:
                nodes.add(nxt)
                stack.append(nxt)
                if len(nodes) > 60000:
                    raise RuntimeError("closure too large")
        edges[cur] = out
    # keep nodes that can reach win (backward closure)
    back: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
    for u, out in edges.items():
        for _g, v in out:
            back.setdefault(v, []).append(u)
    good = {win}
    stack = [win]
    while stack:
        cur = stack.pop()
        for p in back.get(cur, []):
            if p not in good:
                good.add(p)
                stack.append(p)
    idx = {n: i for i, n in enumerate(good)}
    adj = [[(g, idx[v]) for g, v in edges[n] if v in good] for n in good]

    def lam(z: float) -> float:
        zp = [z**g for g in range(GMAX + 1)]
        vec = [1.0] * len(adj)
        val = 1.0
        for _ in range(400):
            new = [sum(zp[g] * vec[j] for g, j in row) for row in adj]
            val = max(new)
            if val == 0:
                return 0.0
            vec = [x / val for x in new]
        return val

    best, bz = lam(1.0), 1.0
    lo, hi = 0.2, 1.0
    gr = (math.sqrt(5) - 1) / 2
    fn = lambda z: math.log(lam(z)) - MU * math.log(z)  # noqa: E731
    c, d = hi - gr * (hi - lo), lo + gr * (hi - lo)
    fc, fd = fn(c), fn(d)
    for _ in range(40):
        if fc < fd:
            hi, d, fd = d, c, fc
            c = hi - gr * (hi - lo)
            fc = fn(c)
        else:
            lo, c, fc = c, d, fd
            d = lo + gr * (hi - lo)
            fd = fn(d)
    z = (lo + hi) / 2
    val = math.exp(fn(z))
    if val < best:
        best, bz = val, z
    return best, bz, len(adj)


def main() -> None:
    rules = [(3, 3, 5, 5), (4, 4, 7, 7), (5, 5, 8, 8), (1, 5, 2, 8), (5, 1, 8, 2), (3, 5, 5, 8), (5, 3, 8, 5)]
    kmax = 8
    out = []
    for h, r, a, b in rules:
        level = reach(h, r, a, b, 4 * (h + r) + 20)
        if not level:
            print((h, r, a, b), "dead")
            continue
        done = False
        # try windows by increasing date (most slack first)
        for win, (date, path) in sorted(level.items(), key=lambda t: t[1][0])[:60]:
            k0 = len(path)
            slack0 = MU * k0 - date
            lw = [x for x in loops(win, h, r, a, b, 3 * (h + r) + 2) if sum(x) < MU * len(x)]
            if len(lw) < 2:
                continue
            lw.sort(key=lambda x: (need(x), len(x)))
            us = [x for x in lw if need(x) <= slack0]
            if not us:
                continue
            u = us[0]
            v = next((x for x in lw if x != u and x[: len(u)] != u and u[: len(x)] != x), None)
            if v is None:
                continue
            gain = MU * len(u) - sum(u)
            m = max(0, math.ceil((max(need(u), need(v)) - slack0) / gain) + 1)
            pre = list(path) + list(u) * m
            bad = None
            n_checked = 0
            for k in range(kmax + 1):
                for word in itertools.product((u, v), repeat=k):
                    e = pre + [g for part in word for g in part]
                    ok, why = check(e, h, r, a, b)
                    n_checked += 1
                    if not ok:
                        bad = (word, why)
                        break
                if bad:
                    break
            if bad:
                continue
            try:
                rate, z, size = component_rate(win, h, r, a, b)
            except RuntimeError:
                rate, z, size = float("nan"), float("nan"), 0
            row = {"rule": [h, r, a, b], "preamble": list(path), "m": m, "u": list(u), "v": list(v),
                   "mean_u": sum(u) / len(u), "mean_v": sum(v) / len(v), "checked": n_checked,
                   "rate": rate, "z": z, "component": size}
            out.append(row)
            print(f"rule {(h, r, a, b)}: P = {list(path)}  m = {m}\n   u = {list(u)} (mean {sum(u)/len(u):.4f})"
                  f"\n   v = {list(v)} (mean {sum(v)/len(v):.4f})\n   {n_checked} words P u^m {{u,v}}^k, k <= {kmax}:"
                  f" all critical with Spans at every i\n   component of {size} windows, rate {rate:.4f} per odd visit"
                  f" (z = {z:.3f}); all critical: 2.8395", flush=True)
            done = True
            break
        if not done:
            print((h, r, a, b), "no two-loop witness found in the searched range")
    Path(__file__).with_name("out").joinpath("witness.json").write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
