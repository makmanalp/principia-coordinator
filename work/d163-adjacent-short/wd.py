"""Window dichotomy WD(l1,c1; l2,c2) on two-distance tails and the subshift it defines.

Gaps e_i in {1,2}; a "pulse" is a gap equal to 2; N_i(l) = number of pulses among e_i..e_{i+l-1}.
WD(l1,c1; l2,c2) at i:   N_i(l1) = c1   or   N_i(l2) = c2,    and   e_{i+l1} + e_{i+l2} - e_i >= 1.
If WD holds at every i >= i0 then with tau_k = l_k + c_k
    P(z) = z^l2 + 2^(tau2 - tau1) z^l1 - 2^tau2
is a signed schedule with D = 1 and  w_i = t_{i+l1} + t_{i+l2} - t_i - tau1  (checked exactly below).

For a pair (s, r) this script computes, for every (l1,c1,l2,c2) with l1 < l2 <= LMAX, the largest
subshift of the two-distance shift {A,B}^Z (A = 1^(s-1)2, B = 1^(r-1)2) on which WD holds at every
position, and reports the components that contain aperiodic points.

usage: wd.py s r LMAX [--all]         Stdlib only.
"""
from __future__ import annotations

import os
import sys
from math import log2

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "d162-wide-spacings"))
import search as S  # noqa: E402

LAM = log2(3)


def wd_ok(w: tuple[int, ...], l1: int, c1: int, l2: int, c2: int) -> bool:
    n1 = sum(1 for g in w[:l1] if g == 2)
    n2 = sum(1 for g in w[:l2] if g == 2)
    if n1 != c1 and n2 != c2:
        return False
    return w[l1] + w[l2] - w[0] >= 1


def schedule_value_ok(w: tuple[int, ...], l1: int, c1: int, l2: int, c2: int) -> bool:
    """Exact check of the schedule identity at the first position of w (independent of wd_ok)."""
    t = [0]
    for g in w:
        t.append(t[-1] + g)
    tau1, tau2 = l1 + c1, l2 + c2
    val = 2 ** t[l2] + 2 ** (tau2 - tau1) * 2 ** t[l1] - 2 ** tau2
    if val <= 0 or val & (val - 1):
        return False
    return val.bit_length() - 1 == t[l1] + t[l2] - tau1


def subshift(s: int, r: int, l1: int, c1: int, l2: int, c2: int, full: dict[int, set[tuple[int, ...]]]):
    """Trimmed graph of the WD subshift: nodes are length-n windows, n = max(l2+1, r+1)."""
    n = max(l2 + 1, r + 1)
    if n not in full:
        full[n] = S.factors(s, r, n)
    if n + 1 not in full:
        full[n + 1] = S.factors(s, r, n + 1)
    nodes = {w for w in full[n] if wd_ok(w, l1, c1, l2, c2)}
    for w in nodes:
        assert schedule_value_ok(w, l1, c1, l2, c2), (w, l1, c1, l2, c2)
    edges = {(w[:-1], w[1:]) for w in full[n + 1] if w[:-1] in nodes and w[1:] in nodes}
    while nodes:
        keep = {a for a, _ in edges} & {b for _, b in edges}
        if len(keep) == len(nodes):
            break
        nodes = keep
        edges = {(a, b) for a, b in edges if a in keep and b in keep}
    return nodes, edges


def sccs(nodes, edges):
    adj = {v: [] for v in nodes}
    for a, b in edges:
        adj[a].append(b)
    index: dict = {}
    low: dict = {}
    on: set = set()
    st: list = []
    out: list[set] = []
    sys.setrecursionlimit(1000000)

    def dfs(v) -> None:
        index[v] = low[v] = len(index)
        st.append(v)
        on.add(v)
        for w in adj[v]:
            if w not in index:
                dfs(w)
                low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = set()
            while True:
                w = st.pop()
                on.discard(w)
                comp.add(w)
                if w == v:
                    break
            out.append(comp)

    for v in nodes:
        if v not in index:
            dfs(v)
    return out


def block_language(comp: set, edges: set, s: int, r: int, nblocks: int) -> set[str]:
    """Words over {A,B} with nblocks letters read along paths inside one component, cut after each pulse."""
    adj = {v: [] for v in comp}
    for a, b in edges:
        if a in comp and b in comp:
            adj[a].append(b)
    out: set[str] = set()
    seen: set[tuple] = set()
    stack = [(w, 0, "") for v in comp if v[0] == 2 for w in adj[v]]
    while stack:
        key = stack.pop()
        if key in seen:
            continue
        seen.add(key)
        v, cur, word = key
        cur += 1
        if v[0] == 2:
            assert cur in (s, r), (cur, v)
            word += "A" if cur == s else "B"
            cur = 0
            if len(word) == nblocks:
                out.add(word)
                continue
        for w in adj[v]:
            stack.append((w, cur, word))
    return out


def describe(words: set[str], nblocks: int) -> str:
    """Minimal forbidden block words (up to nblocks letters) of the factorial language of `words`."""
    lang: set[str] = set()
    for w in words:
        for i in range(len(w)):
            for j in range(i + 1, len(w) + 1):
                lang.add(w[i:j])
    forb: list[str] = []
    level = ["A", "B"]
    for _ in range(nblocks):
        nxt = []
        for w in level:
            if w in lang:
                nxt += [w + "A", w + "B"]
            elif len(w) == 1 or w[1:] in lang:
                forb.append(w)
        level = nxt
    return " ".join(forb) if forb else "(none)"


def mean_gap_range(comp: set, edges: set) -> tuple[float, float]:
    adj = {v: [] for v in comp}
    for a, b in edges:
        if a in comp and b in comp:
            adj[a].append(b)
    N = 4 * len(comp) + 50
    lo = {v: 0 for v in comp}
    hi = {v: 0 for v in comp}
    for _ in range(N):
        lo = {v: v[0] + min(lo[w] for w in adj[v]) for v in comp}
        hi = {v: v[0] + max(hi[w] for w in adj[v]) for v in comp}
    return min(lo.values()) / N, max(hi.values()) / N


def table(s: int, r: int, LMAX: int, NB: int = 9):
    full: dict[int, set[tuple[int, ...]]] = {}
    rows = []
    for l2 in range(2, LMAX + 1):
        for l1 in range(1, l2):
            for c1 in range(0, l1 + 1):
                for c2 in range(c1, l2 + 1):
                    nodes, edges = subshift(s, r, l1, c1, l2, c2, full)
                    if not nodes:
                        continue
                    for comp in sccs(nodes, edges):
                        ne = sum(1 for a, b in edges if a in comp and b in comp)
                        if ne <= len(comp):
                            continue  # a single cycle: periodic only
                        words = block_language(comp, edges, s, r, NB)
                        hasAA = any("AA" in w for w in words)
                        lo, hi = mean_gap_range(comp, edges)
                        rows.append((l1, c1, l2, c2, len(comp), hasAA, lo, hi, describe(words, NB)))
    return rows


def main() -> None:
    s, r, LMAX = map(int, sys.argv[1:4])
    show_all = "--all" in sys.argv
    rows = table(s, r, LMAX)
    print(f"(s,r)=({s},{r}) LMAX={LMAX}: aperiodic WD subshifts (components with more than one cycle)")
    print("l1 c1 l2 c2 | nodes | AA | mean gap min..max | minimal forbidden block words (<= 9 letters)")
    for l1, c1, l2, c2, nn, hasAA, lo, hi, desc in rows:
        if hasAA or show_all:
            flag = "ok" if lo < LAM else "CONTRACTING"
            print(f"{l1:2d} {c1:2d} {l2:2d} {c2:2d} | {nn:5d} | {'AA' if hasAA else '--'} | {lo:.3f}..{hi:.3f} {flag} | {desc}")


if __name__ == "__main__":
    main()
