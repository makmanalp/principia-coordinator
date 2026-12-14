"""Bounded hop generator for the ternary forest: all helpers x with T^k x = a given label, in one catalogue class, with a
given clock k and odd count o, found by a meet in the middle on the parity word (exact; adapted from the idea of
work/thread-ticket/mitm.py, Pandoro67).

For a label (j, c) with A0 = 3^j U0 + c and a class (g, y = 2^a 3^b, start), a word with odd positions p_0 < ... < p_(o-1)
gives e = sum 3^(o-1-i) 2^(p_i); the helper has a non-empty 3-adic domain iff
        e == 2^k A0 - 3^o G   (mod 3^M),   M = min(j + u, o + B),   B = max(b, 2),  G = g mod 3^b (and 1 mod 9),
(the cancellation of xw is exact, see ternary.py), and its first a' = max(a, 8) parities are those of x mod 2^a'.
Free positions in [a', k) are split at h: the low part (2^L subsets, a table keyed by the 3-adic residue) and the high
part (a DFS in which every next digit of the residue forces the parity of the next position, from the largest down).
Every candidate word is turned into a Hop and its domain re-derived by `ternary.derive`; nothing is trusted from here.
"""
from __future__ import annotations

import time
from fractions import Fraction as Fr
from itertools import combinations
from math import gcd

from . import ternary as TN


def _prefix(cls):
    g, y, st = cls
    a, b = TN.v2(y), TN.v3(y)
    ap = max(a, 8)
    # x mod 2^ap with x = g mod 2^a and x = 2098 mod 256
    x = None
    for z in range(1 << (ap - a)):
        cand = g % (1 << a) + (z << a)
        if (cand - 2098) % 256 == 0:
            x = cand
            break
    if x is None:
        return None
    pre, v = [], x
    for i in range(ap):
        if v & 1:
            pre.append(i)
            v = (3 * v + 1) // 2
        else:
            v //= 2
    return ap, pre, x


def word_residue(k, odd):
    """the residue xw in [0, 2^k) whose parity word has exactly the odd positions `odd`."""
    s = set(odd)
    y = 0
    for i in range(k - 1, -1, -1):
        m = 1 << (k - i)
        if i in s:
            y = (2 * y - 1) * pow(3, -1, m) % m
        else:
            y = 2 * y % m
    return y


def gen_cell(line, label, cls, k, o, emax=9, maxnodes=2_000_000, L=None, stats=None, upper=False):
    """list of Hop (derived, domain non-empty, e_dom <= emax) for the cell (label, cls, k, o); stats collects counters.
    upper=False: label = T^k(x); upper=True: label = T^k(9x - 1) (then the enumerated word is that of y = 9x - 1,
    y = 9G - 1 mod 3^(B+2), o = odd steps of y)."""
    st = stats if stats is not None else {}
    st.setdefault("nodes", 0)
    st.setdefault("cands", 0)
    pf = _prefix(cls)
    if pf is None:
        return []
    ap, pre, xpre = pf
    if upper:                                   # parities of y = 9x - 1 on its first ap steps
        pre, v = [], (9 * xpre - 1) % (1 << ap)
        for i in range(ap):
            if v & 1:
                pre.append(i)
                v = (3 * v + 1) // 2
            else:
                v //= 2
    op = len(pre)
    j, c = label
    g, y, start = cls
    b = TN.v3(y)
    B = max(b, 2)
    if b >= 2:
        if (g - 1) % 9:
            return []
        G = g % 3 ** b
    else:
        if b == 1 and (g - 1) % 3:
            return []
        G = 1
    if upper:
        B += 2
        G = (9 * G - 1) % 3 ** B
    if k < ap or o < op:
        return []
    sig = j + line.u - o
    if B - sig > emax:
        return []
    M = min(j + line.u, o + B)
    A0 = Fr(3) ** j * line.U0 + c
    Rq = Fr(2) ** k * A0 - 3 ** o * G
    if Rq.denominator != 1:
        return []
    R = int(Rq)
    nfree = o - op
    span = k - ap
    if nfree < 0 or nfree > span:
        return []
    if M <= 0:
        M = 0
    if L is None:
        L = max(0, min(span, int(0.6 * span)))
        L = min(L, 14)
    h = ap + L
    gmax = min(L, nfree)
    # low table: g -> key -> [mask]
    tab = [dict() for _ in range(gmax + 1)]
    for gg in range(gmax + 1):
        mod = 3 ** max(0, M - (nfree - gg))   # M - fh, fh = nfree - gg (free high odds)
        Lpre = 0
        for p in pre:
            Lpre = 3 * Lpre + (1 << p)
        d = tab[gg]
        for comb in combinations(range(L), gg):
            v = Lpre
            for q in comb:
                v = 3 * v + (1 << (ap + q))
            key = v % mod if mod > 1 else 0
            d.setdefault(key, []).append(comb)
    out = []

    def finish(low_comb, high):
        st["cands"] += 1
        odd = list(pre) + [ap + q for q in low_comb] + sorted(high)
        xw = word_residue(k, odd)
        if upper:
            xw = (xw + 1) * pow(9, -1, 1 << k) % (1 << k)
            aw, _ = TN.fwd(xw, k)
            bw, o2 = TN.fwd(9 * xw - 1, k)
            d = o2 + 2 - TN.fwd(xw, k)[1]
            lo = (j - d, aw + (c - bw) / Fr(3) ** d)
        else:
            lo = (j, c)
        h_ = TN.Hop("J", "gen", k, xw, lo, cls)
        TN.derive(line, h_)
        if h_.dom is not None and h_.dom[0] <= emax and (not upper or h_.up == (j, c)):
            out.append(h_)

    def dfs(Rr, depth, hi, high):
        st["nodes"] += 1
        if st["nodes"] > maxnodes:
            return
        g_need = nfree - depth
        if 0 <= g_need <= gmax:
            mod = 3 ** max(0, M - depth)
            key = Rr % mod if mod > 1 else 0
            for comb in tab[g_need].get(key, ()):
                finish(comb, high)
        if depth >= nfree:
            return
        if depth < M:
            r3 = Rr % 3
            if r3 == 0:
                return
            par = 0 if r3 == 1 else 1           # 2^q = 1 (mod 3) iff q even
            q = hi if hi % 2 == par else hi - 1
            while q >= h:
                high.append(q)
                dfs((Rr - (1 << q)) // 3, depth + 1, q - 1, high)
                high.pop()
                q -= 2
        else:
            for q in range(hi, h - 1, -1):
                high.append(q)
                dfs(Rr, depth + 1, q - 1, high)
                high.pop()

    dfs(R % 3 ** M if M else 0, 0, k - 1, [])
    st["truncated"] = st["nodes"] > maxnodes
    return out


def classes_of(catalogue=None):
    """catalogue classes usable by the Interior price (2098 mod 2304 compatible), as (g, y, start)."""
    from .pools import load_catalogue
    out = []
    for (x, y, st), rec in load_catalogue(catalogue).items():
        if rec.startswith("I:") and (x - 2098) % gcd(y, 2304) == 0:
            out.append((x, y, st))
    return sorted(out, key=lambda c: (TN.v2(c[1]) + 2 * TN.v3(c[1]), c[0]))


def scan_label(line, label, classes, krange, upper=False, emax=9, maxnodes=200000, budget_s=None, stats=None, L=None):
    """all cells (class, k, o) of one label in a bounded window; yields hops.  o runs over the values whose domain exponent
    B - sigma stays <= emax (and >= the prefix odd count).  Stops at `budget_s` seconds (stats['cells'] counts finished
    cells, stats['done'] says whether the window was finished)."""
    st = stats if stats is not None else {}
    st.update(cells=0, nodes=0, cands=0, done=False)
    t0 = time.time()
    j = label[0]
    for cls in classes:
        pf = _prefix(cls)
        if pf is None:
            continue
        b = TN.v3(cls[1])
        B = max(b, 2) + (2 if upper else 0)
        omax = j + line.u + emax - B
        for k in range(krange[0], krange[1] + 1):
            for o in range(max(1, 0), omax + 1):
                if o > k:
                    break
                if budget_s is not None and time.time() - t0 > budget_s:
                    return
                sub = {}
                for h in gen_cell(line, label, cls, k, o, emax, maxnodes, L=L, stats=sub, upper=upper):
                    yield h
                st["cells"] += 1
                st["nodes"] += sub.get("nodes", 0)
                st["cands"] += sub.get("cands", 0)
    st["done"] = True
