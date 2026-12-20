"""Test driver for n-936ef52c93.  Usage: python3 -I run_tests.py <section> [args]
sections: exh R | rand rmin rmax n seed | ctl22 R | ctl3 R | cor R J | first2 R | half X | q5 R | orbit5 L | windows
Computed, stdlib; nothing Lean-checked."""

from __future__ import annotations

import math
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from uc import check_word, realize, tree, v2  # noqa: E402

L3 = math.log2(3)


def gen(r: int, alphabet: tuple[int, ...], ok):
    """All words of length r over alphabet whose every adjacent pair passes ok(a, b)."""
    def rec(w):
        if len(w) == r:
            yield list(w)
            return
        for a in alphabet:
            if not w or ok(w[-1], a):
                w.append(a)
                yield from rec(w)
                w.pop()
    yield from rec([])


def no22(a, b):
    return not (a == 2 and b == 2)


def exh(R: int) -> None:
    rng = random.Random(20261220)
    tot = 0
    for r in range(1, R + 1):
        n = bad = 0
        margin = Counter()
        for w in gen(r, (1, 2), no22):
            c = check_word(w, rng, slack=2)
            n += 1
            if c["rivals"]:
                bad += 1
                if bad <= 3:
                    print("RIVAL", w, c["rivals"][:3], flush=True)
            others = [F - c["E"] for F, y, _ in c["starts"] if y != c["X"][0]]
            margin[min(others) if others else ">2"] += 1
        tot += n
        print(f"r={r} words={n} rivals={bad} next-cheapest(F-E): {dict(margin)}", flush=True)
    print("total words", tot)


def rand(rmin: int, rmax: int, n: int, seed: int) -> None:
    rng = random.Random(seed)
    bad = 0
    cnt = 0
    for _ in range(n):
        r = rng.randint(rmin, rmax)
        w = [rng.choice((1, 2))]
        while len(w) < r:
            w.append(1 if w[-1] == 2 else rng.choice((1, 2)))
        c1 = check_word(w, rng, slack=2)
        c2 = check_word(w, rng, slack=2)  # independent lift: same f-word set (window lemma)
        s1 = sorted(fw for _, _, fw in c1["starts"])
        s2 = sorted(fw for _, _, fw in c2["starts"])
        assert s1 == s2, ("lift dependence", w)
        cnt += 1
        if c1["rivals"]:
            bad += 1
            print("RIVAL", w, c1["rivals"][:2])
    print(f"random no-22 words r in [{rmin},{rmax}]: {cnt} words x 2 lifts, rivals={bad}, f-word sets lift-independent")


def ctl(R: int, alphabet: tuple[int, ...], pred, name: str) -> None:
    rng = random.Random(7)
    for r in range(1, R + 1):
        n = bad = 0
        first = None
        for w in gen(r, alphabet, lambda a, b: True):
            if not pred(w):
                continue
            c = check_word(w, rng)
            n += 1
            if c["rivals"]:
                bad += 1
                if first is None:
                    F, y, fw = c["rivals"][0]
                    first = (w, c["X"][0], c["E"], y, F, list(fw), c["X"][-1])
        print(f"{name} r={r}: words={n} with rival F<=E: {bad}" + (f"  first: word={first[0]} X0={first[1]} E={first[2]} Y0={first[3]} F={first[4]} f={first[5]} N={first[6]}" if first else ""), flush=True)


def cor(R: int, J: int, first: int) -> None:
    """Companions of X_r at depths s<=r and r+j: anything with price 2^F/3^s <= 2^E/3^r other than X_0?"""
    rng = random.Random(11)
    for r in range(2, R + 1):
        n = viol_le = 0
        more = Counter()
        wit = None
        for w in gen(r, (1, 2), no22):
            if w[0] != first:
                continue
            X = realize(w, rng)
            E = sum(w)
            n += 1
            for s in range(1, r + 1):
                # F with 2^F 3^r <= 2^E 3^s  <=>  F <= E - (r-s) log2 3
                b = math.floor(E - (r - s) * L3 + 1e-12)
                for y, F, fw in tree(X[-1], s, b):
                    if y != X[0] and (F << 0) + 0 == F and 2**F * 3**r <= 2**E * 3**s:
                        viol_le += 1
                        if wit is None:
                            wit = (w, X[0], E, s, y, F, list(fw))
            for j in range(1, J + 1):
                b = math.floor(E + j * L3 - 1e-12)
                hits = [(F, y) for y, F, fw in tree(X[-1], r + j, b) if 2**F * 3**r < 2**E * 3**(r + j)]
                if hits:
                    more[j] += 1
                    break
        print(f"first gap {first} r={r}: words={n} companions at depth<=r with price<=X0's: {viol_le}"
              + (f" first {wit}" if wit else "") + f" | words with a strictly cheaper start at depth r+j (j<= {J}), by least j: {dict(sorted(more.items()))}", flush=True)


def half(Xmax: int) -> None:
    """n-d0eb3de8c7 control.  For odd x < Xmax and y = (x-1)/2 (stripped to odd y' with a halvings): first common odd value m
    of the two odd orbits; x needs r odd steps and E halvings, y' needs s odd steps and F halvings.  Equal count (s = r) and
    cheaper (F + a < E, or tie F + a = E) is a rival at depth r against x; the theorem forces x's word to m to contain 22
    (or a gap >= 3).  Classify those words."""
    byclass = Counter()
    ties = Counter()
    ex = []
    found = 0
    for x in range(3, Xmax, 2):
        seen = {}
        z, E, i = x, 0, 0
        gaps = []
        while True:
            seen[z] = (i, E)
            if z == 1:
                break
            t = 3 * z + 1
            e = v2(t)
            z, E, i = t >> e, E + e, i + 1
            gaps.append(e)
        y = (x - 1) // 2
        a = v2(y)
        w = y >> a
        F = s = 0
        while w not in seen:
            t = 3 * w + 1
            e = v2(t)
            w, F, s = t >> e, F + e, s + 1
        r, Em = seen[w]
        if s != r or F + a > Em:
            continue
        g = gaps[:r]
        has22 = any(p == 2 and q == 2 for p, q in zip(g, g[1:]))
        has3 = bool(g) and max(g) >= 3
        cls = ("22" if has22 else "") + ("+3" if has3 else "") or "binary-no22"
        if F + a == Em:
            ties[cls] += 1
            continue
        found += 1
        byclass[cls] += 1
        if len(ex) < 3:
            ex.append((x, r, Em, F + a, "".join(map(str, g))))
    print(f"x<{Xmax}: equal-count strictly cheaper (x-1)/2: {found}, classes {dict(byclass)}; ties classes {dict(ties)}; examples (x,r,E,F,word) {ex}")


def q5(R: int) -> None:
    rng = random.Random(5)
    for r in range(1, R + 1):
        n = bad = 0
        first = None
        for w in gen(r, (1, 2), no22):
            c = check_word(w, rng, q=5)
            n += 1
            if c["rivals"]:
                bad += 1
                if first is None:
                    F, y, fw = c["rivals"][0]
                    first = (w, c["X"][0], y, F, list(fw), c["X"][-1])
        print(f"5x+1 no-22 r={r}: words={n} with rival F<=E: {bad}" + (f" first {first}" if first else ""), flush=True)


def orbit5(L: int) -> None:
    """5x+1 orbit of 7: every window [t,s) of its odd path with gaps in {1,2}, no 22: unique cheapest at depth s-t?"""
    x = 7
    X, e = [x], []
    for _ in range(L):
        t = 5 * X[-1] + 1
        k = v2(t)
        e.append(k)
        X.append(t >> k)
    n = bad = 0
    wit = None
    for t in range(L):
        for s in range(t + 1, min(L, t + 30) + 1):
            w = e[t:s]
            if max(w) > 2 or any(p == 2 and q == 2 for p, q in zip(w, w[1:])):
                break
            E = sum(w)
            T = tree(X[s], s - t, E, q=5)
            n += 1
            riv = [(F, y) for y, F, _ in T if y != X[t]]
            if riv:
                bad += 1
                if wit is None:
                    wit = (t, s, w, X[t], riv[:2])
    print(f"5x+1 orbit of 7, {L} odd steps, gaps {e[:30]}...: binary no-22 windows tested {n}, with rival {bad}" + (f" first {wit}" if wit else ""))


def windows() -> None:
    LET = {0: (1, 0), 1: (1, 0), 2: (2, 0), 3: (2, 0), 4: (2, 2), 5: (3, 2), 6: (2, -6), 7: (2, 6), 8: (2, -6),
           9: (2, 14), 10: (3, -4), 11: (3, 14)}  # letter -> (d, q), table of n-1c99f3c9e2
    base = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "m-04a94865efa2")
    for fn in ("scan_m1_L40_H6.txt", "scan_m2_L40_H6.txt"):
        for line in open(os.path.join(base, fn)):
            if "top price" not in line:
                continue
            head, lets = line.rsplit(":", 1)
            w = [int(c) for c in lets.strip().split(",")]
            d = [LET[c][0] for c in w]
            impure = sorted({c for c in w if LET[c][1] != 0})
            has22 = any(p == 2 and q == 2 for p, q in zip(d, d[1:]))
            print(f"{fn[:7]} {head.strip()[:22]:22s} impure letters {impure} d>=3: {max(d) >= 3} d-22: {has22}")


if __name__ == "__main__":
    a = sys.argv[1:]
    {"exh": lambda: exh(int(a[1])), "rand": lambda: rand(*map(int, a[1:5])),
     "ctl22": lambda: ctl(int(a[1]), (1, 2), lambda w: any(p == 2 and q == 2 for p, q in zip(w, w[1:])), "with-22"),
     "ctl3": lambda: ctl(int(a[1]), (1, 2, 3), lambda w: 3 in w and not any(p == 2 and q == 2 for p, q in zip(w, w[1:])), "gap3-no22"),
     "cor": lambda: cor(int(a[1]), int(a[2]), int(a[3]) if len(a) > 3 else 1), "half": lambda: half(int(a[1])),
     "q5": lambda: q5(int(a[1])), "orbit5": lambda: orbit5(int(a[1])), "windows": windows}[a[0]]()
