"""Fiber histograms of the four-rank block words (ranks u, u+1, u+3, u+7), written from the definition.

A block has l = 5 or 7 dates with clocks 1,2,1,2,2 or 1,2,1,2,1,2,2.  Each of the four rows carries
F(i) in {1,2}, nondecreasing from date i to i+1 whenever clock(i) = 1.  The letter at date i is
X(i) = (F1-F0, F3-F0, F7-F0)(i).  For r = 3, 7:
    C_r(w) = sum_i 3^(l-1-i) 2^(B_i) (X_r(i) - r X_1(i))  mod 3^l,   B_i = clock(0)+...+clock(i-1).
m_l(C) = number of distinct letter words w with (C_3(w), C_7(w)) = C.  Output: N_s = #{C : m_l(C) = s}.

Stdlib only.  `python3 -I fibers.py` (about 20 s) writes fibers.json; `--brute5` also recounts l = 5
from all 18^4 row quadruples without the unit decomposition.
"""
from __future__ import annotations

import itertools
import json
import sys
from collections import Counter

CLOCKS: dict[int, list[int]] = {5: [1, 2, 1, 2, 2], 7: [1, 2, 1, 2, 1, 2, 2]}
RANKS = (0, 1, 3, 7)


def row_sequences(clocks: list[int]) -> list[tuple[int, ...]]:
    out = []
    for seq in itertools.product((1, 2), repeat=len(clocks)):
        if all(seq[i + 1] >= seq[i] for i in range(len(clocks) - 1) if clocks[i] == 1):
            out.append(seq)
    return out


def word_of(rows: tuple[tuple[int, ...], ...]) -> tuple[tuple[int, int, int], ...]:
    f0, f1, f3, f7 = rows
    return tuple((f1[i] - f0[i], f3[i] - f0[i], f7[i] - f0[i]) for i in range(len(f0)))


def fiber_of(word: tuple[tuple[int, int, int], ...], clocks: list[int]) -> tuple[int, int]:
    l = len(clocks)
    mod = 3**l
    c3 = c7 = 0
    b = 0
    for i, (x1, x3, x7) in enumerate(word):
        w = 3 ** (l - 1 - i) * 2**b
        c3 += w * (x3 - 3 * x1)
        c7 += w * (x7 - 7 * x1)
        b += clocks[i]
    return c3 % mod, c7 % mod


def brute(l: int) -> Counter:
    clocks = CLOCKS[l]
    seqs = row_sequences(clocks)
    words = {word_of(rows) for rows in itertools.product(seqs, repeat=4)}
    return Counter(fiber_of(w, clocks) for w in words)


def by_units(l: int) -> tuple[Counter, int]:
    """Same count, using that the row constraint only couples dates inside a pair '12'."""
    clocks = CLOCKS[l]
    mod = 3**l
    units: list[tuple[int, int]] = []  # (first date, length)
    i = 0
    while i < l:
        if clocks[i] == 1:
            units.append((i, 2))
            i += 2
        else:
            units.append((i, 1))
            i += 1
    pref = [sum(clocks[:i]) for i in range(l)]
    per_unit: list[list[int]] = []
    nwords = 1
    for start, length in units:
        seqs = row_sequences(clocks[start:start + length]) if length == 2 else [(1,), (2,)]
        if length == 2:
            assert clocks[start + 1] == 2
        letters = {word_of(rows) for rows in itertools.product(seqs, repeat=4)}
        contrib = []
        for lw in letters:
            c3 = c7 = 0
            for d, (x1, x3, x7) in enumerate(lw):
                w = 3 ** (l - 1 - (start + d)) * 2 ** pref[start + d]
                c3 += w * (x3 - 3 * x1)
                c7 += w * (x7 - 7 * x1)
            contrib.append((c3 % mod) * mod + (c7 % mod))
        # distinct unit letter-words must be distinct words: they are, by construction (set)
        per_unit.append(contrib)
        nwords *= len(contrib)
    acc = Counter({0: 1})
    for contrib in per_unit[:-1]:
        nxt: Counter = Counter()
        for key, mult in acc.items():
            a3, a7 = divmod(key, mod)
            for c in contrib:
                c3, c7 = divmod(c, mod)
                nxt[((a3 + c3) % mod) * mod + (a7 + c7) % mod] += mult
        acc = nxt
    final: Counter = Counter()
    last = [divmod(c, mod) for c in per_unit[-1]]
    for key, mult in acc.items():
        a3, a7 = divmod(key, mod)
        for c3, c7 in last:
            final[((a3 + c3) % mod) * mod + (a7 + c7) % mod] += mult
    return final, nwords


def histogram(fib: Counter) -> list[int]:
    h = Counter(fib.values())
    return [h.get(s, 0) for s in range(1, max(h) + 1)]


def main() -> None:
    out = {}
    for l in (5, 7):
        fib, nwords = by_units(l)
        hist = histogram(fib)
        assert sum((s + 1) * n for s, n in enumerate(hist)) == nwords
        out[str(l)] = {"words": nwords, "fibers": len(fib), "hist": hist}
        print(l, "words", nwords, "fibers", len(fib), "hist", hist)
    if "--brute5" in sys.argv:
        b = histogram(brute(5))
        print("brute l=5 agrees:", b == out["5"]["hist"])
    with open("fibers.json", "w") as fh:
        json.dump(out, fh)


if __name__ == "__main__":
    main()
