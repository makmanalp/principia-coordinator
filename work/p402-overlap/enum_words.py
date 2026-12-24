"""Exact per-word data for n-f892b33831 sections 2-4 (stdlib, exact integers).

Written from the statement (not the author's tag recipe): enumerate four rows
F^0,F^1,F^3,F^7 in {1,2}^l (each nondecreasing across each clock-1 date) on the
block clock word 12122 (l=5) or 1212122 (l=7); letters X_r = F^r - F^0; keep
distinct letter words.  For each word v, with U_i = (X3-3X1, X7-7X1) (or the
mutated offsets),
    R(v) = sum_i 3^(l-1-i) 2^(b_0+..+b_(i-1)) U_i   (full integer pair)
    C(v) = R mod 3^l (standard residues),  d(v) = (R - C) / 3^l  (exact)
Output (marshal): {"l", "t", "fibers": [(C3, C7, [d mod 243 packed as d3*243+d7, ...])]}
usage: python3 -I enum_words.py L OUT [--offsets 1,3,7] [--free]
"""
from __future__ import annotations

import itertools
import marshal
import sys
from array import array

CLOCKS = {5: (1, 2, 1, 2, 2), 7: (1, 2, 1, 2, 1, 2, 2)}


def rows(clocks: tuple[int, ...], free: bool) -> list[tuple[int, ...]]:
    return [
        f
        for f in itertools.product((1, 2), repeat=len(clocks))
        if free
        or all(f[i] <= f[i + 1] for i in range(len(clocks) - 1) if clocks[i] == 1)
    ]


def main() -> None:
    l = int(sys.argv[1])
    out = sys.argv[2]
    offs = (1, 3, 7)
    free = "--free" in sys.argv
    if "--offsets" in sys.argv:
        offs = tuple(int(x) for x in sys.argv[sys.argv.index("--offsets") + 1].split(","))
    o1, r2, r3 = offs
    assert o1 == 1
    clocks = CLOCKS[l]
    B = [sum(clocks[:i]) for i in range(l)]
    w = [3 ** (l - 1 - i) * 2 ** B[i] for i in range(l)]
    M = 3**l
    rs = rows(clocks, free)
    E = [sum(27**i * f[i] for i in range(l)) for f in rs]
    W = [sum(w[i] * f[i] for i in range(l)) for f in rs]
    seen: set[int] = set()
    packed = array("q")
    idx = range(len(rs))
    for a in idx:
        Ea, Wa = E[a], W[a]
        for b in idx:
            d1e, d1w = E[b] - Ea, W[b] - Wa
            for c in idx:
                d3e = E[c] - Ea
                R3 = W[c] - Wa - r2 * d1w
                base = 9 * d1e + 3 * d3e
                C3, q3 = R3 % M, (R3 // M) % 243
                hi = (C3 * M) * 59049 + q3 * 243
                for d in idx:
                    code = base + (E[d] - Ea)
                    if code in seen:
                        continue
                    seen.add(code)
                    R7 = W[d] - Wa - r3 * d1w
                    packed.append(hi + (R7 % M) * 59049 + (R7 // M) % 243)
    nwords = len(packed)
    del seen
    srt = sorted(packed)
    del packed
    fibers: list[tuple[int, int, list[int]]] = []
    cur = -1
    for x in srt:
        key, dd = divmod(x, 59049)
        if key != cur:
            cur = key
            fibers.append((key // M, key % M, []))
        fibers[-1][2].append(dd)
    with open(out, "wb") as fh:
        marshal.dump({"l": l, "t": sum(clocks), "offs": offs, "free": free,
                      "nwords": nwords, "fibers": fibers}, fh)
    print(f"l={l} offs={offs} free={free}: rows={len(rs)} words={nwords} fibers={len(fibers)}")


if __name__ == "__main__":
    main()
