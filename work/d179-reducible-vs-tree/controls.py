#!/usr/bin/env python3
"""Controls for the class comparison (stdlib).

1. Determinant replay: for every Red word (S <= smax) and every reducing chain, the final pair
   (X, Y) (word ~ X^n Y or X Y^n) has  D(X,Y) = +-2^i 3^j * prod G(B_i, d_i)   (prime-to-6 parts equal),
   and g(w) = gcd(M_w, c of all rotations) divides prod G.  [anton n-2c042a003c (2), rational form]
2. World transfer: cycles of T_d(n) = n/2 or (3n+d)/2 for small d; which of their parity words are
   Red / Tree / Uni.  Expected: many (the exclusions are specific to d = 1).
3. Broken input: dropping "exactly two return lengths" (allowing three) must change Red.
"""
from __future__ import annotations

import importlib.util
import os
import sys
from math import gcd

_spec = importlib.util.spec_from_file_location("classes", os.path.join(os.path.dirname(os.path.abspath(__file__)), "classes.py"))
assert _spec and _spec.loader
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)


def prime_to_6(d: int) -> int:
    d = abs(d)
    while d % 2 == 0:
        d //= 2
    while d % 3 == 0:
        d //= 3
    return d


def G(block: str, d: int) -> int:
    s, k = len(block), block.count("1")
    return sum(2 ** (j * s) * 3 ** ((d - 1 - j) * k) for j in range(d))


def chains(word: tuple[int, ...], blocks: tuple[str, str]):
    """Yield (final blocks, final word, list of (B, d)) for every reducing chain."""
    ones = sum(word)
    n = len(word)
    if ones == 1 or n - ones == 1:
        yield blocks, word, []
        return
    for a_letter in (0, 1):
        pos = [i for i in range(n) if word[i] == a_letter]
        if len(pos) < 2:
            continue
        gaps = [(pos[(j + 1) % len(pos)] - pos[j] - 1) % n for j in range(len(pos))]
        vals = sorted(set(gaps))
        if len(vals) != 2:
            continue
        a_blk, b_blk = blocks[a_letter], blocks[1 - a_letter]
        new_blocks = (a_blk + b_blk * vals[0], a_blk + b_blk * vals[1])
        new_word = tuple(0 if g == vals[0] else 1 for g in gaps)
        for fb, fw, steps in chains(new_word, new_blocks):
            yield fb, fw, [(b_blk, vals[1] - vals[0])] + steps


def g_of(w: str) -> int:
    g = C.cM(w)[1]
    for i in range(len(w)):
        g = gcd(g, C.cM(w[i:] + w[:i])[0])
    return abs(g)


def det_replay(smax: int) -> None:
    red = C.red_backward(smax)
    nchains = bad = badg = nat_uni = 0
    words = 0
    smooth_chain_not_uni = 0
    for s in sorted(red):
        for w in red[s]:
            words += 1
            gw = g_of(w)
            has_smooth = False
            for (x, y), _fw, steps in chains(tuple(int(ch) for ch in w), ("0", "1")):
                nchains += 1
                (cx, mx), (cy, my) = C.cM(x), C.cM(y)
                d = cx * my - cy * mx
                prod = 1
                for b, dd in steps:
                    prod *= G(b, dd)
                if prime_to_6(d) != prime_to_6(prod):
                    bad += 1
                if prod % gw:
                    badg += 1
                if prime_to_6(prod) == 1:
                    has_smooth = True
            if has_smooth:
                nat_uni += 1
                if C.classify(w)["uni"] is None:
                    smooth_chain_not_uni += 1
    print(f"det replay S<={smax}: Red words {words}, chains {nchains}, |D(X,Y)|' != prod G' : {bad}, "
          f"g(w) not dividing prod G : {badg}; words with a smooth chain {nat_uni}, of which not Uni {smooth_chain_not_uni}")


def world_cycles(d: int, bound: int) -> list[str]:
    seen: dict[int, int] = {}
    words = set()
    for start in range(1, bound, 2):
        if gcd(start, abs(d)) != 1:
            continue
        x, path = start, []
        while x not in seen and abs(x) < 10**12:
            seen[x] = start
            path.append(x)
            x = x // 2 if x % 2 == 0 else (3 * x + d) // 2
        if x in path:
            cyc = path[path.index(x):]
            words.add(C.canon("".join(str(v % 2) for v in cyc)))
    return sorted(words, key=lambda w: (len(w), w))


def worlds(bound: int, smax: int) -> None:
    red = C.red_backward(smax)
    tree = C.tree_words(smax, ("0", "1"))
    for d in (1, -1, 5, 7, 11, 13, 17, 23, 47):
        ws = [w for w in world_cycles(d, bound) if len(w) <= smax]
        rows = []
        for w in ws:
            tags = ("R" if w in red.get(len(w), ()) else "-") + ("T" if w in tree.get(len(w), ()) else "-") + (
                "U" if C.classify(w)["uni"] is not None else "-")
            rows.append(f"{w}:{tags}")
        nr = sum(1 for r in rows if ":R" in r)
        print(f"3x{d:+d}: primitive cycles (starts < {bound}, coprime to d, S <= {smax}): {len(ws)}, Red {nr} | " + " ".join(rows[:8]))


def broken(smax: int) -> None:
    """Negative control: allow three return lengths coded by the two extremes (a wrong rule)."""
    red = C.red_backward(smax)
    n_true = sum(len(v) for v in red.values())
    # mutated rule: 'at most two' -> 'exactly two OR one' (a power is allowed through) must differ on non-primitive words;
    # and the mutated constant a < b -> a <= b in the backward generator gives non-primitive images.
    extra = 0
    for s in range(2, smax + 1):
        for w in C.necklaces(s):
            t = tuple(int(ch) for ch in w)
            gapsets = []
            for a_letter in (0, 1):
                pos = [i for i in range(s) if t[i] == a_letter]
                if len(pos) >= 2:
                    gaps = {(pos[(j + 1) % len(pos)] - pos[j] - 1) % s for j in range(len(pos))}
                    gapsets.append(len(gaps))
            if w not in red.get(s, ()) and gapsets and min(gapsets) == 3:
                extra += 1
    print(f"broken-rule control S<={smax}: Red {n_true}; necklaces NOT Red whose best first step has exactly three "
          f"return lengths: {extra} (a rule allowing three lengths would wrongly add these; e.g. 001011)")


if __name__ == "__main__":
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    det_replay(smax)
    worlds(4000, 24)
    broken(12)
