#!/usr/bin/env python3
"""Reducible-by-binary-returns words vs two-block / Christoffel-tree families.

Stdlib only.  Written from the statements, not from anyone's code:
  Red   : anton n-2c042a003c section 1 (forward return steps, any choices, reach a singleton).
  TreeV : Vaidman, Thm 4.2 family without the on-path condition: rotations of u^k v^l,
          (u,v) in the tree with root (0,1) and children (u,uv), (uv,v), k,l >= 1.
  TreeP : Pusalkar docs/18 Thm 18.1: rotations of u^a v^b, root (1,0), same two rules.
  Uni   : Vaidman Thm 3.1 hypothesis: some rotation = X^k Y^l (k,l >= 1) with
          D(X,Y) = c_X M_Y - c_Y M_X = +-2^i 3^j.   Uni11 = only via k = l = 1.
  Any   : Vaidman Cor 3.2: some rotation = X^k Y^l, D(X,Y) != 0,
          N > 6.54 (|X|+|Y|) + 4.13.
Words are circular binary strings, '1' = odd step; a necklace is stored as its least rotation.
"""
from __future__ import annotations

import sys
from functools import lru_cache


def canon(w: str) -> str:
    return min(w[i:] + w[:i] for i in range(len(w)))


def primitive(w: str) -> bool:
    n = len(w)
    return all(n % d or w != w[:d] * (n // d) for d in range(1, n))


# ---------- Red, forward definition (used as ground truth for small S) ----------
def return_steps(word: tuple[int, ...]) -> list[tuple[int, ...]]:
    """All successful binary return steps of a circular two-letter word (letters 0/1)."""
    out = []
    n = len(word)
    for a_letter in (0, 1):
        pos = [i for i in range(n) if word[i] == a_letter]
        if len(pos) < 2:
            continue
        gaps = [(pos[(j + 1) % len(pos)] - pos[j] - 1) % n for j in range(len(pos))]
        vals = sorted(set(gaps))
        if len(vals) == 2:
            out.append(tuple(0 if g == vals[0] else 1 for g in gaps))
    return out


@lru_cache(maxsize=None)
def reducible_fwd(word: tuple[int, ...]) -> bool:
    ones = sum(word)
    if ones == 1 or len(word) - ones == 1:
        return True  # singleton (needs both letters: length >= 2)
    if ones == 0 or ones == len(word):
        return False
    return any(reducible_fwd(nxt) for nxt in return_steps(word))


# ---------- Red, backward generation ----------
def red_backward(smax: int) -> dict[int, set[str]]:
    """Closure of the singleton words under A -> X Y^a, B -> X Y^b (a < b), X,Y = 0,1 or 1,0."""
    seen: set[str] = set()
    stack: list[str] = []
    for n in range(1, smax):
        for s in ("0" + "1" * n, "1" + "0" * n):
            c = canon(s)
            if c not in seen:
                seen.add(c)
                stack.append(c)
    while stack:
        u = stack.pop()
        z, k = u.count("0"), u.count("1")
        for x, y in (("0", "1"), ("1", "0")):
            a = 0
            while True:
                # image length = len(u) + a*z + b*k with b >= a+1
                if len(u) + a * z + (a + 1) * k > smax:
                    break
                b = a + 1
                while len(u) + a * z + b * k <= smax:
                    img0, img1 = x + y * a, x + y * b
                    w = canon("".join(img0 if ch == "0" else img1 for ch in u))
                    if w not in seen:
                        seen.add(w)
                        stack.append(w)
                    b += 1
                a += 1
    by_len: dict[int, set[str]] = {}
    for w in seen:
        by_len.setdefault(len(w), set()).add(w)
    return by_len


# ---------- tree two-block words ----------
def tree_words(smax: int, root: tuple[str, str]) -> dict[int, set[str]]:
    by_len: dict[int, set[str]] = {}
    stack = [root]
    while stack:
        u, v = stack.pop()
        if len(u) + len(v) > smax:
            continue
        a = 1
        while a * len(u) + len(v) <= smax:
            b = 1
            while a * len(u) + b * len(v) <= smax:
                w = canon(u * a + v * b)
                by_len.setdefault(len(w), set()).add(w)
                b += 1
            a += 1
        stack.append((u, u + v))
        stack.append((u + v, v))
    return by_len


# ---------- affine data ----------
def cM(w: str) -> tuple[int, int]:
    """c_w and M_w with T^N(x) = (3^r x + c_w)/2^N, M_w = 2^N - 3^r (Vaidman Basic.lean c, M)."""
    c, r = 0, 0
    for ch in reversed(w):
        if ch == "1":
            c = 3**r + 2 * c
            r += 1
        else:
            c = 2 * c
    return c, 2 ** len(w) - 3**r


def smooth(d: int) -> bool:
    d = abs(d)
    if d == 0:
        return False
    d >>= (d & -d).bit_length() - 1
    while d % 3 == 0:
        d //= 3
    return d == 1


def two_block_factorizations(w: str):
    """Yield (X, k, Y, l) for every rotation of w and every way to write it as X^k Y^l."""
    n = len(w)
    for rot in range(n):
        v = w[rot:] + w[:rot]
        for lx in range(1, n):
            x = v[:lx]
            k = 1
            while k * lx < n and v[(k - 1) * lx : k * lx] == x:
                rest = v[k * lx :]
                m = len(rest)
                for ly in range(1, m + 1):
                    if m % ly == 0 and rest == rest[:ly] * (m // ly):
                        yield x, k, rest[:ly], m // ly
                k += 1


def classify(w: str) -> dict[str, object]:
    """Uni / Uni-beyond-(1,1) / Any membership with one witness each."""
    res: dict[str, object] = {"uni": None, "uni_big": None, "any": None, "uni_opp": None}
    cache: dict[str, tuple[int, int]] = {}
    n = len(w)
    for x, k, y, l in two_block_factorizations(w):
        if x not in cache:
            cache[x] = cM(x)
        if y not in cache:
            cache[y] = cM(y)
        (cx, mx), (cy, my) = cache[x], cache[y]
        d = cx * my - cy * mx
        if d == 0:
            continue
        if res["any"] is None and n > 6.54 * (len(x) + len(y)) + 4.13:
            res["any"] = (x, k, y, l)
        if smooth(d):
            if res["uni"] is None:
                res["uni"] = (x, k, y, l)
            if res["uni_opp"] is None and mx * my < 0:
                res["uni_opp"] = (x, k, y, l)
            if res["uni_big"] is None and (k, l) != (1, 1):
                res["uni_big"] = (x, k, y, l)
    return res


def in_range(w: str) -> bool:
    s, k = len(w), w.count("1")
    return 3**k < 2**s < 4**k


def necklaces(n: int):
    """All primitive binary necklaces of length n (least rotations), simple FKM generation."""
    a = [0] * (n + 1)

    def gen(t: int, p: int):
        if t > n:
            if p == n:
                yield "".join(map(str, a[1:]))
        else:
            a[t] = a[t - p]
            yield from gen(t + 1, p)
            for j in range(a[t - p] + 1, 2):
                a[t] = j
                yield from gen(t + 1, t)

    yield from gen(1, 1)


def main() -> None:
    s_full = int(sys.argv[1]) if len(sys.argv) > 1 else 16  # all necklaces up to here
    s_red = int(sys.argv[2]) if len(sys.argv) > 2 else 30  # Red words up to here
    red = red_backward(s_red)
    tv = tree_words(s_red, ("0", "1"))
    tp = tree_words(s_red, ("1", "0"))

    print("# Part 1: all primitive necklaces, exhaustive (R = cycle range 3^K < 2^S < 4^K)")
    print("S neck Red RedFwdOK TreeV TreeP Tree<=Red Uni Uni\\Red Red\\Uni Red\\Tree | inR: Red Tree Uni Red\\Uni Red\\Tree")
    for s in range(2, s_full + 1):
        allw = list(necklaces(s))
        fwd = {w for w in allw if reducible_fwd(tuple(int(ch) for ch in w))}
        r = red.get(s, set())
        t = tv.get(s, set()) | tp.get(s, set())
        uni = {w for w in allw if classify(w)["uni"] is not None}
        rr = {w for w in r if in_range(w)}
        print(s, len(allw), len(r), fwd == r, len(tv.get(s, ())), len(tp.get(s, ())), t <= r, len(uni),
              len(uni - r), len(r - uni), len(r - t), "|", len(rr), len({w for w in t if in_range(w)}),
              len({w for w in uni if in_range(w)}), len({w for w in rr if w not in uni}),
              len({w for w in rr if w not in t}), flush=True)

    print("# Part 2: Red words only, exhaustive over Red_S")
    print("S Red Tree TreeV==TreeP Tree<=Red Red\\Tree Red\\Uni Red\\UniBig Red\\(Uni|Any) | inR: Red Red\\Tree Red\\Uni Red\\(Uni|Any) first_example")
    for s in range(2, s_red + 1):
        r = red.get(s, set())
        t = tv.get(s, set()) | tp.get(s, set())
        cls = {w: classify(w) for w in r}
        nu = {w for w in r if cls[w]["uni"] is None}
        nub = {w for w in r if cls[w]["uni_big"] is None}
        nua = {w for w in nu if cls[w]["any"] is None}
        rr = {w for w in r if in_range(w)}
        ex = sorted(w for w in nua if w in rr)[:1]
        print(s, len(r), len(t), tv.get(s, set()) == tp.get(s, set()), t <= r, len(r - t), len(nu), len(nub),
              len(nua), "|", len(rr), len(rr - t), len(rr & nu), len(rr & nua), ex, flush=True)


if __name__ == "__main__":
    main()
