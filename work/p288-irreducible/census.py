"""Irreducible return-coding census (Pandoro288).  Stdlib only.

Words: circular over '0','1', 1 = odd shortcut step.  A word is *reducible* if some chain of
return steps (n-2c042a003c sec. 1, both letter choices at each level) reaches a coding with a
singleton letter; otherwise *irreducible* (every maximal chain ends at a stuck coding, where
both letters have >= 3 distinct return lengths).

Per primitive cycle-range necklace (Lyndon word, both letters, 3^K < 2^S) we record:
  red      reducible or not
  bitstuck both letters already have >= 3 return lengths at the bit coding (no step possible)
  P        max over reachable codings of log2 prod G(B_i, d_i) along the chain (the part of the
           final determinant that anton's tree (4)-(6) can charge to heights)
  rmin     min over reachable stuck codings of min(r_A, r_B), r = number of return lengths
  imb      cyclic imbalance: max over window lengths L of (max - min number of 1s in a
           length-L cyclic window); imb <= 1 iff balanced (Christoffel conjugate)
  jump     (S <= JMAX only) min over rotations and splits w = X Y^n (n >= 1) of
           log2 |Delta(X,Y)|' (prime-to-6 part), Delta(X,Y) = R_X D_Y - R_Y D_X; an integer cycle
           needs D | Delta(X,Y)' (Lemma A), so jump < log2 D excludes w by one exact test.

Usage: census.py Smax [JMAX]       (exhaustive)
       census.py sample S N seed   (random words with K = ceil(S/gamma) .. in the cycle range)
"""

from __future__ import annotations

import math
import random
import sys
from collections import Counter

GAMMA = math.log2(3)


def returns(w: str, A: str) -> list[int]:
    pos = [i for i, ch in enumerate(w) if ch == A]
    n = len(w)
    if len(pos) == 1:
        return [n - 1]
    return [(pos[(j + 1) % len(pos)] - pos[j] - 1) % n for j in range(len(pos))]


def has_single(w: str) -> bool:
    return w.count("0") == 1 or w.count("1") == 1


def G(B: str, d: int) -> int:
    s, k = len(B), B.count("1")
    return sum(2 ** (j * s) * 3 ** ((d - 1 - j) * k) for j in range(d))


def explore(w: str) -> tuple[bool, float, list[int]]:
    """DFS over all return chains.  Returns (reducible, max log2 prod G over reachable codings,
    list of min(r_A, r_B) over reachable stuck codings)."""
    red = False
    best = 0.0
    stuck_r: list[int] = []
    stack = [(w, {"0": "0", "1": "1"}, 0.0)]
    seen: set[tuple[str, str, str]] = set()
    while stack:
        cw, u, cost = stack.pop()
        key = (cw, u["0"], u["1"])
        if key in seen:
            continue
        seen.add(key)
        best = max(best, cost)
        if has_single(cw):
            red = True
            continue
        rs = []
        moved = False
        for A in "01":
            B = "1" if A == "0" else "0"
            r = returns(cw, A)
            vals = sorted(set(r))
            rs.append(len(vals))
            if len(vals) == 2:
                a, b = vals
                new = "".join("0" if x == a else "1" for x in r)
                nu = {"0": u[A] + u[B] * a, "1": u[A] + u[B] * b}
                stack.append((new, nu, cost + math.log2(G(u[B], b - a))))
                moved = True
        if not moved:
            stuck_r.append(min(rs))
    return red, best, stuck_r


def imbalance(w: str) -> int:
    n = len(w)
    ww = w + w
    pre = [0]
    for ch in ww:
        pre.append(pre[-1] + (ch == "1"))
    worst = 0
    for L in range(1, n):
        vals = [pre[i + L] - pre[i] for i in range(n)]
        worst = max(worst, max(vals) - min(vals))
    return worst


def RkD(U: str) -> tuple[int, int, int]:
    R, s, k = 0, 0, 0
    for ch in U:
        if ch == "1":
            R = 3 * R + 2**s
            k += 1
        s += 1
    return R, s, k


def p6(n: int) -> int:
    n = abs(n)
    while n and n % 2 == 0:
        n //= 2
    while n and n % 3 == 0:
        n //= 3
    return n


def delta(X: str, Y: str) -> int:
    Rx, sx, kx = RkD(X)
    Ry, sy, ky = RkD(Y)
    return Rx * (2**sy - 3**ky) - Ry * (2**sx - 3**kx)


def best_jump(w: str) -> tuple[float, str, str, int]:
    n = len(w)
    best = (math.inf, "", "", 0)
    for rot in range(n):
        v = w[rot:] + w[:rot]
        for ly in range(1, n):
            Y = v[n - ly :]
            m = 1
            while (m + 1) * ly < n and v[n - (m + 1) * ly : n - m * ly] == Y:
                m += 1
            for nn in range(1, m + 1):
                X = v[: n - nn * ly]
                c = p6(delta(X, Y))
                if c and math.log2(c) < best[0]:
                    best = (math.log2(c), X, Y, nn)
    return best


def lyndon(n: int):
    """FKM: all Lyndon words of length n over {0,1}."""
    a = [0] * (n + 1)
    t = 1

    def gen(t: int, p: int):
        if t > n:
            if p == n:
                yield "".join(map(str, a[1:]))
            return
        a[t] = a[t - p]
        yield from gen(t + 1, p)
        for j in range(a[t - p] + 1, 2):
            a[t] = j
            yield from gen(t + 1, t)

    yield from gen(t, 1)


def in_range(w: str) -> bool:
    S, K = len(w), w.count("1")
    return 0 < K < S and 3**K < 2**S


def census(Smax: int, jmax: int) -> None:
    print("S nwords irreducible share bitstuck/irr P/S(mean irr) P/S(max irr) rmin_dist imb_irr(min,mean) "
          "jump<logD(irr)")
    for S in range(2, Smax + 1):
        n = irr = bitstuck = 0
        Ps: list[float] = []
        rmins: Counter[int] = Counter()
        imbs: list[int] = []
        jump_ok = jump_tot = 0
        balanced_irr = 0
        for w in lyndon(S):
            if not in_range(w):
                continue
            n += 1
            red, P, sr = explore(w)
            if red:
                continue
            irr += 1
            Ps.append(P / S)
            if all(len(set(returns(w, A))) >= 3 for A in "01"):
                bitstuck += 1
            rmins[min(sr)] += 1
            ib = imbalance(w)
            imbs.append(ib)
            balanced_irr += ib <= 1
            if S <= jmax:
                jump_tot += 1
                D = 2**S - 3 ** w.count("1")
                if best_jump(w)[0] < math.log2(D):
                    jump_ok += 1
        if n == 0:
            continue
        mp = sum(Ps) / len(Ps) if Ps else 0.0
        xp = max(Ps) if Ps else 0.0
        im = (min(imbs), sum(imbs) / len(imbs)) if imbs else (0, 0.0)
        js = f"{jump_ok}/{jump_tot}" if S <= jmax else "-"
        print(f"{S} {n} {irr} {irr / n:.4f} {bitstuck}/{irr} {mp:.3f} {xp:.3f} "
              f"{dict(sorted(rmins.items()))} ({im[0]},{im[1]:.2f}) {js} balanced_irr={balanced_irr}",
              flush=True)


def sample(S: int, N: int, seed: int) -> None:
    rng = random.Random(seed)
    Ks = [K for K in range(1, S) if 3**K < 2**S and 2**S < 4**K]
    irr = bitstuck = 0
    Ps: list[float] = []
    for _ in range(N):
        K = rng.choice(Ks)
        pos = set(rng.sample(range(S), K))
        w = "".join("1" if i in pos else "0" for i in range(S))
        red, P, _ = explore(w)
        if red:
            continue
        irr += 1
        Ps.append(P / S)
        if all(len(set(returns(w, A))) >= 3 for A in "01"):
            bitstuck += 1
    print(f"sample S={S} N={N}: irreducible {irr}/{N}, bit-stuck {bitstuck}/{irr}, "
          f"P/S mean {sum(Ps) / max(1, len(Ps)):.4f} max {max(Ps, default=0):.4f}", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "sample":
        sample(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    else:
        census(int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 0)
