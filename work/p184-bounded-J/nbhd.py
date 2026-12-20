"""Bounded-clock neighbourhood of C(v) = 2^67 v - 17 (stdlib, exact integers).

For clocks <= L: y is a neighbour iff T^j y = T^i C(v) for some i, j <= L.
Reports contacts of the four kinds in the part m-76b4c80045ee:
  one   : y == 1
  small : 0 < y < R(v) = 2^40 t(v)
  B     : y = 2^63 p - 5 with 0 < p < t(v)
  C     : y = 2^67 w - 17 with w > 0 and (t(w), w) < (t(v), v)
"""
from __future__ import annotations

import sys


def factor(u: int) -> int:
    if u % 3 == 0:
        return 257
    for k, f in ((2048, 257), (1024, 513), (512, 1025), (256, 2049), (128, 4097),
                 (64, 8193), (32, 16385), (16, 32769)):
        if u % k == 0:
            return f
    return 65537


def t(u: int) -> int:
    return 4608 * factor(u) * u


def T(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def neighbourhood(v: int, L: int, bound_mode: str = "all") -> dict[str, object]:
    K = 2**40
    tv = t(v)
    R = K * tv
    Bmax = 2**63 * tv  # B(p) < 2^63 t(v)
    Cv = 2**67 * v - 17
    big = Bmax if bound_mode == "all" else R
    z = [Cv]
    for _ in range(L):
        z.append(T(z[-1]))
    minratio = None
    hits: list[tuple[str, int, int, int]] = []
    nodes = 0
    # factor (3/2)^e table for pruning: a depth-e descendant is >= (2/3)^e y - 1
    for i in range(L + 1):
        skip = z[i - 1] if i > 0 else None
        stack = [(z[i], 0)]
        while stack:
            y, d = stack.pop()
            nodes += 1
            if not (y == z[i] and d == 0):
                # record
                if minratio is None or y * 10**9 // Cv < minratio[0]:
                    minratio = (y * 10**9 // Cv, i, d)
                if y == 1:
                    hits.append(("one", i, d, y))
                if 0 < y < R:
                    hits.append(("small", i, d, y))
                if (y + 5) % 2**63 == 0:
                    p = (y + 5) // 2**63
                    if 0 < p < tv:
                        hits.append(("B", i, d, p))
                if (y + 17) % 2**67 == 0:
                    w = (y + 17) // 2**67
                    if w > 0 and (t(w), w) < (tv, v):
                        hits.append(("C", i, d, w))
            if d == L:
                continue
            e = L - d
            # prune: every descendant >= (2/3)^e * y - 1
            if y * 2**e > (big + 1) * 3**e:
                continue
            preds = [2 * y]
            if y % 3 == 2:
                preds.append((2 * y - 1) // 3)
            for q in preds:
                if d == 0 and q == skip:
                    continue
                stack.append((q, d + 1))
    return {"nodes": nodes, "minratio_e9": minratio, "hits": hits}


def rising_v(M: int, extra: int, three_part: int) -> int:
    """v with 3^43 v - 25 = -1 mod 2^M (so v = 8/3^42 mod 2^M), v = three_part mod 3^7."""
    v2 = (8 * pow(3, -42, 2**M)) % 2**M
    mod3 = 3**7
    # CRT: v = v2 mod 2^M, v = three_part mod 3^7
    v = (v2 + 2**M * ((three_part - v2) * pow(2**M, -1, mod3) % mod3)) % (2**M * mod3)
    return v + 2**M * mod3 * extra


if __name__ == "__main__":
    L = int(sys.argv[1])
    M = L + 80
    import random
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    trials = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    mode = sys.argv[4] if len(sys.argv) > 4 else "all"
    for _ in range(trials):
        tp = rng.randrange(3**7)
        while tp % 3 != 0 or tp % 2187 == 0:
            tp = rng.randrange(3**7)
        v = rising_v(M, rng.getrandbits(80) | 1 << 79, tp)
        assert v % 3 == 0 and v % 2187 != 0
        res = neighbourhood(v, L, mode)
        kinds = sorted({h[0] for h in res["hits"]})
        print(f"L={L} v mod 3^7={tp} v3={ (lambda x: next(k for k in range(7) if x % 3**(k+1)))(v)} nodes={res['nodes']} minratio={res['minratio_e9']} hits={len(res['hits'])} {kinds} first={res['hits'][:2]}")
