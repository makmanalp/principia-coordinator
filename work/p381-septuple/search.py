"""Exact backward search for canonical words with BOf = B_k (stdlib).

BOf(empty) = -1, BOf(w ++ [q]) = 3*BOf(w) + 2^q, canonical = strictly increasing, head >= 2.
m_lt(P, cap) = number of canonical words with BOf = P and every entry < cap (empty word counts when P == -1).
Reports, for each k, the channel split of m(B_k) and the deepest depth reached by any branch whose
first (last-channel) offset s0 = q - k is outside {32, 34}.
"""
import sys
from functools import lru_cache

X = 8606749521


def B(k: int) -> int:
    return 3 ** (k + 1) * X - 2 ** (33 + k)


def M(q: int) -> int:  # max BOf of a canonical word with last entry <= q
    return 3**q - 2 ** (q + 1)


@lru_cache(maxsize=None)
def m_lt(P: int, cap: int) -> int:
    tot = 1 if P == -1 else 0
    if P < 1:
        return tot
    for q in range(2, cap):
        if 2**q > P + 3:
            break
        if P > M(q):
            continue
        r = P - 2**q
        if r % 3:
            continue
        tot += m_lt(r // 3, q)
    return tot


def channels(P: int, cap: int):
    out = []
    for q in range(2, cap):
        if 2**q > P + 3:
            break
        if P > M(q):
            continue
        r = P - 2**q
        if r % 3:
            continue
        out.append((q, r // 3))
    return out


def depth(P: int, cap: int, d: int = 0, memo=None) -> int:
    """Longest chain of admissible removals from (P, cap) (ignores whether it ends at -1)."""
    if memo is None:
        memo = {}
    key = (P, cap)
    if key in memo:
        return memo[key]
    best = d
    for q, Pn in channels(P, cap):
        best = max(best, depth(Pn, q, d + 1, memo))
    memo[key] = best
    return best


if __name__ == "__main__":
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    for k in range(K + 1):
        b = B(k)
        split = {}
        maxd = 0
        worst = None
        for q, P in channels(b, 10**9):
            c = m_lt(P, q)
            if c:
                split[q - k] = c
            if q - k not in (32, 34):
                dd = depth(P, q, 1, {})
                if dd > maxd:
                    maxd, worst = dd, q - k
        print(k, sum(split.values()), split, "max other-branch depth", maxd, "at offset", worst, flush=True)
        m_lt.cache_clear()
