"""Pandoro329 sanity checks (stdlib, exact integers).

(1) near-template family at (27,17): residue of N mod each prime l | D.
(2) small-prime part of D = 2^S - 3^K at convergent shapes (Yu-type smallness).
(3) factor complexity of the near-template window language (distinct L-gap lists).
"""
from __future__ import annotations

import math
from collections import Counter
from itertools import product


def runs_of(a: list[int]) -> list[list[int]]:
    runs: list[list[int]] = [[0]]
    for i in range(1, len(a)):
        if a[i] - a[i - 1] == 1:
            runs[-1].append(i)
        else:
            runs.append([i])
    return runs


def family(S: int, K: int):
    a = [(i * S) // K for i in range(K)]
    assert S - a[-1] == 2, "seam gap must be 2"
    runs = runs_of(a)
    for choice in product(*[range(len(r) + 1) for r in runs]):
        eps = [0] * K
        for r, c in zip(runs, choice):
            for idx in r[:c]:
                eps[idx] = 1
        yield [a[i] - eps[i] for i in range(K)]


def factor_small(n: int, bound: int) -> tuple[dict[int, int], int]:
    f: dict[int, int] = {}
    p = 2
    while p < bound and p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    return f, n


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for b in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(b, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def check1() -> None:
    S, K = 27, 17
    D = 2**S - 3**K
    f, rest = factor_small(D, 10**6)
    print(f"(1) D={D} small factors {f} cofactor {rest} prime={is_probable_prime(rest)}")
    primes = list(f) + ([rest] if rest > 1 else [])
    cnt: dict[int, Counter[int]] = {p: Counter() for p in primes}
    total = integral = 0
    for t in family(S, K):
        sh = -min(t)
        N = sum(3 ** (K - 1 - i) * 2 ** (t[i] + sh) for i in range(K))
        total += 1
        integral += N % D == 0
        for p in primes:
            cnt[p][N % p] += 1
    print(f"    words={total} integral(d=1)={integral}")
    for p in primes:
        z = cnt[p][0]
        print(f"    l={p}: #N=0 mod l {z} frac {z/total:.5f} vs 1/l {1/p:.5f}; residues hit {len(cnt[p])}")


def convergents(n: int) -> list[tuple[int, int]]:
    # continued fraction of log2(3) via exact integer comparison
    out: list[tuple[int, int]] = []
    for K in range(1, n):
        S = math.ceil(K * math.log2(3))
        if 2**S - 3**K > 0 and all(abs(S2 * K - S * K2) for S2, K2 in out):
            if not out or (2**S - 3**K) * 3**out[-1][1] * 1 < (2 ** out[-1][0] - 3 ** out[-1][1]) * 3**K:
                out.append((S, K))
    return out


def check2() -> None:
    print("(2) upper convergent-record shapes: small-prime (<2e5) part of D")
    for S, K in convergents(1200):
        D = 2**S - 3**K
        f, _ = factor_small(D, 2 * 10**5)
        sm = math.prod(p**e for p, e in f.items())
        print(f"    (S,K)=({S},{K}) log10 D={math.log10(D):.1f} small part {f} log10={math.log10(sm):.2f}")


def window_language(S: int, K: int, L: int) -> int:
    a = [(i * S) // K for i in range(2 * K + L + 2)]
    seen: set[tuple[int, ...]] = set()
    for i in range(K):
        idx = list(range(i, i + L + 1))
        aw = [a[j] for j in idx]
        runs = runs_of(aw)
        for choice in product(*[range(len(r) + 1) for r in runs]):
            eps = [0] * len(idx)
            for r, c in zip(runs, choice):
                for k in r[:c]:
                    eps[k] = 1
            t = [aw[k] - eps[k] for k in range(len(idx))]
            seen.add(tuple(t[k + 1] - t[k] for k in range(L)))
    return len(seen)


def check3() -> None:
    S, K = 1054, 665
    lam = 2 ** (2 * S / K - 3) * 3 ** (2 - S / K)
    print(f"(3) near-template L-gap window language at ({S},{K}); lambda={lam:.4f}")
    prev = None
    for L in range(4, 21, 2):
        c = window_language(S, K, L)
        g = (c / prev) ** 0.5 if prev else float("nan")
        print(f"    L={L} distinct gap lists {c} growth/step {g:.4f}")
        prev = c


if __name__ == "__main__":
    check1()
    check2()
    check3()
