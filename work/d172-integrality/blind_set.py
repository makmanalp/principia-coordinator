"""Prefix-blindness witness (own stdlib code, Dingus172).
For each residue r mod 2^k whose forced first k steps keep an octave-k start >= 2F, build a T-PERIODIC
rational x = a/D (D odd) with  2^k <= x < 2^(k+1),  x == r (mod 2^k) in Z_2,  whole orbit >= F.
Exact verification with integers: the T-orbit of a/D is the T_D-orbit of a."""
from __future__ import annotations
import sys
from math import log, expm1

LN2, LN3 = log(2), log(3)


def prefix(r: int, k: int) -> list[int]:
    n, p = r + (1 << k) * 4, []
    for _ in range(k):
        b = n & 1
        p.append(b)
        n = (3 * n + 1) // 2 if b else n // 2
    return p


def witness(r: int, k: int, F: float, smax: int = 20000) -> tuple[int, int, int, int] | None:
    """returns (a, D, S, K) or None if the forced prefix already dips below 2F."""
    xs = 1.5 * (1 << k)
    y, v = xs, prefix(r, k)
    for b in v:
        y = (3 * y + 1) / 2 if b else y / 2
        if y < 2 * F:
            return None
    v = list(v)
    K = sum(v)
    lo, hi = 1.06 * (1 << k), 1.94 * (1 << k)
    while len(v) < smax:
        b = 1 if y < xs else 0
        y = (3 * y + 1) / 2 if b else y / 2
        v.append(b)
        K += b
        logrho = K * LN3 - len(v) * LN2
        if logrho < 0:
            xv = xs + (y - xs) / (-expm1(logrho))
            if lo <= xv <= hi:
                S = len(v)
                D = (1 << S) - 3 ** K
                N, j = 0, 0
                for i, bb in enumerate(v):
                    if bb:
                        N += 3 ** (K - 1 - j) << i
                        j += 1
                return N, D, S, K
    raise RuntimeError(f"no closure for r={r}")


def verify(a: int, D: int, S: int, K: int, r: int, k: int, F: int) -> bool:
    assert D > 0 and D % 2 == 1
    if not ((1 << k) * D <= a < (1 << (k + 1)) * D):
        return False
    if (a * pow(D, -1, 1 << k)) % (1 << k) != r:      # x == r mod 2^k as 2-adic integers
        return False
    x, mn = a, a
    for _ in range(S):                                # T on a/D  ==  T_D on a
        x = (3 * x + D) // 2 if x & 1 else x // 2
        mn = min(mn, x)
    return x == a and mn >= F * D


if __name__ == "__main__":
    k, F = int(sys.argv[1]), int(sys.argv[2])
    forced = ok = 0
    maxS = maxbits = 0
    for r in range(1 << k):
        w = witness(r, k, F)
        if w is None:
            forced += 1
            continue
        a, D, S, K = w
        assert verify(a, D, S, K, r, k, F), r
        # negative control: the same numerator over a wrong denominator must fail
        assert not verify(a, D + 2, S, K, r, k, F)
        ok += 1
        maxS = max(maxS, S)
        maxbits = max(maxbits, D.bit_length())
    # integers of the octave: how many survive (stay >= F) their first k steps / reach 1
    intsurv = 0
    for n in range(1 << k, 1 << (k + 1)):
        x, good = n, True
        for _ in range(k):
            x = (3 * x + 1) // 2 if x & 1 else x // 2
            if x < 2 * F:
                good = False
                break
        intsurv += good
    print(f"k={k} F={F}: residues {1<<k}; prefix-forced below 2F: {forced}; periodic witnesses built+verified: {ok}; "
          f"max period S={maxS}, max denominator bits={maxbits}; integers of the octave with first k steps >= 2F: {intsurv}")
