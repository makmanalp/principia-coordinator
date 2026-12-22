"""Backward generation of binary-return reducible necklaces (n-2c042a003c S1).

Red = closure of the seeds 0 1^n, 1 0^n (n >= 1) under w -> sigma_{a,b}(w)
(0 -> 0 1^a, 1 -> 0 1^b, 0 <= a < b) and the letter swap E.
Stdlib only. Usage: python3 red_gen.py N  -> per-S counts (all K, cycle range).
"""

import sys
from math import log2

GAMMA = log2(3)


def canon(s: str) -> str:
    """Least rotation (Booth)."""
    n = len(s)
    ss = s + s
    f = [-1] * (2 * n)
    k = 0
    for j in range(1, 2 * n):
        sj = ss[j]
        i = f[j - k - 1]
        while i != -1 and sj != ss[k + i + 1]:
            if sj < ss[k + i + 1]:
                k = j - i - 1
            i = f[i]
        if sj != ss[k + i + 1]:
            if sj < ss[k]:
                k = j
            f[j - k] = -1
        else:
            f[j - k] = i + 1
    return ss[k : k + n]


def swap(s: str) -> str:
    return s.translate(str.maketrans("01", "10"))


def in_range(s: str) -> bool:
    S, K = len(s), s.count("1")
    return 3**K < 2**S < 4**K


def generate(N: int) -> set[str]:
    red: set[str] = set()
    by_len: dict[int, list[str]] = {}

    def add(w: str) -> None:
        for v in (canon(w), canon(swap(w))):
            if v not in red:
                red.add(v)
                by_len.setdefault(len(v), []).append(v)

    for n in range(1, N):
        add("0" + "1" * n)
    for L in range(2, N + 1):
        for u in by_len.get(L, []):
            c, f = u.count("0"), u.count("1")
            # length c(1+a) + f(1+b) <= N
            a = 0
            while c * (1 + a) + f * (2 + a) <= N:
                b = a + 1
                while c * (1 + a) + f * (1 + b) <= N:
                    t0, t1 = "0" + "1" * a, "0" + "1" * b
                    add("".join(t0 if ch == "0" else t1 for ch in u))
                    b += 1
                a += 1
    return red


def is_primitive(s: str) -> bool:
    return (s + s).find(s, 1) == len(s)


if __name__ == "__main__":
    N = int(sys.argv[1])
    red = generate(N)
    tot: dict[int, int] = {}
    rng: dict[int, int] = {}
    nonprim = 0
    for w in red:
        S = len(w)
        if not is_primitive(w):
            nonprim += 1
        tot[S] = tot.get(S, 0) + 1
        if in_range(w):
            rng[S] = rng.get(S, 0) + 1
    print("nonprimitive:", nonprim)
    for S in range(2, N + 1):
        print(S, tot.get(S, 0), rng.get(S, 0))
