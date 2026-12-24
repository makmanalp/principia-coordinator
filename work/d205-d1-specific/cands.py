"""Cheap tests of d = 1-specific candidates on the ten witness words of n-a5076094c9 (stdlib).

usage: python3 -I cands.py [K S] [pmax]
Words: band family B = 1, 4 (seeds 0, 1) and six steered words (bands 1, 3, 6, seeds 0, 1), regenerated with
the generators of work/d190-convergent (family.sample, Shape.greedy_word).  Each word f in {1,2}^K (by date)
is a cycle of 3x+c, c = 2^S - 3^K.  It would be a 3x+1 cycle iff c | N(f).
Per word:
  sw      rank-order switch density
  rep     longest factor of the exponent word e_i = w_i + h_i - h_(i+1) that occurs at two dates (cyclic);
          a 3x+1 cycle needs 3^rep <= 4 x_max (candidate C1), x_max ~ 4 K / (3 Lambda)
  GM      geometric mean of |Fhat(k)|, Fhat(k) = sum_j F(j) 2^(-j/K) e(-jk/K) (rank order); candidate C3
          needs GM >= (c / 2^(K-1))^(1/K) ~ 3/2 for a 3x+1 cycle
  primes  primes p <= pmax of c with p | N(f), out of all primes p <= pmax of c (candidate C5)
"""
from __future__ import annotations

import cmath
import math
import sys
import time

sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/d190-convergent")
import family  # noqa: E402
from twolevel import Shape  # noqa: E402


def fft(a: list[complex], invert: bool = False) -> None:
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    length = 2
    while length <= n:
        ang = 2 * math.pi / length * (-1 if invert else 1)
        half = length // 2
        ws = [cmath.exp(1j * ang * k) for k in range(half)]
        for i in range(0, n, length):
            for k in range(half):
                u = a[i + k]
                v = a[i + k + half] * ws[k]
                a[i + k] = u + v
                a[i + k + half] = u - v
        length <<= 1
    if invert:
        for i in range(n):
            a[i] /= n


def dft_any(x: list[float]) -> list[complex]:
    """DFT of any length (Bluestein, chirp exponent k^2 reduced mod 2n in integers)."""
    n = len(x)
    m = 1
    while m < 2 * n - 1:
        m <<= 1
    chirp = [cmath.exp(-1j * math.pi * ((k * k) % (2 * n)) / n) for k in range(n)]
    a = [x[k] * chirp[k] for k in range(n)] + [0j] * (m - n)
    b = [0j] * m
    for k in range(n):
        c = chirp[k].conjugate()
        b[k] = c
        if k:
            b[m - k] = c
    fft(a)
    fft(b)
    for i in range(m):
        a[i] *= b[i]
    fft(a, True)
    return [a[k] * chirp[k] for k in range(n)]


def primes_upto(n: int) -> list[int]:
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\0\0"
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return [i for i in range(n + 1) if s[i]]


def longest_repeat(e: list[int]) -> int:
    """Largest L such that some length-L cyclic factor of e occurs at two different positions."""
    K = len(e)
    ee = e + e
    base, mod = 5, (1 << 61) - 1

    def has(L: int) -> bool:
        h = 0
        for t in range(L):
            h = (h * base + ee[t]) % mod
        top = pow(base, L - 1, mod)
        seen = {h: [0]}
        for i in range(1, K):
            h = ((h - ee[i - 1] * top) * base + ee[i + L - 1]) % mod
            if h in seen:
                for j in seen[h]:
                    if ee[j : j + L] == ee[i : i + L]:
                        return True
                seen[h].append(i)
            else:
                seen[h] = [i]
        return False

    lo, hi = 0, K - 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if has(mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


def main() -> None:
    K, S = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (190537, 301994)
    pmax = int(sys.argv[3]) if len(sys.argv) > 3 else 3_000_000
    sh = Shape(K, S)
    lam = sh.lam
    xmax = 4 * K / (3 * abs(lam))
    need_gm = math.exp((K * math.log(3) + math.log(abs(math.expm1(lam))) - (K - 1) * math.log(2)) / K)
    print(f"shape ({K},{S}) Lambda={lam:.4e} u={sh.u}; d=1 size 4K/(3 Lambda)={xmax:.3e}, C1 needs rep <= {math.log(4 * xmax, 3):.1f};"
          f" C3 needs GM >= {need_gm:.6f}")
    ps = [p for p in primes_upto(pmax) if p > 3 and pow(2, S, p) == pow(3, K, p)]
    print(f"primes p <= {pmax} dividing c = 2^S - 3^K: {ps}")
    # validation of the DFT on the constant word: prod_k |Fhat(k)| = 2^(1-K)
    t0 = time.time()
    ones = dft_any([2.0 ** (-j / K) for j in range(K)])
    s1 = sum(math.log(abs(z)) for z in ones)
    print(f"DFT check, constant word: sum log|Fhat| = {s1:.6f}, exact (1-K) ln 2 = {(1 - K) * math.log(2):.6f}  ({time.time() - t0:.0f} s)")
    words: list[tuple[str, list[int]]] = []
    for band in (1.0, 4.0):
        for seed in (0, 1):
            words.append((f"family B={band:g} seed {seed}", family.sample(sh, band, seed)[0]))
    for band in (1.0, 3.0, 6.0):
        for seed in (0, 1):
            words.append((f"steered band {band:g} seed {seed}", sh.greedy_word(seed, band)))
    print("word | admissible | sw/K | rep | GM | log10 of |Norm|/c | primes of c dividing N(f)")
    for name, f in words:
        F = sh.by_rank(f)
        h = [2 - v for v in f]
        e = [sh.w[i] + h[i] - h[(i + 1) % K] for i in range(K)]
        rep = longest_repeat(e)
        fh = dft_any([F[j] * 2.0 ** (-j / K) for j in range(K)])
        slog = sum(math.log(abs(z)) for z in fh)
        gm = math.exp(slog / K)
        lognorm_over_c = ((K - 1) * math.log(2) + slog - (K * math.log(3) + math.log(abs(math.expm1(lam))))) / math.log(10)
        hit = []
        for p in ps:
            acc, p2, prev = 0, 1, 0
            for i in range(K):
                if sh.fl[i] != prev:
                    p2 = p2 * pow(2, sh.fl[i] - prev, p) % p
                    prev = sh.fl[i]
                acc = (3 * acc + p2 * f[i]) % p
            # rank form: N = t^(S(K-1)) sum_j F(j) t^(-j), t = 3^u 2^(-v), uS = 1 + vK
            v = (sh.u * S - 1) // K
            t = pow(3, sh.u, p) * pow(pow(2, v, p), -1, p) % p
            ti = pow(t, -1, p)
            acc2, tp = 0, 1
            for j in range(K):
                acc2 = (acc2 + F[j] * tp) % p
                tp = tp * ti % p
            acc2 = acc2 * pow(t, S * (K - 1), p) % p
            assert acc == acc2, (p, acc, acc2)
            if acc == 0:
                hit.append(p)
        print(f"{name} | {sh.admissible(f)} | {sh.switches(f) / K:.4f} | {rep} | {gm:.3f} | {lognorm_over_c:.1f} | {hit}", flush=True)


if __name__ == "__main__":
    main()
