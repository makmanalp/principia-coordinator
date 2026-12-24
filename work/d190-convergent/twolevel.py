"""Two-level words at a coprime shape (K, S): exact integer machinery (stdlib).

Dates i = 0..K-1, clock w_i = floor((i+1)S/K) - floor(iS/K) in {1,2}, rank r_i = iS mod K.
A word is f_i in {1,2} by date (f = 2^(1-h)); admissible iff no date has w_i = 1 and
(f_i, f_{i+1}) = (2,1) (cyclically), i.e. every exponent e_i = w_i + h_i - h_{i+1} >= 1.
With c = 2^S - 3^K (either sign) the integers Yc(date i) defined by
    Yc(0) = N(f) = sum_i 3^(K-1-i) 2^floor(iS/K) f_i,   2^(w_i) Yc(i+1) = 3 Yc(i) + c f_i
are the rank values Y = f * x of the two-level cycle of x -> (3x + c)/2^e; the 3x+1-normalised
rational solution is Yc / c.  E = second difference of Y in rank order (Y(K) = 2Y(0), ...).
"""
from __future__ import annotations

import math
import random


class Shape:
    def __init__(self, K: int, S: int) -> None:
        assert math.gcd(K, S) == 1 and K < S < 2 * K
        self.K, self.S = K, S
        self.c = (1 << S) - 3**K
        self.fl = [i * S // K for i in range(K + 1)]
        self.w = [self.fl[i + 1] - self.fl[i] for i in range(K)]
        self.rank = [i * S % K for i in range(K)]
        self.date = [0] * K
        for i, r in enumerate(self.rank):
            self.date[r] = i
        self.u = pow(S, -1, K) if K > 1 else 0  # rank + 1 = date + u
        self.lam = S * math.log(2) - K * math.log(3)

    def admissible(self, f: list[int]) -> bool:
        K, w = self.K, self.w
        return all(not (w[i] == 1 and f[i] == 2 and f[(i + 1) % K] == 1) for i in range(K))

    def by_rank(self, f: list[int]) -> list[int]:
        return [f[self.date[r]] for r in range(self.K)]

    def horner(self, g: list[int]) -> int:
        """sum_i 3^(K-1-i) 2^fl[i] g_i for a date-indexed integer list g."""
        acc = 0
        fl = self.fl
        for i in range(self.K):
            acc = 3 * acc + (g[i] << fl[i])
        return acc

    def lap(self, start: int, g: list[int]) -> tuple[int, int, int, bool]:
        """Run V(i+1) = (3V(i) + c g_i) / 2^w_i once round; return (min, #zeros, #negatives, ok)."""
        c, w = self.c, self.w
        cg = {t: c * t for t in range(-8, 9)}
        v = start
        vmin, zeros, neg, ok = v, 0, 0, True
        for i in range(self.K):
            if v < vmin:
                vmin = v
            if v == 0:
                zeros += 1
            elif v < 0:
                neg += 1
            t = 3 * v + cg[g[i]]
            if t & ((1 << w[i]) - 1):
                ok = False
            v = t >> w[i]
        return vmin, zeros, neg, ok and v == start

    def certificate(self, f: list[int]) -> dict[str, object]:
        """Exact signs of Y, D, E over all ranks for the cycle of the word f."""
        K = self.K
        F = self.by_rank(f)
        Fx = F + [2 * F[0], 2 * F[1 % K], 2 * F[2 % K]]  # extended F(K), F(K+1), F(K+2)
        d1 = [Fx[r + 1] - Fx[r] for r in range(K + 2)]
        d2 = [d1[r + 1] - d1[r] for r in range(K + 1)]
        gD = [d1[self.rank[i]] for i in range(K)]
        gE = [d2[self.rank[i]] for i in range(K)]
        out: dict[str, object] = {}
        for name, g in (("Y", f), ("D", gD), ("E", gE)):
            start = self.horner(g)
            vmin, zeros, neg, ok = self.lap(start, g)
            out[name] = (zeros, neg, ok, start)
        return out

    def switches(self, f: list[int]) -> int:
        F = self.by_rank(f)
        return sum(1 for r in range(self.K - 1) if F[r] != F[r + 1])

    def window_count(self, f: list[int], n: int) -> tuple[int, int]:
        """P(n): distinct lists (dF at the n ranks before an endpoint, in travel order),
        over endpoints whose n back-steps avoid the seam rank K-1.  Returns (P, #endpoints)."""
        K, u = self.K, self.u
        delta = [f[(j + u) % K] - f[j] for j in range(K)]  # dF at the rank of date j
        seam = self.date[K - 1]
        seen: set[int] = set()
        ends = 0
        for i in range(K):
            code = 0
            bad = False
            for m in range(1, n + 1):
                j = (i - m) % K
                if j == seam:
                    bad = True
                    break
                code = code * 3 + delta[j] + 1
            if not bad:
                ends += 1
                seen.add(code)
        return len(seen), ends

    def greedy_word(self, seed: int, band: float | None) -> list[int]:
        """Admissible word; with a band, the weighted walk W = sum 2^(-r_i/K) (f_i - 3/2) is steered
        to |W| <= band at every free date (band None: uniform free choices, no steering)."""
        rng = random.Random(seed)
        K, w, rank = self.K, self.w, self.rank
        f = [2] * K
        walk = 0.5
        for i in range(1, K):
            g = 2.0 ** (-rank[i] / K)
            if w[i - 1] == 1 and f[i - 1] == 2:
                v = 2
            elif band is not None and walk > band:
                v = 1
            elif band is not None and walk < -band:
                v = 2
            else:
                v = 1 + rng.getrandbits(1)
            f[i] = v
            walk += g * (v - 1.5)
        return f

    def beta_range(self, f: list[int]) -> tuple[float, float]:
        """Float min/max over dates of Phi_{i+u} - Phi_i, Phi = u-window sums of 2^(-r/K) f (the balance term)."""
        K, u = self.K, self.u
        phi = [2.0 ** (-self.rank[i] / K) * f[i] for i in range(K)]
        pre = [0.0]
        for x in phi + phi + phi:
            pre.append(pre[-1] + x)
        vals = [(pre[i + 2 * u] - pre[i + u]) - (pre[i + u] - pre[i]) for i in range(K)]
        return min(vals), max(vals)
