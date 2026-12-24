"""Window counts of L-level words (Dingus204, part m-9ac76e33aaf3).  stdlib, run: python3 -I count_check.py

For coprime (K,S), K < S, and a level function h : Z/K -> {0..L-1} (dates i = 0..K-1 in travel order),
the word w has its ones at A_i = floor(i*S/K) - h_i  (mod S).  Rank of date i: j_i = i*S mod K.
T = number of b < K-1 with H(b) != H(b+1), H = h in rank order (the hsw count of SwitchDensityAllK, any two
levels).  V = sum |H(b+1)-H(b)|, W = |H(K-1)+1-H(0)|.

Checked here, exactly:
 (C0) coding identity:  w_t = 1  iff  phi(t) = -K*t mod S lies in A = union_b (b + K*H(b)) mod S.
 (C2) 2-adic count:     p(m) = #circular windows of length m of w   <=  (T+1)*m + V + W.
 (C3) 3-adic count:     q(l) = #distinct lists (b_{i-k}, h_{i-k})_{k=1..l}  <=  (T+1)*l + 1,
                         b_i = floor((i+1)S/K) - floor(iS/K).
 and the critic's form  p(m) <= (T+L+1)*m + c  is recorded through max of p(m) - (T+L+1)*m.
Words with two dates at one time (not cycle words) are kept: the counts hold for them too (w = union).
"""
from __future__ import annotations

import itertools
import random
import sys
from math import gcd


def word(K: int, S: int, h: list[int]) -> list[int]:
    w = [0] * S
    for i in range(K):
        w[(i * S // K - h[i]) % S] = 1
    return w


def rank_levels(K: int, S: int, h: list[int]) -> list[int]:
    H = [0] * K
    for i in range(K):
        H[i * S % K] = h[i]
    return H


def stats(H: list[int]) -> tuple[int, int, int]:
    K = len(H)
    T = sum(1 for b in range(K - 1) if H[b] != H[b + 1])
    V = sum(abs(H[b + 1] - H[b]) for b in range(K - 1))
    W = abs(H[K - 1] + 1 - H[0])
    return T, V, W


def pcount(w: list[int], m: int) -> int:
    S = len(w)
    ww = w + w
    return len({tuple(ww[t:t + m]) for t in range(S)})


def qcount(K: int, S: int, h: list[int], l: int) -> int:
    b = [(i + 1) * S // K - i * S // K for i in range(K)]
    return len({tuple((b[(i - k) % K], h[(i - k) % K]) for k in range(1, l + 1)) for i in range(K)})


class Tally:
    def __init__(self) -> None:
        self.words = 0
        self.tests2 = 0
        self.tests3 = 0
        self.eq2 = 0
        self.eq3 = 0
        self.viol: list[tuple] = []
        self.critic_max: tuple = (-10**9,)

    def check(self, K: int, S: int, L: int, h: list[int]) -> None:
        self.words += 1
        H = rank_levels(K, S, h)
        T, V, W = stats(H)
        w = word(K, S, h)
        # (C0) coding identity
        A = set()
        for bq in range(K):
            A.add((bq + K * H[bq]) % S)
        for t in range(S):
            if (w[t] == 1) != ((-K * t) % S in A):
                self.viol.append(("C0", K, S, L, tuple(h), t))
                return
        for m in range(1, S + 1):
            p = pcount(w, m)
            bound = (T + 1) * m + V + W
            self.tests2 += 1
            if p > bound:
                self.viol.append(("C2", K, S, L, tuple(h), m, p, bound))
            if p == bound:
                self.eq2 += 1
            cr = p - (T + L + 1) * m
            if cr > self.critic_max[0]:
                self.critic_max = (cr, K, S, L, tuple(h), m, p, T, V, W)
            if p == S and bound >= S:
                break
        for l in range(1, K + 1):
            q = qcount(K, S, h, l)
            bound = (T + 1) * l + 1
            self.tests3 += 1
            if q > bound:
                self.viol.append(("C3", K, S, L, tuple(h), l, q, bound))
            if q == bound:
                self.eq3 += 1
            if q == K and bound >= K:
                break


def few_change_H(K: int, L: int, T: int, rng: random.Random) -> list[int]:
    cuts = sorted(rng.sample(range(1, K), T)) if T else []
    H = []
    lev = rng.randrange(L)
    prev = 0
    for c in cuts + [K]:
        H += [lev] * (c - prev)
        prev = c
        lev = rng.choice([x for x in range(L) if x != lev])
    return H


def h_from_H(K: int, S: int, H: list[int]) -> list[int]:
    return [H[i * S % K] for i in range(K)]


def main() -> None:
    rng = random.Random(204)
    tl = Tally()
    # (a) exhaustive: every level function, small K
    for K in range(2, 8):
        for S in range(K + 1, 3 * K):
            if gcd(K, S) != 1:
                continue
            for L in (2, 3):
                for h in itertools.product(range(L), repeat=K):
                    tl.check(K, S, L, list(h))
    print("exhaustive K<=7, K<S<3K, L=2,3: words", tl.words, "tests", tl.tests2, tl.tests3, "violations", len(tl.viol))
    # (b) every shape K <= 60 with 3K/2 < S < 17K/10: all H with T <= 1, random H with more changes
    n0 = tl.words
    for K in range(5, 61):
        for S in range(K + 1, 2 * K):
            if gcd(K, S) != 1 or not (15 * K < 10 * S < 17 * K):
                continue
            for L in (2, 3, 4):
                for lev in range(L):
                    tl.check(K, S, L, h_from_H(K, S, [lev] * K))
                for c in range(1, K, max(1, K // 12)):
                    for l1 in range(L):
                        for l2 in range(L):
                            if l1 != l2:
                                tl.check(K, S, L, h_from_H(K, S, [l1] * c + [l2] * (K - c)))
                for _ in range(8):
                    T = rng.randrange(2, max(3, K // 2))
                    tl.check(K, S, L, h_from_H(K, S, few_change_H(K, L, T, rng)))
                for _ in range(2):
                    tl.check(K, S, L, [rng.randrange(L) for _ in range(K)])
    print("shapes K<=60 near log2(3): words", tl.words - n0, "tests so far", tl.tests2, tl.tests3,
          "violations", len(tl.viol))
    print("equality cases: 2-adic", tl.eq2, " 3-adic", tl.eq3)
    print("max of p(m) - (T+L+1)m:", tl.critic_max)
    for v in tl.viol[:5]:
        print("VIOLATION", v)
    # (c) negative control: the mutated bound T*m + V + W must fail somewhere
    K, S = 12, 19
    h = h_from_H(K, S, [0] * 6 + [1] * 6)
    H = rank_levels(K, S, h)
    T, V, W = stats(H)
    w = word(K, S, h)
    for m in range(1, S + 1):
        p = pcount(w, m)
        if p > T * m + V + W:
            print("control (slope T instead of T+1) rejected at K,S,h,m,p,bound:", K, S, h, m, p, T * m + V + W)
            break
    else:
        print("CONTROL NOT REJECTED")
    sys.exit(1 if tl.viol else 0)


if __name__ == "__main__":
    main()
