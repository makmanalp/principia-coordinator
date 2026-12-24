"""3x+c worlds (CONTROLS row 1): actual integer cycles of 3x+c with three-level rank coordinates (stdlib, exact).

For a pattern e_0..e_{K-1} (sum S, gcd(S,K)=1, 2^S > 3^K), x_0 = sum_t 3^(K-1-t) 2^(A_t), c = 2^S - 3^K, reduced by
gcd. Rank coordinates as in n-25d9732e9b section 2 (rotated so min(i sigma - A_i) = 0 at i = 0), requiring W < 3.
Checks per world: recurrence 2^b E_T = 3E + cC (exact), D > 0, step (a) [regular j, E_T = 0 => E_j = 0],
step (c) zero test, step (b) no jump, conclusion E > 0, and zeros at exceptional ranks vs condition (1).
"""

import random
from fractions import Fraction
from math import gcd


def world(e: list[int]) -> dict | None:
    K = len(e)
    S = sum(e)
    if gcd(S, K) != 1 or 2**S <= 3**K:
        return None
    A = [0]
    for t in e:
        A.append(A[-1] + t)
    v = [Fraction(i * S, K) - A[i] for i in range(K)]
    i0 = min(range(K), key=lambda i: v[i])
    e = e[i0:] + e[:i0]
    A = [0]
    for t in e:
        A.append(A[-1] + t)
    v = [Fraction(i * S, K) - A[i] for i in range(K)]
    W = max(v)
    if W >= 3:
        return None
    c = 2**S - 3**K
    x0 = sum(3 ** (K - 1 - t) * 2 ** A[t] for t in range(K))
    xs = [x0]
    for i in range(K - 1):
        n = 3 * xs[-1] + c
        assert n % 2 ** e[i] == 0 and (n >> e[i]) % 2 == 1
        xs.append(n >> e[i])
    assert (3 * xs[-1] + c) == xs[0] * 2 ** e[-1]
    g = gcd(c, *xs)
    c //= g
    xs = [x // g for x in xs]
    F = [0] * K
    Y = [0] * K
    for i in range(K):
        j = i * S % K
        h = (i * S) // K - A[i]
        assert 0 <= h <= 2
        F[j] = 2 ** (2 - h)
        Y[j] = F[j] * xs[i]
    Fe = F + [2 * f for f in F] + [4 * f for f in F]
    Ye = Y + [2 * y for y in Y] + [4 * y for y in Y]
    D = [Ye[j + 1] - Ye[j] for j in range(2 * K + 2)]
    E = [D[j + 1] - D[j] for j in range(2 * K + 1)]
    hts = [2 - (f.bit_length() - 1) for f in F]
    J = max([j for j in range(K) if hts[j] == 2], default=0)
    return dict(K=K, S=S, c=c, W=W, F=F, Fe=Fe, Ye=Ye, D=D, E=E, J=J, xs=xs)


def analyse(w: dict) -> dict:
    K, S, c, Fe, D, E, J = w["K"], w["S"], w["c"], w["Fe"], w["D"], w["E"], w["J"]
    out = dict(rec_bad=0, D_nonpos=0, a_bad=0, zero_bad=0, jump=0, E_nonpos=0, exc_zero=0, exc_zero_with1=0)
    if J >= K - 2:
        out["skip"] = 1
        return out
    exc = set([K - 2, K - 1] + list(range(J + 1)))
    for j in range(K):
        T = (j + S) % K
        b = (j + S) // K
        C = Fe[j] - 2 * Fe[j + 1] + Fe[j + 2]
        if 2**b * E[T] != 3 * E[j] + c * C:
            out["rec_bad"] += 1
        regular = j not in exc
        if regular and E[T] == 0 and E[j] != 0:
            out["a_bad"] += 1
        if E[j] == 0 and E[T] > 0 and regular:
            out["zero_bad"] += 1
        if E[j] < 0 and E[T] > 0:
            out["jump"] += 1
            out.setdefault("jump_wit", (j, E[j], T, E[T], (Fe[j], Fe[j + 1], Fe[j + 2]), b, c))
        if D[j] <= 0:
            out["D_nonpos"] += 1
        if E[j] <= 0:
            out["E_nonpos"] += 1
    maxD = max(D[:K])
    L = 0
    while 3**L <= maxD:
        L += 1
    cond1 = all(min(l * S % K, K - l * S % K) > J + 2 for l in range(1, L + 1)) and L < K
    for e in exc:
        if E[e] == 0:
            out["exc_zero"] += 1
            if cond1:
                out["exc_zero_with1"] += 1
    out["cond1"] = cond1
    out["L"] = L
    return out


def main() -> None:
    rng = random.Random(406)
    tot: dict = {}
    n = 0
    wit = None
    cond1_worlds = 0
    for K in range(5, 41):
        S0 = int(K * 1.5849625007211562) + 1
        for S in (S0, S0 + 1):
            if gcd(S, K) != 1:
                continue
            for _ in range(60):
                ones = 2 * K - S
                twos = S - K
                if ones < 0:
                    continue
                e = [1] * ones + [2] * twos
                if rng.random() < 0.3 and ones >= 2:
                    e = [1] * (ones + 1) + [2] * (twos - 2) + [3] if twos >= 2 else e
                rng.shuffle(e)
                w = world(e)
                if w is None:
                    continue
                r = analyse(w)
                if r.get("skip"):
                    continue
                n += 1
                cond1_worlds += r["cond1"]
                for k, val in r.items():
                    if isinstance(val, int) and not isinstance(val, bool) and k != "L":
                        tot[k] = tot.get(k, 0) + val
                if "jump_wit" in r and wit is None:
                    wit = r["jump_wit"]
    print("worlds (cycles of 3x+c with W<3, J<K-2):", n, " with condition (1) satisfied:", cond1_worlds)
    print("totals over all ranks:", tot)
    print("first no-jump witness (j, E_j, Tj, E_Tj, letters, b, c):", wit)


if __name__ == "__main__":
    main()
