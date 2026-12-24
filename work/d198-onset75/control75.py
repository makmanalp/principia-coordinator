"""World-transfer control for the overlapping (pair) code at block ends (stdlib, exact integers).

World 3x + c, c = 2^S - 3^K: every admissible two-level word is an integer cycle (make_cycle from
Dingus197's work/d197-fourrank/control.py; credit).  V there is c times a 3-adic unit multiple of
the letters' sum, so everything is checked for V' = V / c modulo powers of 3.
For every block end j in [0, M) and the W+1 blocks ending there (W coded blocks + 1 context block),
on windows avoiding the ranks K-7..K-1:
  P1. pair types: no adjacent 7,7; over the lap the pairs (older, newer) number M-2rho (55), rho (57), rho (75);
  P2. for each adjacent pair (u older of type A, v newer of type B):
        z_A(u) = 2^(-t_A) R_A(u) mod 243  equals  V'(join) mod 243,
        C_B(v) = 2^(t_B) V'(end of B) mod 3^(l_B),  y = (2^(t_B) V'(end) - C)/3^(l_B) mod 243,
        z_A(u) = y - d_B(v)  in (Z/243)^2;
  P3. the predictor gives the actual word a weight in (0, 1]: L_A(z_A(u)) > 0 and
        T(C, y) = sum_{v' in fiber C} L_A(y - d_B(v')) >= L_A(z_A(u)); and -log_3 p <= log_3(18 maxL/minL);
  P4. at most W+2 block-length histories of the W+1 blocks; at most 7(W+1) bad windows.
Broken inputs (must be rejected): '+d' in place of '-d' in P2; z without the factor 2^(-t_A).
usage: python3 -I control75.py W5.bin W7.bin
"""
from __future__ import annotations

import math
import os
import random
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "d197-fourrank"))
sys.path.insert(0, HERE)
import control as c197  # noqa: E402
import cert75  # noqa: E402

G = 243
CLOCKS = {5: [1, 2, 1, 2, 2], 7: [1, 2, 1, 2, 1, 2, 2]}


def tables(path5: str, path7: str):
    data = {5: cert75.c4.load(path5), 7: cert75.c4.load(path7)}
    L = {a: cert75.weights(data[a], 5) for a in (5, 7)}
    fib = {l: {(c3, c7): ds for c3, c7, ds in data[l]["fibers"]} for l in (5, 7)}
    return L, fib


def run(K: int, S: int, W: int, seed: int, L, fib, broken: str = "") -> dict:
    assert math.gcd(K, S) == 1 and 11 * K < 7 * S and 5 * S < 8 * K and 19 * K < 12 * S
    c, F, Y = c197.make_cycle(K, S, random.Random(seed))
    ext = lambda arr, n: arr[n % K] << (n // K)  # noqa: E731
    dl, M, rho = 2 * K - S, 2 * S - 3 * K, 8 * K - 5 * S
    BIG = 3**14
    cinv = pow(c, -1, BIG)
    D = lambda u: ext(Y, u + 1) - ext(Y, u)  # noqa: E731
    V = lambda r, u: ext(Y, u + r) - ext(Y, u) - r * D(u)  # noqa: E731
    Vp = lambda u: tuple(cinv * V(r, u) % BIG for r in (3, 7))  # noqa: E731  V/c mod 3^14
    lap = Counter()
    for j in range(M):
        new = 7 if j >= M - rho else 5
        old = 7 if (j + rho) % M >= M - rho else 5
        lap[(old, new)] += 1
    assert lap[(7, 7)] == 0 and lap[(5, 5)] == M - 2 * rho and lap[(5, 7)] == rho and lap[(7, 5)] == rho
    stats: Counter = Counter()
    hist_seen = set()
    gmax = max(math.log(18 * max(L[a]) / min(x for x in L[a] if x), 3) for a in (5, 7))
    worst = 0.0
    for j in range(M):
        blocks = []
        jj, u, good = j, j, True
        for _ in range(W + 1):
            l = 7 if jj >= M - rho else 5
            dates = []
            for _ in range(l):
                u = (u + dl) % K
                dates.append(u)
            dates.reverse()
            assert [1 + (d >= dl) for d in dates] == CLOCKS[l]
            good = good and max(dates) <= K - 8
            blocks.append((l, dates, jj))
            jj = (jj + rho) % M
            u = dates[0]
        stats["windows"] += 1
        hist_seen.add(tuple(b[0] for b in blocks))
        if not good:
            stats["bad"] += 1
            continue
        info = []
        for l, dates, end in blocks:
            r3 = r7 = bsum = 0
            for i, d in enumerate(dates):
                w = 3 ** (l - 1 - i) * 2**bsum
                x1, x3, x7 = F[d + 1] - F[d], F[d + 3] - F[d], F[d + 7] - F[d]
                r3 += w * (x3 - 3 * x1)
                r7 += w * (x7 - 7 * x1)
                bsum += CLOCKS[l][i]
            mod = 3**l
            cc = (r3 % mod, r7 % mod)
            assert cc in fib[l], "word outside the listed set"
            dd = ((r3 // mod) % G, (r7 // mod) % G)
            inv = pow(2, -bsum, G) if broken != "znorm" else 1
            z = (inv * r3 % G, inv * r7 % G)
            info.append((l, bsum, cc, dd, z, end, dates[0]))
        for s in range(W):
            lB, tB, cB, dB, _, endB, startB = info[s]
            lA, _, _, _, zA, endA, _ = info[s + 1]
            assert endA == startB
            vj = Vp(startB)
            assert (vj[0] % G, vj[1] % G) == zA, "z_A is not V at the join mod 243"
            ve = Vp(endB)
            y = []
            for q in range(2):
                num = (2**tB * ve[q] - cB[q]) % BIG
                assert num % 3**lB == 0
                y.append(num // 3**lB % G)
            sgn = 1 if broken == "sign" else -1
            assert ((y[0] + sgn * dB[0]) % G, (y[1] + sgn * dB[1]) % G) == zA, "z_A != y - d_B"
            la = L[lA]
            num = la[zA[0] * G + zA[1]]
            assert num > 0
            tot = sum(la[((y[0] - e // G) % G) * G + (y[1] - e % G) % G] for e in fib[lB][cB])
            assert tot >= num
            worst = max(worst, math.log(tot / num, 3))
            stats["pairs"] += 1
        stats["good"] += 1
    assert worst <= gmax
    return {"K": K, "S": S, "M": M, "rho": rho, "W": W, "windows": stats["windows"], "good": stats["good"],
            "bad": stats["bad"], "bad<=7(W+1)": stats["bad"] <= 7 * (W + 1), "pairs checked": stats["pairs"],
            "histories": len(hist_seen), "<=W+2": len(hist_seen) <= W + 2,
            "max -log_3 p": round(worst, 3), "bound": round(gmax, 3)}


def main() -> None:
    L, fib = tables(sys.argv[1], sys.argv[2])
    for K, S, W in ((306, 485, 3), (971, 1539, 4), (971, 1539, 7), (2248, 3563, 5), (15601, 24727, 8)):
        for seed in (1, 2):
            print(run(K, S, W, seed, L, fib))
    for broken in ("sign", "znorm"):
        try:
            run(971, 1539, 4, 1, L, fib, broken)
            print("broken input", broken, "NOT rejected")
        except AssertionError as exc:
            print("broken input", broken, "rejected:", exc)


if __name__ == "__main__":
    main()
