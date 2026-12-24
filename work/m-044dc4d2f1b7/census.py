"""Census of two-level coprime-clock 3x+d cycles: J of n-a7c37eea63 (2), band value, window patterns.

Stdlib only. Usage: python3 -I census.py DMAX XMAX  (writes a table to stdout).
Definitions follow TwoLevelSetup / TwoLevelWindowCycle / TwoLevelZeroCount (ranks j = iS mod K).
"""

from __future__ import annotations

import math
import sys
from math import gcd


def odd_step(x: int, d: int) -> tuple[int, int]:
    y = 3 * x + d
    e = (y & -y).bit_length() - 1
    return y >> e, e


def find_cycles(d: int, xmax: int, cap: int = 4000, vcap: int = 10**13) -> list[list[int]]:
    seen_min: set[int] = set()
    done: set[int] = set()
    out: list[list[int]] = []
    for x0 in range(1, xmax + 1, 2):
        if gcd(x0, d) != 1:
            continue
        pos: dict[int, int] = {}
        traj: list[int] = []
        x = x0
        ok = False
        for _ in range(cap):
            if x in pos:
                ok = True
                break
            if x in done:
                break
            if x > vcap:
                break
            pos[x] = len(traj)
            traj.append(x)
            x, _e = odd_step(x, d)
        done.update(traj)
        if not ok:
            continue
        cyc = traj[pos[x]:]
        mn = min(cyc)
        if mn in seen_min:
            continue
        seen_min.add(mn)
        k = cyc.index(mn)
        out.append(cyc[k:] + cyc[:k])
    return out


def two_level(cyc: list[int], d: int) -> dict | None:
    K = len(cyc)
    es = [odd_step(x, d)[1] for x in cyc]
    S = sum(es)
    if gcd(S, K) != 1 or K < 3:
        return None
    t = [0]
    for e in es[:-1]:
        t.append(t[-1] + e)
    V = [i * S - K * t[i] for i in range(K)]  # K * v_i
    r = min(range(K), key=lambda i: V[i])
    # rotate so that v-min is at index 0
    xs = cyc[r:] + cyc[:r]
    es = es[r:] + es[:r]
    t = [0]
    for e in es[:-1]:
        t.append(t[-1] + e)
    V = [i * S - K * t[i] for i in range(K)]
    assert min(V) == 0 == V[0]
    if max(V) >= 2 * K:
        return None
    h = [v // K for v in V]
    return {"K": K, "S": S, "x": xs, "e": es, "t": t, "h": h, "V": V}


def J_bounds(t: list[int], K: int, S: int) -> tuple[int, int]:
    def A(n: int) -> int:
        q, rr = divmod(n, K)
        return t[rr] + q * S

    M = [[min(A(i + a) - A(i + b) for i in range(K)) for b in range(K)] for a in range(K)]
    # incompatibility: max - min of Delta > 2
    def compat(a: int, b: int) -> bool:
        return (-M[b][a]) - M[a][b] <= 2

    def feasible(cls: list[int]) -> bool:
        n = len(cls)
        dist = [[0 if p == q else M[cls[q]][cls[p]] + 1 for q in range(n)] for p in range(n)]
        # dist[p][q]: a_q - a_p <= w ; Floyd-Warshall negative cycle check
        for k in range(n):
            dk = dist[k]
            for p in range(n):
                dpk = dist[p][k]
                dp = dist[p]
                for q in range(n):
                    if dpk + dk[q] < dp[q]:
                        dp[q] = dpk + dk[q]
        return all(dist[p][p] >= 0 for p in range(n))

    classes: list[list[int]] = []
    for s in range(K):
        for c in classes:
            if all(compat(s, u) for u in c) and feasible(c + [s]):
                c.append(s)
                break
        else:
            classes.append([s])
    # greedy clique of pairwise incompatible shifts
    best = 0
    for start in range(K):
        cl = [start]
        for s in range(K):
            if s != start and all(not compat(s, u) for u in cl):
                cl.append(s)
        best = max(best, len(cl))
    return best, len(classes)


def windows(info: dict, d: int) -> dict:
    K, S, xs, h = info["K"], info["S"], info["x"], info["h"]
    rank = [(i * S) % K for i in range(K)]
    Y = [0] * K
    F = [0] * K
    for i in range(K):
        Y[rank[i]] = 2 ** (1 - h[i]) * xs[i]
        F[rank[i]] = 2 ** (1 - h[i])
    Yx = Y + [2 * Y[0], 2 * Y[1]]
    D = [Yx[j + 1] - Yx[j] for j in range(K + 1)]  # D[K] = 2 D[0]
    E = [D[j + 1] - D[j] for j in range(K)]
    Fx = F + [2 * F[0]]
    dF = [Fx[r + 1] - Fx[r] for r in range(K)]
    convex = all(x >= 0 for x in E)
    zeros = sum(1 for x in E if x == 0)
    D0 = D[0]
    rng = max(D[:K]) - min(D[:K])
    n0 = 1
    while 3**n0 <= rng:
        n0 += 1
    res = {}
    for n in sorted({1, 2, 3, n0}):
        pats: dict[tuple, list[int]] = {}
        retained = 0
        for e in range(K):
            backs = [(e - m * S) % K for m in range(1, n + 1)]
            if (K - 1) in backs:
                continue
            retained += 1
            cnt = sum(1 for m in range(1, n + 1) if (m * S) % K <= e)
            key = (cnt, tuple(dF[b] for b in backs))
            pats.setdefault(key, []).append(e)
        resid_ok = all(len({D[e] % 3**n for e in v}) == 1 for v in pats.values())
        res[n] = (retained, len(pats), resid_ok)
    return {"convex": convex, "zeros": zeros, "D0": D0, "rng": rng, "n0": n0, "pat": res}


def main() -> None:
    dmax, xmax = int(sys.argv[1]), int(sys.argv[2])
    print("d K S m L2 hones eta_rank J_lo J_greedy Jband convex zerosE D0 n0 retained/patterns@n0 resid_ok KLam")
    for d in range(1, dmax + 1, 2):
        if d % 3 == 0:
            continue
        for cyc in find_cycles(d, xmax if d < 61 else xmax // 3):
            info = two_level(cyc, d)
            if info is None:
                continue
            K, S, h = info["K"], info["S"], info["h"]
            if sum(h) == 0:
                continue  # one-level (mechanical) cycle
            ranks1 = [(i * S) % K for i in range(K) if h[i] == 1]
            top = max(ranks1)
            eta_num = K - top  # eta = 1 - top/K = (K-top)/K ; J_band = ceil(2/eta)
            jband = -(-2 * K // eta_num)
            jlo, jgr = J_bounds(info["t"], K, S)
            w = windows(info, d)
            m = min(info["x"])
            klam = K * (S * math.log(2) - K * math.log(3))
            rp = w["pat"][w["n0"]]
            print(d, K, S, m, max(info["x"]) / m, sum(h), f"{eta_num}/{K}", jlo, jgr, jband,
                  w["convex"], w["zeros"], w["D0"], w["n0"], f"{rp[0]}/{rp[1]}", all(v[2] for v in w["pat"].values()),
                  f"{klam:.4f}", flush=True)


if __name__ == "__main__":
    main()
