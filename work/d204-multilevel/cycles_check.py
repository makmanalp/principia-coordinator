"""Core inequality on real cycles of 3x+d (Dingus204, part m-9ac76e33aaf3).  stdlib: python3 -I cycles_check.py [DMAX] [XMAX]

For every cycle of x -> (3x+d)/2^e on positive odd integers found from seeds x <= XMAX (d odd, 3 !| d, d <= DMAX),
with K >= 2 odd states, S halvings, gcd(S,K) = 1, and for EVERY choice of the starting odd state:
  A_i = time of the i-th odd step,  g_i = floor(i*S/K) - A_i,  h_i = g_i - min g,  L = max h + 1,
  rank j_i = i*S mod K,  T, V, W as in count_check.py.
Checks (exact integers):
 (K3) with l = least l such that 3^l > max_i 2^(L-1-h_i) x_i :   K <= (T+1)*l + 1.
 (K2) with n = least n such that 2^n >= max shortcut state:        S <= (T+1)*n + V + W.
 (PK) peak:  2^S * Y^K < (3*Y + d*2^L)^K  for Y = 2^(L-1-h_i) x_i   (i.e. Y < d 2^L /(2^(S/K) - 3)), when 2^S > 3^K.
Negative controls:
 (N1) hypothesis mutated: l-1 in place of l  -> witnesses with K > (T+1)(l-1)+1 are printed.
 (N2) d = 1 formula in a d > 1 world: l1 = least l with 3^l >= 2^L*K/(3*Lambda) -> witnesses with K > (T+1)*l1+1.
"""
from __future__ import annotations

import sys
from math import gcd, log


def cycles_of(d: int, xmax: int) -> list[list[tuple[int, int]]]:
    """Cycles as lists of (odd state, e) in travel order."""
    seen: dict[int, int] = {}
    out = []
    for seed in range(1, xmax + 1, 2):
        x = seed
        path = []
        while x not in seen:
            seen[x] = seed
            path.append(x)
            y = 3 * x + d
            while y % 2 == 0:
                y //= 2
            x = y
        if seen[x] == seed and x in path:
            k = path.index(x)
            cyc = []
            for u in path[k:]:
                y = 3 * u + d
                e = 0
                while y % 2 == 0:
                    y //= 2
                    e += 1
                cyc.append((u, e))
            out.append(cyc)
    return out


def analyse(cyc: list[tuple[int, int]], r: int) -> tuple:
    K = len(cyc)
    xs = [cyc[(r + i) % K][0] for i in range(K)]
    es = [cyc[(r + i) % K][1] for i in range(K)]
    S = sum(es)
    A = [0] * K
    for i in range(1, K):
        A[i] = A[i - 1] + es[i - 1]
    g = [i * S // K - A[i] for i in range(K)]
    mn = min(g)
    h = [v - mn for v in g]
    L = max(h) + 1
    H = [0] * K
    for i in range(K):
        H[i * S % K] = h[i]
    T = sum(1 for b in range(K - 1) if H[b] != H[b + 1])
    V = sum(abs(H[b + 1] - H[b]) for b in range(K - 1))
    W = abs(H[K - 1] + 1 - H[0])
    return K, S, xs, es, h, L, T, V, W


def main() -> None:
    dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 999
    xmax = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    ncyc = nskip = ntests = 0
    viol = []
    best3 = (0.0,)
    best2 = (0.0,)
    n1 = []
    n2 = []
    levels: dict[int, int] = {}
    for d in range(1, dmax + 1, 2):
        if d % 3 == 0:
            continue
        for cyc in cycles_of(d, xmax):
            K = len(cyc)
            S = sum(e for _, e in cyc)
            if K < 2:
                continue
            if gcd(S, K) != 1:
                nskip += 1
                continue
            ncyc += 1
            # max shortcut state: (3x+d)/2 after each odd x
            M = max((3 * x + d) // 2 for x, _ in cyc)
            n = 0
            while 2 ** n < M:
                n += 1
            Lmin = None
            for r in range(K):
                K, S, xs, es, h, L, T, V, W = analyse(cyc, r)
                Lmin = L if Lmin is None else min(Lmin, L)
                ntests += 1
                Y = [2 ** (L - 1 - h[i]) * xs[i] for i in range(K)]
                Ymax = max(Y)
                l = 0
                while 3 ** l <= Ymax:
                    l += 1
                if K > (T + 1) * l + 1:
                    viol.append(("K3", d, xs[0], K, S, L, T, l))
                if S > (T + 1) * n + V + W:
                    viol.append(("K2", d, xs[0], K, S, L, T, n, V, W))
                ratio3 = K / ((T + 1) * l + 1)
                if ratio3 > best3[0]:
                    best3 = (ratio3, d, xs[0], K, S, L, T, l)
                ratio2 = S / ((T + 1) * n + V + W)
                if ratio2 > best2[0]:
                    best2 = (ratio2, d, xs[0], K, S, L, T, n, V, W)
                if K > (T + 1) * (l - 1) + 1 and len(n1) < 3:
                    n1.append((d, xs[0], K, S, L, T, l, Ymax))
                if 2 ** S > 3 ** K:
                    for y in Y:
                        if not 2 ** S * y ** K < (3 * y + d * 2 ** L) ** K:
                            viol.append(("PK", d, xs[0], K, S, L, y))
                    if d > 1:
                        lam = S * log(2) - K * log(3)
                        z1 = 2 ** L * K / (3 * lam)
                        l1 = 0
                        while 3 ** l1 < z1:
                            l1 += 1
                        if K > (T + 1) * l1 + 1 and len(n2) < 3:
                            n2.append((d, xs[0], K, S, L, T, l1))
            levels[Lmin] = levels.get(Lmin, 0) + 1
    print(f"d <= {dmax}, seeds <= {xmax}: cycles with K>=2 and gcd(S,K)=1: {ncyc} (gcd>1 skipped: {nskip}); "
          f"(cycle, start) tests: {ntests}; violations: {len(viol)}")
    print("cycles by least level count L over starts:", dict(sorted(levels.items())))
    print("tightest 3-adic K/((T+1)l+1): ratio,d,x0,K,S,L,T,l =", best3)
    print("tightest 2-adic S/((T+1)n+V+W): ratio,d,x0,K,S,L,T,n,V,W =", best2)
    print("control N1 (l-1): witnesses d,x0,K,S,L,T,l,Ymax:", n1)
    print("control N2 (d=1 formula in d>1 world): witnesses d,x0,K,S,L,T,l1:", n2)
    for v in viol[:5]:
        print("VIOLATION", v)
    sys.exit(1 if viol else 0)


if __name__ == "__main__":
    main()
