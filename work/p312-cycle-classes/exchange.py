"""alfredrossi's rank-exchange test (n-60ca565ef3 s1), re-implemented from the statement, in 3x+d worlds.

For a cycle (odd values x_i, Syracuse exponents, K odd, period P=S) and n | gcd(P,K):
Y_{j,k} = 2^{a_{j,k}} x_{j+kg}, a_{j,k} = t_{j+kg} - kE; Y_{j+1,k} = 3Y_{j,k} + d 2^{a_{j,k}}.
Records every pair reversal between consecutive columns and its offset h = a_{j,v}-a_{j,u}
(u was larger, becomes smaller). d=1 local rule: h >= 3. World-d rule: 0 < 3(x_u - 2^h x_v) < d(2^h-1).
"""
from __future__ import annotations
import math, sys
from fractions import Fraction
from cycles import cycle_from, find_cycles

def odd_data(cyc: list[int]) -> tuple[list[int], list[int], int]:
    """Rotate to start at an odd element; return odd values, their shortcut positions t_i, period."""
    P = len(cyc)
    i0 = next(i for i in range(P) if cyc[i] % 2)
    c = cyc[i0:] + cyc[:i0]
    xs = [c[i] for i in range(P) if c[i] % 2]
    ts = [i for i in range(P) if c[i] % 2]
    return xs, ts, P

def exchange(cyc: list[int], d: int, n: int) -> dict:
    xs, ts, P = odd_data(cyc)
    K = len(xs); g, E = K // n, P // n
    def a(j: int, k: int) -> int:
        idx = j + k * g
        t = ts[idx % K] + (idx // K) * P
        return t - k * E
    cols = []
    for j in range(g + 1):
        cols.append([Fraction(2) ** a(j, k) * xs[(j + k * g) % K] for k in range(n)])
    hs, viol, nrev = [], 0, 0
    for j in range(g):
        for u in range(n):
            for v in range(n):
                if cols[j][u] > cols[j][v] and cols[j + 1][u] < cols[j + 1][v]:
                    h = a(j, v) - a(j, u)
                    hs.append(h); nrev += 1
                    if h < 3: viol += 1
    # rank shift sanity: rank of label k at column 0 == rank of label k-1 at column g
    r0 = sorted(range(n), key=lambda k: cols[0][k]); rg = sorted(range(n), key=lambda k: cols[g][k])
    shift_ok = all(rg[i] == (r0[i] - 1) % n for i in range(n))
    return {"n": n, "g": g, "reversals": nrev, "h_lt3": viol, "hmin": min(hs) if hs else None, "shift_ok": shift_ok}

if __name__ == "__main__":
    rows = []
    for line in open(sys.argv[1]):
        d, x = map(int, line.split()[:2])
        rows.append((d, cycle_from(x, d)))
    for d, nmax in [(-1, 3000), (1091, 100000)]:
        for c in find_cycles(d, nmax):
            rows.append((d, c))
    tot = withg = passd1 = 0
    out = []
    for d, c in rows:
        S, K = len(c), sum(v % 2 for v in c)
        tot += 1
        gg = math.gcd(S, K)
        if gg < 2 or K < 2:
            continue
        withg += 1
        n = min(p for p in range(2, gg + 1) if gg % p == 0)
        r = exchange(c, d, n)
        assert r["shift_ok"], (d, c[0])
        if r["h_lt3"] == 0: passd1 += 1
        out.append((d, c[0], S, K, r))
    print(f"cycles {tot}; with gcd(S,K)>=2: {withg}; of these all reversals have h>=3 (pass the d=1 local rule): {passd1}")
    for d, x, S, K, r in out:
        if d in (-1, 5, 29, 1091) or (x > 3 * d and r['h_lt3'] == 0 and S >= 20):
            print(d, x, S, K, r)
    big = [(S, r["reversals"]) for d, x, S, K, r in out if x > d]
    big.sort()
    print("reversal counts vs S (x>d), sample:", big[:: max(1, len(big) // 15)])

def full_d1(cyc: list[int], d: int, n: int) -> tuple[int, int, list[int]]:
    """Count reversals satisfying the exact d=1 inequality 0 < 3(x_u - 2^h x_v) < 2^h - 1."""
    xs, ts, P = odd_data(cyc)
    K = len(xs); g, E = K // n, P // n
    def a(j, k):
        idx = j + k * g; return ts[idx % K] + (idx // K) * P - k * E
    def Y(j, k):
        return Fraction(2) ** a(j, k) * xs[(j + k * g) % K]
    ok = tot = 0; hs = []
    for j in range(g):
        for u in range(n):
            for v in range(n):
                if Y(j, u) > Y(j, v) and Y(j + 1, u) < Y(j + 1, v):
                    h = a(j, v) - a(j, u); tot += 1; hs.append(h)
                    q = xs[(j + u * g) % K] - 2**h * xs[(j + v * g) % K]
                    assert 0 < 3 * q < d * (2**h - 1)  # world-d rule (sanity)
                    ok += 0 < 3 * q < 2**h - 1
    return ok, tot, hs
