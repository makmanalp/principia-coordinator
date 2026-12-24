"""Test bounds (2) and (4) of n-ac9231a7ad on actual 3x+c cycles (c coprime to 6).

For each primitive cycle started at its odd minimum with e_0 = 1:
  beta  = joint order for dates 1..K   (lap.beta, cutoff M = K, certified mod 2^N)
  betas = joint order for dates K+1..2K
  B, S, sumA, lower K^1.5/(16 sqrt B), upper 48 S sqrt(KB) (or sumA if B > K),
  upper construction valuation (sec. 3 arithmetic), delta_o, z_0 (greedy LZ77 = optimal phrase count),
  checks: lower <= beta <= upper; betas >= K sqrt(delta_o)/4; betas >= sqrt K (z0-1)/(36 sqrt 2).
"""
from __future__ import annotations

import math
import random
import sys

sys.path.insert(0, __import__("os").path.dirname(__file__))
from lap import beta, centres, v2  # noqa: E402


def cycle_from_min(x0: int, c: int, cap: int = 400):
    xs, es = [x0], []
    x = x0
    for _ in range(cap):
        y = 3 * x + c
        e = v2(y)
        x = y >> e
        es.append(e)
        if x == x0:
            return xs, es
        xs.append(x)
    return None


def find_cycles(c: int, start_max: int, kmax: int):
    seen = set()
    out = []
    for s in range(1, start_max, 2):
        if s % 3 == 0 and c % 3 != 0:
            pass
        x = s
        orbit = {}
        for t in range(3000):
            if x in orbit:
                break
            orbit[x] = t
            y = 3 * x + c
            x = y >> v2(y)
            if abs(x) > 10**15:
                x = None
                break
        if x is None:
            continue
        m = x
        y = x
        while True:
            z = 3 * y + c
            y = z >> v2(z)
            m = min(m, y)
            if y == x:
                break
        if m in seen:
            continue
        seen.add(m)
        cyc = cycle_from_min(m, c)
        if cyc and 2 <= len(cyc[0]) <= kmax:
            out.append((c, cyc))
    return out


def lz_phrases(w: str) -> int:
    i, z = 0, 0
    while i < len(w):
        best = 0
        for j in range(i):
            l = 0
            while i + l < len(w) and w[j + l] == w[i + l]:
                l += 1
            best = max(best, l)
        i += max(best, 1)
        z += 1
    return z


def construction_val(As: list[int], K: int, B: int) -> int:
    """valuation w_0 summed over colours, sec. 3 (dates 1..K, As[j] = A_j)."""
    S = As[K]
    if B > K:
        return sum(As[1 : K + 1])
    d = math.ceil(math.sqrt(K / B))
    s = d * B
    q = 2 * B + 3
    dates = list(range(1, K + 1))
    chunks = [dates[i : i + d + 1] for i in range(0, K, d + 1)]
    total = 0
    for col in range(q):
        ch = chunks[col::q]
        if not ch:
            continue
        # gap check
        for a, b in zip(ch, ch[1:]):
            assert As[b[0]] - As[a[-1]] > 2 * s + 2
        ts = [max(As[j] for j in g) + s + 1 for g in ch]  # chronological; degrees d+r..d+1
        w0 = sum(ts[:-1]) + (d + 1) * ts[-1]
        assert w0 <= (d + len(ch)) * (S + s + 1)
        total += w0
    assert q * d + math.ceil(K / (d + 1)) <= 12 * math.sqrt(K * B) + 1e-9
    return total


def analyse(c: int, xs: list[int], es: list[int]):
    K = len(xs)
    xx = xs * 3
    ee = es * 3
    S = sum(es)
    As = [sum(ee[:j]) for j in range(2 * K + 2)]
    B = max([1] + [v2(xx[i] - xx[j]) for i in range(1, K + 1) for j in range(i + 1, K + 1)])
    disp = centres(xx, ee, c, 2 * K)
    N = 256
    while True:
        try:
            b = beta(disp[:K], K, N)[0]
            break
        except RuntimeError:
            N *= 2
    N = 256
    while True:
        try:
            bs = beta(disp[K:], K, N)[0]
            break
        except RuntimeError:
            N *= 2
    lower = K**1.5 / (16 * math.sqrt(B))
    upper = 48 * S * math.sqrt(K * B) if B <= K else sum(As[1 : K + 1])
    cons = construction_val(As, K, B)
    w = "".join("1" + "0" * (e - 1) for e in es)
    odd_sites = [As[j] for j in range(K)]
    ww = w * 2
    delta = max(len({ww[p : p + h] for p in odd_sites}) / h for h in range(1, S + 1))
    z0 = lz_phrases(w)
    ok = lower <= b <= upper and bs >= K * math.sqrt(delta) / 4 and bs >= math.sqrt(K) * (z0 - 1) / (36 * math.sqrt(2))
    return dict(c=c, K=K, S=S, xmin=xs[0], B=B, sumA=sum(As[1 : K + 1]), beta=b, betas=bs,
                lower=round(lower, 2), upper=round(upper), cons=cons, delta=round(delta, 3), z0=z0,
                r4=round(K * math.sqrt(delta) / 4, 2), rz=round(math.sqrt(K) * (z0 - 1) / (36 * math.sqrt(2)), 2), ok=ok)


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "real"
    if mode == "real":
        found = []
        for c in [-1, -5, -17, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61, 65, 67, 71, 73, 77, 79, 83, 85, 91, 95, 97, 101, 103, 115, 125, 137, 151, 161, 181, 187, 205, 211, 227, 233, 247]:
            found += find_cycles(c, 6000, 30)
        for c, (xs, es) in found:
            if es[0] != 1:
                print(f"skip c={c} K={len(xs)} xmin={xs[0]} e0={es[0]}")
                continue
            print(analyse(c, xs, es), flush=True)
    else:  # rational cycles c = 2^S - 3^K for random parity vectors
        random.seed(int(sys.argv[2]))
        for K in [int(t) for t in sys.argv[3].split(",")]:
            for _ in range(3):
                S = math.ceil(K * math.log2(3)) + random.choice([0, 1, 2])
                while True:
                    cuts = sorted(random.sample(range(1, S), K - 1))
                    es = [b - a for a, b in zip([0] + cuts, cuts + [S])]
                    if es[0] == 1:
                        break
                c = 2**S - 3**K
                As = [sum(es[:i]) for i in range(K)]
                x0 = sum(3 ** (K - 1 - i) * 2 ** As[i] for i in range(K))
                g = math.gcd(c, x0)
                c //= g
                cyc = cycle_from_min(x0 // g, c, 10 * K)
                assert cyc
                xs, es2 = cyc
                m = min(range(len(xs)), key=lambda i: xs[i])
                xs, es2 = xs[m:] + xs[:m], es2[m:] + es2[:m]
                if len(xs) != K or es2[0] != 1:
                    print(f"skip K={K} (rot e0={es2[0]}, len {len(xs)})")
                    continue
                print(analyse(c, xs, es2), flush=True)
