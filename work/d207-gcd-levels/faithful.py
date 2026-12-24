"""Faithful family F: 3x+d cycles with K = g'P', S = g's'' (g' > 1) and d | 2^{s''} - 3^{P'}.

For such a cycle every difference 2^{M-h_{i+P'}} x_{i+P'} - 2^{M-h_i} x_i is a multiple of d, so the
proof of TwoLevelGcdCycle.no_gcd_cycle goes through verbatim when |h_{i+P'} - h_i| <= 2 for all i.
This script enumerates all level-bounded exponent words for given (K,S) and lists the F-members.
Exhaustive within (K, S, Lmax). Exact integers only.
"""
import sys
from math import gcd

def divisors_gt1(g):
    return [t for t in range(2, g + 1) if g % t == 0]

def run(K, S, Lmax, out):
    g = gcd(S, K)
    N = 2**S - 3**K
    if g == 1 or N <= 0:
        return
    a = [i * S // K for i in range(K + 1)]
    b = [a[i + 1] - a[i] for i in range(K)]
    pw3 = [3**(K - 1 - j) for j in range(K)]
    found = 0; total = 0
    stack_h = [0] * (K + 1)
    def rec(i, h, h0, E, n0):
        # yields (hs, n0) for closed paths
        if i == K:
            if h == h0:
                yield n0
            return
        top = min(Lmax - 1, h + b[i] - 1)
        base = n0 + pw3[i] * (1 << E)
        for hn in range(0, top + 1):
            stack_h[i + 1] = hn
            yield from rec(i + 1, hn, h0, E + b[i] + h - hn, base)
    for h0 in range(Lmax):
        stack_h[0] = h0
        for n0 in rec(0, h0, h0, 0, 0):
            hs = stack_h[:K]
            if min(hs) != 0:
                continue
            total += 1
            G = gcd(n0, N)
            d = N // G
            for gp in divisors_gt1(g):
                Pp = K // gp
                D0 = 2**(S // gp) - 3**Pp
                if D0 % d:
                    continue
                e = [b[i] + stack_h[i] - stack_h[i + 1] for i in range(K)]
                n = [n0]
                for i in range(K - 1):
                    q, r = divmod(3 * n[i] + N, 2**e[i]); assert r == 0
                    n.append(q)
                assert 2**e[K - 1] * n[0] == 3 * n[K - 1] + N
                if len(set(n)) < K:
                    continue
                Gall = N
                for t in n: Gall = gcd(Gall, t)
                assert Gall == G
                x = [t // G for t in n]
                L = max(hs) + 1
                dl = [hs[(i + Pp) % K] - hs[i] for i in range(K)]
                # every shifted difference is a nonzero multiple of d
                for i in range(K):
                    v = x[(i + Pp) % K] * 2**max(0, -dl[i]) - x[i] * 2**max(0, dl[i])
                    assert v != 0 and v % d == 0, (x, d, i)
                assert max(abs(t) for t in dl) >= 3, ("THEOREM VIOLATION", K, S, e, hs)
                found += 1
                if x[0] == min(x) or True:
                    out.append((L, K, S, gp, d, x, e, list(hs), dl))
    print(f"K={K} S={S} g={g}: level<={Lmax} words={total} F-members(rotations counted)={found}", flush=True)

if __name__ == "__main__":
    Lmax = int(sys.argv[1])
    pairs = [tuple(map(int, p.split(","))) for p in sys.argv[2:]]
    out = []
    for K, S in pairs:
        run(K, S, Lmax, out)
    out.sort(key=lambda t: (t[0], t[1], t[4], min(t[5])))
    seen = set()
    for L, K, S, gp, d, x, e, hs, dl in out:
        key = (d, min(x), gp)
        if key in seen: continue
        seen.add(key)
        j = x.index(min(x))
        rot = lambda v: v[j:] + v[:j]
        print(f"F L={L} K={K} S={S} g'={gp} d={d} x={rot(x)} e={rot(e)} h={rot(hs)} delta={rot(dl)}")
