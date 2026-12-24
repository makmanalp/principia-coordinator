"""Exhaustive search: 3x+d cycles with g = gcd(S,K) > 1 and at most Lmax levels.

Cycle data: exponents e_0..e_{K-1} >= 1 with sum S, 2^S > 3^K, N = 2^S - 3^K.
Numerators n_i (x_i = n_i / N as a rational 3x+1 cycle, i.e. a 3x+d cycle after clearing gcd):
  2^{e_i} n_{i+1} = 3 n_i + N.
Template a_i = floor(i S / K), b_i = a_{i+1} - a_i, levels h_{i+1} = h_i + b_i - e_i, min h = 0.
Shift P = K/g, delta_i = h_{i+P} - h_i, gap value
  v_i = n_{i+P} * 2^{max(0,-delta_i)} - n_i * 2^{max(0,delta_i)}.
Gap hypothesis (H): |v_i| >= N for all i (for d = 1 this is integrality: a nonzero integer is >= 1).
Reports, per (K,S,L): number of aperiodic level-L cyclic sequences, and how many satisfy (H).
"""
import sys
from math import gcd

def run(K, S, Lmax, show=3):
    g = gcd(S, K)
    N = 2**S - 3**K
    if g == 1 or N <= 0:
        return
    P = K // g
    a = [i * S // K for i in range(K + 1)]
    b = [a[i + 1] - a[i] for i in range(K)]
    stats = {}
    wit = {}
    # enumerate level paths h_0..h_K=h_0 in [0, Lmax-1], with e_i = b_i + h_i - h_{i+1} >= 1
    def rec(i, h, h0, path):
        if i == K:
            if h == h0:
                yield list(path)
            return
        for hn in range(0, min(Lmax - 1, h + b[i] - 1) + 1):
            path.append(hn)
            yield from rec(i + 1, hn, h0, path)
            path.pop()
    for h0 in range(Lmax):
        for tail in rec(0, h0, h0, []):
            hs = [h0] + tail[:-1]
            if min(hs) != 0:
                continue
            L = max(hs) + 1
            e = [b[i] + hs[i] - (tail[i]) for i in range(K)]
            # numerators
            E = 0; n0 = 0
            for j in range(K):
                n0 += 3**(K - 1 - j) * 2**E
                E += e[j]
            assert E == S
            n = [n0]
            for i in range(K - 1):
                q, r = divmod(3 * n[i] + N, 2**e[i]); assert r == 0
                n.append(q)
            assert 2**e[K-1] * n[0] == 3 * n[K-1] + N
            if len(set(n)) < K:
                continue  # periodic word: not a K-cycle
            key = L
            st = stats.setdefault(key, [0, 0, 0])
            st[0] += 1
            okH = True
            maxd = 0
            for i in range(K):
                d = hs[(i + P) % K] - hs[i]
                maxd = max(maxd, abs(d))
                v = n[(i + P) % K] * 2**max(0, -d) - n[i] * 2**max(0, d)
                if abs(v) < N:
                    okH = False
            if maxd <= 2:
                st[2] += 1
                assert not okH, ("THEOREM VIOLATION", K, S, e, hs)
            if okH:
                st[1] += 1
                w = wit.setdefault(key, [])
                if len(w) < show:
                    G = 0
                    for t in n: G = gcd(G, t)
                    G = gcd(G, N)
                    w.append((N // G, [t // G for t in n], e, hs))
    for L in sorted(stats):
        c = stats[L]
        print(f"K={K} S={S} g={g} P={P} N={N} L={L}: cycles={c[0]} lipschitz2={c[2]} gapH={c[1]}")
        for w in wit.get(L, []):
            print("   WIT d=%d x=%s e=%s h=%s" % w)
    sys.stdout.flush()

if __name__ == "__main__":
    Kmax = int(sys.argv[1]); Lmax = int(sys.argv[2])
    for K in range(2, Kmax + 1):
        S0 = 1
        while 2**S0 <= 3**K: S0 += 1
        for S in range(S0, 2 * K + 3):
            run(K, S, Lmax)
