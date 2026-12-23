"""Row 40 control (W+ and the (65,41) world) for parts 34-35. Own construction of the balanced-word unit cycle. Pandoro357."""
from fractions import Fraction
from math import gcd, log2


def unit_cycle(K: int, S: int):
    d = 2**S - 3**K
    e = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
    s, x0 = 0, 0
    for i in range(K):
        x0 += 3 ** (K - 1 - i) * 2**s
        s += e[i]
    cyc, x = [], x0
    for _ in range(K):
        cyc.append(x)
        y = 3 * x + d
        while y % 2 == 0:
            y //= 2
        x = y
    assert x == x0, "not a cycle"
    return d, cyc


def flog2(p, q):
    k = p.bit_length() - q.bit_length()
    if k >= 0:
        if p < (q << k):
            k -= 1
    elif (p << -k) < q:
        k -= 1
    return k


def v3(n):
    n, c = abs(n), 0
    while n and n % 3 == 0:
        n //= 3
        c += 1
    return c


for K, S in ((306, 485), (41, 65)):
    d, cyc = unit_cycle(K, S)
    m, P = min(cyc), max(cyc)
    M = (3 * P + d) // 2
    i0 = cyc.index(m)
    cyc = cyc[i0:] + cyc[:i0]
    # heights in canonical phase: h_i = floor(iS/K) - t_i
    t, hs = 0, []
    for i, x in enumerate(cyc):
        hs.append((i * S) // K - t)
        y, e = 3 * x + d, 0
        while y % 2 == 0:
            y //= 2
            e += 1
        t += e
    # G_d monotone on the odd states (one cycle)
    b = m
    reps = sorted((Fraction(x, 2 ** flog2(x, b)), x) for x in cyc)
    vals = reps + [(2 * q, x) for q, x in reps]
    Gv = [q / x * (3 * x + d) for q, x in vals]
    mono = all(Gv[i] < Gv[i + 1] for i in range(len(Gv) - 1))
    # rank order Y_j = 2^(2-h) x, rank j = iS mod K
    Y = [0] * K
    for i, x in enumerate(cyc):
        Y[(i * S) % K] = x * 2 ** (2 - hs[i])
    D = [Y[j + 1] - Y[j] for j in range(K - 1)]
    print(f"(K,S)=({K},{S}) d=2^{S}-3^{K} (~2^{log2(d):.1f}); gcd(K,S)={gcd(K,S)}; levels {sorted(set(hs))}; "
          f"m~2^{log2(m):.1f}, m/d={m/d:.0f}, M/m={M/m:.4f}, P/m={P/m:.4f}")
    print(f"   G_d increasing on its odd states: {mono};  Y increasing in rank: {all(x > 0 for x in D)}")
    mx = max(range(K - 1), key=lambda j: v3(D[j]))
    print(f"   max v_3 of a rank-adjacent difference D_j: {v3(D[mx])} (K-1={K-1}); that D_j ~ 2^{log2(D[mx]):.1f}, 3^{v3(D[mx])} ~ 2^{v3(D[mx])*log2(3):.1f}")
    print(f"   size threshold that part 35 uses: m < K^2/0.00075 ? {m < K*K/0.00075}  (m/K^2 ~ 2^{log2(m/(K*K)):.1f})")
