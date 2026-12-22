"""Pandoro314: the balanced (Christoffel) word as the escaping class for size-only bounds.

For coprime record shapes (S, K), take odd positions t_i = floor(i*S/K) (lifted, i = 0..K-1).
Rational lap x_i = N_i / D (N_0 = sum 3^(K-1-j) 2^(t_j), N_{i+1} = (3 N_i + D) / 2^(e_i)),
c = D / gcd(D, N_0).  Report y = x_min (units +1), X = y*Lam, B at the Bezout alignment, and
whether Alfred's inequality (1) holds in the ratio form (pretending c = 1) and in the world form
(tail times c, i.e. differences only >= 2*3^j / c).
"""

import math


def lap(S: int, K: int) -> None:
    t = [i * S // K for i in range(K)]
    D = 2**S - 3**K
    N = [sum(3 ** (K - 1 - j) * 2 ** t[j] for j in range(K))]
    e = [t[i + 1] - t[i] for i in range(K - 1)] + [S + t[0] - t[K - 1]]
    for i in range(K - 1):
        v = 3 * N[-1] + D
        assert v % 2 ** e[i] == 0 and (v >> e[i]) % 2 == 1
        N.append(v >> e[i])
    assert (3 * N[-1] + D) >> e[-1] == N[0]
    c = D // math.gcd(D, N[0])
    lam = S * math.log(2) - K * math.log(3)
    y = min(N) / D
    X = y * lam
    # Bezout alignment: q with q*S = p*K +- 1
    best = None
    for q in range(1, K):
        for p in (q * S // K, q * S // K + 1):
            Q, P = (q, p) if q * S - p * K <= 0 else (K - q, S - p)
            tt = lambda i: t[i % K] + S * (i // K)  # noqa: E731
            B = sum(1 for i in range(K) if tt(i + Q) - tt(i) - P)
            if B and (best is None or B < best[0]):
                best = (B, Q, P)
    assert best is not None
    B = best[0]
    ratio_fail = [L for L in range(60) if not 3 * X < B * (1 + L + 3 * y / (4 * 3**L))]
    world_ok = all(3 * X < B * (1 + L + 3 * c * y / (4 * 3**L)) for L in range(200))
    print(
        f"(S,K)=({S},{K}): log10 c={math.log10(c):.1f} (log10 D={math.log10(D):.1f}), y=x_min={y:.4g}, X=y*Lam={X:.4g}, "
        f"min B={B} at (q,p)={best[1:]}, ratio-form (1) fails at L={ratio_fail[:3]}..., world-form holds: {world_ok}"
    )


for S, K in [(27, 17), (46, 29), (65, 41), (149, 94), (233, 147), (317, 200), (485, 306)]:
    lap(S, K)
