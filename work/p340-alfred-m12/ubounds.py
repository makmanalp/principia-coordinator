"""Pandoro340: rank-distance-m bounds U_m for alfredrossi part 14 (n-efa965fbf2), rational enclosure.

Identity (rederived in NOTE.md): with n = m q mod K, z_m = (m ln2 - n Lam)/K, A_m = (e^{z_m}-1)/(e^Lam-1),
  3 D_0 = sum_{j<K} W_j e^{j Lam/K} f_{i+j} (A_m + e^{z_m} 1[j<n]),   W_j = 2^{theta_i - theta_{i+j}}.
Bounds (all f <= 2 outside the windows, f >= 1 inside):
  note-style  U_m = (2/3) e^{Lam+z_m} [ (1+A_m) 2^{(R-1)/K} (3K+1)/4 - (K-n)/2 ]
  tight       V_m = (2/3) 2^{(R-1)/K} [ e^{Lam} A_m G_K + e^{z_m + n Lam/K} G_n ],  G_N = sum_{k<N} 2^{-k/K}
  lower       L_m = LP (1 + A_m)/6.
All with Fraction intervals (outward rounding on a 2^-PREC grid). Stdlib only.  python3 -I ubounds.py
"""

from __future__ import annotations

from fractions import Fraction as Fr
from math import ceil, floor

S, K = 114208327604, 72057431991
PREC = 600
Iv = tuple[Fr, Fr]


def rd(x: Fr, up: bool) -> Fr:
    s = x * (1 << PREC)
    return Fr(ceil(s) if up else floor(s), 1 << PREC)


def iv(lo: Fr, hi: Fr) -> Iv:
    return (rd(lo, False), rd(hi, True))


def add(a: Iv, b: Iv) -> Iv:
    return iv(a[0] + b[0], a[1] + b[1])


def sub(a: Iv, b: Iv) -> Iv:
    return iv(a[0] - b[1], a[1] - b[0])


def mul(a: Iv, b: Iv) -> Iv:
    c = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return iv(min(c), max(c))


def div(a: Iv, b: Iv) -> Iv:
    assert b[0] > 0 or b[1] < 0
    return mul(a, iv(1 / b[1], 1 / b[0]))


def c(x: Fr | int) -> Iv:
    return iv(Fr(x), Fr(x))


def atanh2(u: Fr) -> Iv:
    """2 atanh(u) = 2 sum u^{2k+1}/(2k+1), 0<u<1, tail <= 2u^{2N+1}/((2N+1)(1-u^2))."""
    s, N = Fr(0), 260
    for k in range(N):
        s += 2 * u ** (2 * k + 1) / (2 * k + 1)
    tail = 2 * u ** (2 * N + 1) / ((2 * N + 1) * (1 - u * u))
    return iv(s, s + tail)


LN2 = atanh2(Fr(1, 3))
LN3 = atanh2(Fr(1, 2))


def expm1_small(x: Iv) -> Iv:
    """e^x - 1 for |x| <= 1/2 (monotone): Taylor to N terms, |tail| <= 2|x|^{N+1}/(N+1)!."""
    def one(t: Fr, up: bool) -> Fr:
        assert abs(t) <= Fr(1, 2)
        s, term, N = Fr(0), Fr(1), 40
        for k in range(1, N + 1):
            term = term * t / k
            s += term
        fact = Fr(1)
        for k in range(1, N + 2):
            fact *= k
        tail = 2 * abs(t) ** (N + 1) / fact
        return rd(s + tail, True) if up else rd(s - tail, False)
    return (one(x[0], False), one(x[1], True))


def exp_small(x: Iv) -> Iv:
    return add(c(1), expm1_small(x))


def main() -> None:
    q = pow(S, -1, K)
    p = (q * S - 1) // K
    assert q * S - p * K == 1
    dist = [min(h * S % K, (-h * S) % K) for h in range(1, 400)]
    R = min(dist[:260])
    assert R == 53 * S - 84 * K == 217075768 and dist.index(R) == 52
    print(f"q={q} p={p} R={R}; least distance over h<=260 attained only at h=53: {dist[:260].count(R) == 1}")
    print(f"first h with distance < R: {next(h + 1 for h, d in enumerate(dist) if d < R)}")
    LP = 235
    lam = sub(mul(c(S), LN2), mul(c(K), LN3))
    print(f"Lambda in [{float(lam[0]):.15e}, {float(lam[1]):.15e}], width {float(lam[1] - lam[0]):.1e}")
    assert lam[0] > 0
    em1L = expm1_small(lam)
    eL = add(c(1), em1L)
    th = mul(c(Fr(R - 1, K)), LN2)
    two_th = exp_small(th)
    # grid sums: G_N = (1 - 2^{-N/K}) / (1 - 2^{-1/K})
    den = sub(c(0), expm1_small(sub(c(0), div(LN2, c(K)))))  # 1 - 2^{-1/K}
    GK = div(c(Fr(1, 2)), den)
    worst_note, worst_tight = Fr(0), Fr(0)
    rows = []
    for m in range(1, 13):
        n = m * q % K
        assert n * S % K == m
        P = (n * S - m) // K  # a_{i+n} - a_i when theta_i + m/K < 1
        z = div(sub(mul(c(m), LN2), mul(c(n), lam)), c(K))
        assert z[0] > 0
        em1z = expm1_small(z)
        ez = add(c(1), em1z)
        A = div(em1z, em1L)
        onepA = add(c(1), A)
        U = mul(mul(c(Fr(2, 3)), exp_small(add(lam, z))),
                sub(mul(mul(onepA, two_th), c(Fr(3 * K + 1, 4))), c(Fr(K - n, 2))))
        # G_n = (1 - 2^{-n/K}) / den, 2^{-n/K} = e^{-n ln2/K}, n ln2/K < ln2 > 1/2 -> use exp(-x) = 1/exp(x) split
        x = div(mul(c(n), LN2), c(K))
        half = div(x, c(2))
        e_half = exp_small(half)
        e_x = mul(e_half, e_half)
        Gn = div(sub(c(1), div(c(1), e_x)), den)
        V = mul(mul(c(Fr(2, 3)), two_th),
                add(mul(mul(eL, A), GK), mul(exp_small(add(z, div(mul(c(n), lam), c(K)))), Gn)))
        Lw = div(mul(c(LP), onepA), c(6))
        rows.append((m, n, P, A, U, V, Lw))
        worst_note = max(worst_note, U[1])
        worst_tight = max(worst_tight, V[1])
        print(f"m={m:2d} n={n:12d} A_m in [{float(A[0]):.12f},{float(A[1]):.12f}]  "
              f"U_m < {float(U[1]):.1f}  V_m < {float(V[1]):.1f}  L_m > {float(Lw[0]):.3f}")
    print(f"max_m<=12 U_m (note-style) < {float(worst_note):.1f}; max V_m (tight) < {float(worst_tight):.1f}")
    for M in (3, 4, 12):
        u = max(r[4][1] for r in rows if r[0] <= M)
        v = max(r[5][1] for r in rows if r[0] <= M)
        print(f"m<={M}: max U = {float(u):.1f} (ceil {ceil(u)}), max V = {float(v):.1f} (ceil {ceil(v)})")
    for M in (1, 3, 4, 12):
        print(f"m<={M}: count R - ceil(R/{M + 1}) = {R - -(-R // (M + 1))}")


if __name__ == "__main__":
    main()
