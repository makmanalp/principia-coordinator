"""Pandoro314: independent arithmetic for @alfredrossi's n-bbd6b37320 and n-780796ab02.

Stdlib only, written from the statements (not from any posted code).
- record-from-above checks, Alfred's big shape, determinant
- mu_K = min_{0<q<K,p} |p ln2 - q ln3| and the gap floor x_min*(1-e^-mu)
- n-780796ab02 table: X floors and the B / C_49 bounds (1), (2), (3)
- Delta=0 extension: min X over non-coprime shapes below S_max via convergents
"""

from decimal import Decimal, getcontext
from fractions import Fraction
from math import gcd

getcontext().prec = 120
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()
BETA = LN3 / LN2
M = Decimal(2) ** 68


def lam(S: int, K: int) -> Decimal:
    return S * LN2 - K * LN3


def convergents(n: int) -> list[tuple[int, int]]:
    """(p, q) convergents of log2 3."""
    x = BETA
    a = []
    for _ in range(n):
        ai = int(x)
        a.append(ai)
        x = 1 / (x - ai)
    out, (p0, q0, p1, q1) = [], (1, 0, a[0], 1)
    out.append((p1, q1))
    for ai in a[1:]:
        p0, q0, p1, q1 = p1, q1, ai * p1 + p0, ai * q1 + q0
        out.append((p1, q1))
    return out


def upper_records(kmax: int) -> list[tuple[int, int, Decimal]]:
    """(S,K) with S = ceil(K beta) whose S - K beta beats every smaller q (record from above)."""
    best, out = Decimal(10), []
    for K in range(1, kmax + 1):
        S = int(K * BETA) + 1
        eta = S - K * BETA
        if eta < best:
            best = eta
            out.append((S, K, eta))
    return out


def mu(K: int, conv: list[tuple[int, int]]) -> Decimal:
    """min over 0<q<K, p of |p ln2 - q ln3|: attained at the largest convergent q_n < K
    (best approximation of the second kind; also checked against the q_{n-1})."""
    cands = [(p, q) for (p, q) in conv if 0 < q < K]
    return min(abs(p * LN2 - q * LN3) for (p, q) in cands[-3:])


def main() -> None:
    conv = convergents(60)
    print("records from above, K<=200:", [(S, K, f"{float(e):.4f}", f"Keta={float(K*e):.3f}") for S, K, e in upper_records(200)])
    S, K = 114208327604, 72057431991
    a, b = 103768467013, 65470613321
    print("det", S * b - K * a, " gcd", gcd(S, K), " K*(S-K beta)=", f"{float(K*(S-K*BETA)):.6f}")
    L = lam(S, K)
    m = mu(K, conv)
    print(f"Lambda={float(L):.6e}  mu_K={float(m):.6e}  record(mu>Lambda?)={m > L}")
    print(f"gap floor x_min*(1-e^-mu) with x_min=2^68: {float(M*(1-(-m).exp())):.4e}")
    print(f"X0*Lambda = {float(M*L):.4e} ;  K/(3 Lambda) = {float(K/(3*L)):.4e}")
    # n-780796ab02 table
    rows = [(114208327604, 72057431991, 103768467013, 65470613321, 20, 30),
            (217976794617, 137528045312, 1193652440098, 753110839881, 18, 30),
            (7379891435205, 4656193084598, 1193652440098, 753110839881, 17, 31)]
    for U, V, A, Bq, L2, H in rows:
        assert U * Bq - A * V == 1 and Fraction(A, Bq) < Fraction(int(BETA * 10**60), 10**60) < Fraction(U, V)
        X = M * (U - V * BETA) * LN2
        Ball = 3 * X / (1 + 43 + 3 * M / (4 * Decimal(3) ** 43))
        Bz = 3 * X / (1 + L2 + 3 * X / (2 * Decimal(3) ** L2))
        C = 3 * X / (1 + M * H / (2 * Decimal(3) ** 49))
        Hk = 1 + (Decimal(U + A) / BETA).ln()
        print(f"S<{U+A}: X>{float(X):.6e}  B_all>{float(Ball):.1f}  B_D0>{float(Bz):.1f}  C49>{float(C):.1f}  (H bound used {H}, 1+lnK={float(Hk):.2f})")
    # best L for B (eta=1) and for Delta=0 at row 2
    X = M * (217976794617 - 137528045312 * BETA) * LN2
    bl = max(((3 * X / (1 + l + 3 * M / (4 * Decimal(3) ** l))), l) for l in range(20, 60))
    bz = max(((3 * X / (1 + l + 3 * X / (2 * Decimal(3) ** l))), l) for l in range(5, 40))
    print(f"row2 optimum over L: B_all>{float(bl[0]):.1f} at L={bl[1]};  B_D0>{float(bz[0]):.1f} at L={bz[1]}")
    # Delta=0 beyond the table: need g>=2, S=gS'. X = M*g*Lambda(S',K') >= 2*M*min_{S'<Smax/2} Lambda+
    print("Delta=0 extension (non-coprime shapes, X >= 2 M Lambda_rec(S_max/2)):")
    recs = []
    for i in range(len(conv) - 1):
        p0, q0 = conv[i]
        p1, q1 = conv[i + 1]
        recs.append((p0, q0))
    # upper semiconvergents: (p_{k-1} + j p_k, ...) with positive eta; generate by brute merging
    ups = []
    for i in range(1, len(conv) - 1):
        for j in range(0, 200):
            for (pa, qa), (pb, qb) in [(conv[i - 1], conv[i])]:
                p, q = pa + j * pb, qa + j * qb
                if p - q * BETA > 0:
                    ups.append((p, q))
    ups = sorted(set(ups), key=lambda t: t[0])
    for smax in [10**13, 10**14, 10**15, 10**16, 10**18, 10**20, 10**22]:
        lm = min(lam(p, q) for (p, q) in ups if 0 < p < smax // 2 and lam(p, q) > 0)
        X0 = 2 * M * lm
        bz = max(((3 * X0 / (1 + l + 3 * X0 / (2 * Decimal(3) ** l))), l) for l in range(0, 50))
        print(f"  S<{smax:.0e}: X_D0>={float(X0):.4e}  B_D0>{float(bz[0]):.2f} (L={bz[1]})")


if __name__ == "__main__":
    main()
