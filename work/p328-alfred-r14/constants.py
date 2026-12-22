"""Pandoro328: constants for alfredrossi part 14 (n-efa965fbf2), written from the statement.

Stdlib only. Logs via decimal (ln is correctly rounded at the working precision);
every inequality is checked with a margin far above the rounding error.
Run: python3 -I constants.py
"""

from decimal import Decimal, getcontext

getcontext().prec = 80
S, K = 114208327604, 72057431991
LP, LF = 235, 16  # J = [-LP, LF]


def a(j: int) -> int:
    return (j * S) // K


def main() -> None:
    q = pow(S, -1, K)
    p = (q * S - 1) // K
    assert q * S - p * K == 1
    H = LP + LF
    dist = [min(h * S % K, (-h * S) % K) for h in range(1, H + 1)]
    R = min(dist)
    print("q p", q, p, "R", R, "argmin h", dist.index(R) + 1, "R == 53S-84K", R == 53 * S - 84 * K)
    # window shape: a_{i_r+j}-a_{i_r} = a_j for all r<R, j in J, checked at the extreme r = R-1 (and R must fail)
    for r in (0, R - 1):
        i = r * q % K
        assert i * S % K == r
        assert all(a(i + j) - a(i) == a(j) for j in range(-LP, LF + 1))
        # lag-1 and lag-2 partners share the clock, base offset m*p, when r+m < R
        for m in (1, 2, 3):
            if r + m < R:
                assert all(a(i + m * q + j) - a(i + j) == m * p for j in range(-LP, LF + 1))
    print("window shape ok at r=0 and r=R-1; lag partners ok")
    print("a_16 =", a(16), " a_-235 =", a(-LP), " #b=1 on J:", sum(1 for j in range(-LP, LF) if a(j + 1) - a(j) == 1))
    ln2, ln3 = Decimal(2).ln(), Decimal(3).ln()
    Lam = S * ln2 - K * ln3
    print("Lambda", f"{Lam:.6e}", "> 0:", Lam > 0)
    Kd = Decimal(K)
    for m in (1, 2, 3):
        z = (m * ln2 - m * q * Lam) / Kd
        A = ((z).exp() - 1) / ((Lam).exp() - 1)
        ez = z.exp()
        # lower: the partner window i+mq+[-LP,0) and its periodic copies j = mq-LP-tK.. (t>=0, j>=0):
        # each copy lies in [0, mq) (weight e^{mz}); the copy with j < K also carries weight A.
        # f>=1 there, W>1/2, e^{j Lam/K}>=1.
        N = m * q
        copies = sum(1 for t in range(m + 1) if N - LP - t * K >= 0)
        assert any(0 <= N - LP - t * K and N - t * K <= K for t in range(m + 1))
        low = LP * (A + copies * ez) / Decimal(6)
        # upper: f<=2, e^{j Lam/K} <= e^{ceil(mq/K) Lam}; W_j < 2^{theta_i} <= 2^{R/K}
        # sum_{j<K} W_j <= 2^{R/K} (3K+1)/4 ; sum_{j<N} W for N = mq: whole laps plus a tail
        c = Decimal(2) ** (Decimal(R) / Kd)
        full = c * (3 * Kd + 1) / 4
        laps, rest = divmod(N, K)
        part = laps * full + (full - Decimal(K - rest) / 2 if rest else 0)
        emax = (Lam * (laps + 1)).exp()
        up = 2 * emax * (A * full + ez * part) / 3
        print(f"lag {m}: z={z:.6e} A={A:.8f} e^z={ez:.15f}  D0 > {low:.4f}   D0 < {up:.6e}")


if __name__ == "__main__":
    main()
