"""Pandoro349: exact replay of the key numbers of @alfredrossi's parts 22 (n-4adc4615fe) and 23 (n-467ede82ec).
Written from the note statements only (his code not read or run). Stdlib, exact integers / Fractions.
Logs via Decimal ln at 120 digits (correctly rounded; error far below the margins used)."""
from __future__ import annotations

from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from math import ceil, floor, gcd

getcontext().prec = 120
S = 325919355854421968365
K = 205632218873398596256
LN2, LN3 = Decimal(2).ln(), Decimal(3).ln()
LOG2_3 = LN3 / LN2


def main() -> None:
    assert gcd(S, K) == 1
    lam = S * LN2 - K * LN3
    assert lam > 0, "2^S > 3^K"
    Z = Decimal(K) / (3 * lam)
    log2Z = Z.ln() / LN2
    print(f"Lambda = {lam:.12E}   Z = K/(3 Lambda) = 2^{log2Z:.6f}   1/(3Lambda) = 2^{((1/(3*lam)).ln()/LN2):.6f}")
    assert Z < Decimal(2) ** 140
    # ---- part 23 ----
    r = pow(S, -1, K)
    p = (r * S - 1) // K
    assert r * S == p * K + 1 and 1 <= r < K
    print(f"part 23: r = {r}, p = {p}; r*S - p*K = 1 OK")
    assert 2**144 < 3**91 and 3**90 < 2**144
    # bound with H<=2, d=1: 3^l < 2^(H+2) Z = 2^4 Z
    bound_log3 = (Decimal(16) * Z).ln() / LN3
    lmax = floor(bound_log3 - Decimal("1e-60")) if bound_log3 != int(bound_log3) else int(bound_log3) - 1
    print(f"  log3(2^4 Z) = {bound_log3:.6f} -> longest unmarked stretch <= {lmax}, so every {lmax+1} dates hold a mark")
    print(f"  ceil(K/91)-1 = {-(-K // 91) - 1}  (note says 2259694712894490068)")
    assert -(-K // 91) - 1 == 2259694712894490068
    # local-height refinement (ours): stretch ending at a date with c = max(h_j, h_{j-r}+delta_j) has 3^l < 2^(c+1) Z
    for c in range(0, 6):
        b = (Decimal(2) ** (c + 1) * Z).ln() / LN3
        print(f"  local: end height c={c}: l <= {floor(b)}")
    # ---- part 22 ----
    beta, alpha = Fr(158496250, 10**8), Fr(58496251, 10**8)
    assert Decimal(beta.numerator) / beta.denominator < LOG2_3
    assert Fr(S, K) - 1 <= alpha and Fr(S, K) - 1 > Fr(58496250, 10**8)
    a, bb = beta - 2 * alpha, beta + 2 * alpha
    assert a > 0
    c = 1 + a / (4 * bb)

    def U(R: int, P: int, g: int) -> Fr:
        return (Fr(R * R) / (2 * beta * c) + Fr(P * R) / beta + R + Fr(P + 6, 2) * R + R * (Fr(g) / beta + 1)
                + (1 + Fr(R, g)) * (Fr(P + R) / beta + 2))

    P, g = 140, 161270
    R0 = 26007152352
    u0 = U(R0, P, g)
    print(f"part 22: floor U(R0={R0}) = {floor(u0)}  (note: 205632218861674506229) < K: {u0 < K}")
    assert floor(u0) == 205632218861674506229 and u0 < K
    print(f"  U(R0+1) >= K: {U(R0 + 1, P, g) >= K}  (so 26007152353 is the exact threshold of (2) at these P, g)")
    # is g optimal-ish? scan g near 161270
    best = min(range(150000, 175000, 10), key=lambda gg: U(R0, P, gg))
    print(f"  g scan: argmin over [150000,175000) step 10 = {best}, U diff vs g=161270: {float(U(R0,P,best)-u0):.3e}")
    # ---- part 22's own bin lemma under H<=2 (ours): runs at heights <=2, sites beyond first N=90 of a run <= N+1
    N = ceil(Fr(P + 2) / beta)
    assert N == 90 and 2**(P + 3) < 2 * 3**N
    Rmin = -(-(K - (N + 1)) // N)
    print(f"  H<=2 bin lemma: N = {N}, so K <= N*R + N + 1 and J >= R >= {Rmin}")


if __name__ == "__main__":
    main()
