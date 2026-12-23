"""Pandoro331: exact-integer checks for alfredrossi part 15 (n-26469ac780). Written from the note's statement.

Checks: window geometry on J=[-236,16] (253 dates), the three c_l, the division step on all local
configurations, the collision rule for scaled signs, size bounds (exact A via decimal), the scale-3
boundary, the rank-separation counts, 2(R-1), change count, the 917-index claim (three-gap return
times), and the E_l example.  Usage: python3 -I checks.py
"""

from decimal import Decimal, getcontext
from itertools import product

getcontext().prec = 80
S, K = 114208327604, 72057431991
q, p = 65470613321, 103768467013
R = 217075768
LP, LF = 236, 16


def dist(h: int) -> int:
    r = h * S % K
    return min(r, K - r)


def main() -> None:
    assert q * S - p * K == 1 and R == 53 * S - 84 * K
    # geometry: least residue distance over 1<=h<=252 (window of 253 dates)
    md = min((dist(h), h) for h in range(1, LP + LF + 1))
    print("min dist h<=252:", md, " unique argmin:", sum(dist(h) == R for h in range(1, 253)) == 1)
    nxt = [(h, dist(h)) for h in range(253, 700) if dist(h) < R]
    print("first h>252 with dist<R:", nxt[:2])
    # clock identity a_{i_r+j}-a_{i_r}=a_j needs r < (|j|S mod K) for j<0 and r < K-(jS mod K) for j>0
    lim = min([(-j) * S % K for j in range(-LP, 0)] + [K - j * S % K for j in range(1, LF + 1)])
    print("carry-free bound on r over J=[-236,16]:", lim, ">= R:", lim >= R)

    # division step and scaled collision rule, all local configurations of two rows over two dates
    F = {0: 4, 1: 2, 2: 1}
    c = {}
    for lv in range(3):
        rest = sorted(F[h] for h in range(3) if h != lv)
        c[lv] = rest[1] - rest[0]
    print("c_l =", c)
    bad_sign = 0
    for lv, b in product(range(3), (1, 2)):
        for hR0, hR1, hP0, hP1 in product(range(3), repeat=4):
            if hR1 - hR0 >= b or hP1 - hP0 >= b:
                continue  # strict order t_{j+1} > t_j  <=>  h_{j+1} - h_j < b_j
            if (hR0 == lv) != (hP0 == lv) or (hR1 == lv) != (hP1 == lv):
                continue  # level-l list must agree
            e0, e1 = F[hP0] - F[hR0], F[hP1] - F[hR1]
            assert e0 % c[lv] == 0 and e1 % c[lv] == 0 and abs(e0) // c[lv] <= 1
            if b == 1 and e0 * e1 < 0:
                bad_sign += 1
    print("scaled opposite signs across b=1 with agreeing list:", bad_sign)
    # mutant: drop agreement -> eta can be +-3 with c=2 etc.
    ex = [(hR, hP) for hR, hP in product(range(3), repeat=2) if (F[hP] - F[hR]) % 2 and (hR == 2) != (hP == 2)]
    print("mutant (lists disagree, c=2): eta odd at (hR,hP) =", ex[:2])

    # size bounds, exact A
    ln2 = Decimal(2).ln()
    Lam = S * ln2 - K * Decimal(3).ln()
    z = (ln2 - q * Lam) / K
    A = (z.exp() - 1) / (Lam.exp() - 1)
    ez = z.exp()
    print(f"Lambda={Lam:.6e} A={A:.8f} e^z-1={ez - 1:.3e} e^(Lam+z)={(Lam + z).exp():.15f}")
    low_alf = Decimal(1300) * Decimal("0.82") / 6
    low_ex = Decimal(1300) * A / 6
    print(f"lower bound per adjacent step, 1300 shallow marks: alf {low_alf:.4f}  exact-A {low_ex:.4f}")
    Nmin = int(177 * 6 / A) + 1
    print("least #shallow marks N with N*A/6 > 177 (exact A):", Nmin, " with A>0.82:", int(177 * 6 / Decimal("0.82")) + 1)
    gsum = K / (2 * ln2) + Decimal(1)  # crude: sum_{s<K} 2^{-s/K} <= 1 + K int_0^1 2^{-v}
    w0 = Decimal(2) ** (Decimal(R) / K)
    up_alf = Decimal(4) * Decimal("1.0001") / 3 * (Decimal("1.85") * Decimal("1.003") * Decimal("0.73") * K - Decimal(K - q) / 2)
    up_ex = 4 * (Lam + z).exp() / 3 * ((A + ez) * w0 * gsum - ez * Decimal(K - q) / 2)
    print(f"upper bound per adjacent step: alf {up_alf:.6e}  exact {up_ex:.6e}  (claim < 1.26e11)")
    whole = Decimal(K) * A / 6
    print(f"pure three-level family lower bound per step (all K marks F>=1): {whole:.4e}")
    for lv, m in ((0, 1), (1, 4), (2, 3)):
        for k in range(1, m + 1):
            lo, hi = k * low_alf / c[lv], k * up_alf / c[lv]
            print(f"  level {lv} k={k}: {lo:.3f} < D0/c < {hi:.6e}   inside (59, 1.924e11): {lo > 59 and hi < Decimal('1.924e11')}")
        k = m + 1
        print(f"  level {lv} k={k} (not claimed): upper {k * up_alf / c[lv]:.4e}")
    print("scale-3 boundary: smallest D0=3*D0' > 177.67 is", 3 * 60, "-> D0' =", 60, "; D0=177 would give D0'=59 (a scan survivor)")

    # counts
    def cnt(m: int) -> int:
        return R - (-(-R // (m + 1)))

    n = {0: cnt(1), 1: cnt(4), 2: cnt(3)}
    print("level counts:", n, " changes:", sum(n.values()) - R, " 2(R-1):", 2 * (R - 1))
    # 917 claim: return times of i -> rS mod K into [0, R-4) under i -> i+h
    L = R - 4
    for h in (53, 306, 359, 665):
        v = h * S % K
        print(f"  h={h}: hS mod K = {v if v < K // 2 else v - K}")
    # proof: for y in [0,L): y-106268811 in [0,L) if y>=106268811 (h=306); else y+110806957 < L iff y < L-110806957
    a306 = (306 * S) % K - K
    a359 = (359 * S) % K
    assert a306 == -106268811 and a359 == 110806957
    gap_lo, gap_hi = L - a359, -a306  # y in [gap_lo, gap_hi) needs 306+359=665
    print(f"  y in [{gap_lo},{gap_hi}) need 665 steps; y+{a306}+{a359} = y+{a306 + a359} in [0,L): {0 <= gap_lo + a306 + a359 and gap_hi - 1 + a306 + a359 < L}")
    print("  max centre gap 665 -> 665+252 = 917 consecutive indices contain a full window:", 665 + 252 == 917)
    e2 = K - (K // 4 + 916 * 10)
    print("E_2 example (m_2=3, B=10):", e2)


if __name__ == "__main__":
    main()
