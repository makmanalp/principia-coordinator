"""Free floor F(S,K) = (3^K-2^K)/(2^S-3^K) for positive cycles, band controls, 1-cycle-word controls (Computed, exact ints)."""
from __future__ import annotations
import math, sys
from decimal import Decimal, getcontext
from fractions import Fraction
sys.path.insert(0, "<repo>/work/p346-pooling-classical")
from control_band import cycles  # our own code

LN2, LN3 = math.log(2), math.log(3)

def word_from(m: int, d: int) -> tuple[int, int, int]:
    """Return (S, K, N) for the T_d cycle through odd m: 2^S m = 3^K m + d*N."""
    x, s, S, K, N = m, 0, 0, 0, 0
    while True:
        if x % 2:
            N = 3 * N + 2**S  # builds sum 3^(K-1-j) 2^(s_j)
            K += 1
            x = 3 * x + d
        x //= 2; S += 1
        if x == m:
            return S, K, N

def controls() -> None:
    tot = band = bad_floor = bad_den = 0
    band_lams, rows = [], []
    for d in range(1, 400, 2):
        if d % 3 == 0:
            continue
        for m, (S0, K0, _) in cycles(d, 4000).items():
            if math.gcd(m, d) != 1:
                continue
            S, K, N = word_from(m, d)
            assert (S, K) == (S0, K0)
            Dl = 2**S - 3**K
            assert (2**S - 3**K) * m == d * N  # cycle equation
            tot += 1
            if Dl // math.gcd(Dl, N) != d:
                bad_den += 1
            if m * Dl < d * (3**K - 2**K):  # free floor m >= d F
                bad_floor += 1
            lam = S * LN2 - K * LN3
            D = 3 * (m / d) * lam
            F = (3**K - 2**K) / Dl
            if D < 1:
                band += 1; band_lams.append(lam)
            rows.append((d, S, K, m, lam, D, 3 * lam * F))
    print(f"controls: {tot} primitive; d == Delta/gcd(Delta,N): fails {bad_den}; floor m >= d*F fails {bad_floor}")
    print(f"band D<1: {band}; min Lambda among band controls = {min(band_lams):.4f}")
    small = [r for r in rows if r[4] < 0.9]
    print(f"controls with Lambda<0.9: {len(small)}; min D among them = {min(r[5] for r in small):.3f}" if small else "none with Lambda<0.9")
    for r in [r for r in rows if (r[0], r[2], r[3]) in {(41, 8, 1), (101, 6, 7)}]:
        print("  example (d,S,K,m,Lambda,D,3*Lambda*F) =", r[:4], f"{r[4]:.4f} {r[5]:.4f} {r[6]:.4f}")

def one_cycle_word(S: int, K: int) -> None:
    Dl = 2**S - 3**K; N = 3**K - 2**K
    g = math.gcd(Dl, N); d1 = Dl // g; m = N // g
    s2, k2, n2 = word_from(m, d1)
    assert (s2, k2) == (S, K) and n2 == N
    getcontext().prec = 60
    lam = float(Decimal(S) * Decimal(2).ln() - Decimal(K) * Decimal(3).ln())
    print(f"1-cycle word ({S},{K}): world d1 has {d1.bit_length()} bits, m={m.bit_length()} bits, m/d1 = F = {float(Fraction(N, Dl)):.6g}, D_eff = 3*Lambda*F = {3*lam*float(Fraction(N, Dl)):.6f}")
    # negative control: a floor stronger by the last term (3^K - 2^(K-1)) must FAIL here
    assert m * Dl < d1 * (3**K - 2**(K - 1))
    print("   mutated floor (3^K-2^(K-1))/Delta rejected on this cycle (as it must)")

def band_pair() -> None:
    getcontext().prec = 80
    S, K = 325919355854421968365, 205632218873398596256
    lam = Decimal(S) * Decimal(2).ln() - Decimal(K) * Decimal(3).ln()
    X = Decimal(2) ** 71
    F = 1 / (lam.exp() - 1)  # (2/3)^K term is below 10^-10^19
    print(f"band pair: Lambda = {lam:.6e}, D = 3*X*Lambda = {3*X*lam:.4f}, 1/(3 Lambda) = 2^{float((1/(3*lam)).ln()/Decimal(2).ln()):.3f}, F = 2^{float(F.ln()/Decimal(2).ln()):.3f}, 3*Lambda*F = {3*lam*F:.6f}")

if __name__ == "__main__":
    controls()
    for S, K in [(8, 5), (65, 41), (485, 306), (24727, 15601)]:
        one_cycle_word(S, K)
    band_pair()
