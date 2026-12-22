"""Erichou's 5(a) profile: band j = top floor(R_j/k_j^2) integers <= R_j=k_j^100, k_j=2^(3j), time 2^(j-1)+1.
Slow at k iff band meets (R_k/2,R_k] and time > N_k = k^(1/3)/2  <=>  k < (2^j+2)^3 (exact integer test).
Reports: #slow k, sum 1/k over them, and p_k*k^3.5 at k=k_j (pointwise condition p_k=O(k^-3.5) fails iff this -> inf)."""
import math
def run(j: int) -> tuple[int, float, float]:
    kj = 2 ** (3 * j)
    lo, hi = kj, (2 ** j + 2) ** 3  # band top ~R_j needs k>=k_j; slowness needs k<hi
    # shell condition R_k/2 < R_j - band  <=>  100 ln k - ln 2 < 100 ln kj (band negligible)
    kmax = math.floor(kj * 2 ** (1 / 100))
    ks_hi = min(hi - 1, kmax)
    n = max(0, ks_hi - lo + 1)
    s = math.log((ks_hi + 0.5) / (lo - 0.5)) if n else 0.0
    p = 2.0 / kj ** 2  # band share of shell (R_kj/2, R_kj]
    return n, s, p * kj ** 3.5
tot = 0.0
for j in range(2, 21):
    n, s, q = run(j)
    tot += s
    print(f"j={j:2d} k_j=2^{3*j:<3d} slow_k={n:>14d} sum1/k={s:.3e} cum={tot:.4f} p*k^3.5={q:.3e}")
