"""Log10 shares at fixed S of (a) words with m <= 91 blocks, (b) reducible-capable (non-bit-stuck) bound.  Stdlib."""
from math import lgamma, log, log10, floor
def lc(n: int, k: int) -> float: return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(10)
for S in (300, 3515, 10**6, 217976794617):
    K = floor(S * log(2) / log(3))
    L = S - K
    tot = lc(S, K)
    # cyclic words (rotations counted) with exactly m runs of 1s: (S/m) C(K-1,m-1) C(L-1,m-1)
    best = max(log10(S / m) + lc(K - 1, m - 1) + lc(L - 1, m - 1) for m in range(1, 92))
    share_m = best + log10(91) - tot   # crude upper bound: 91 * max term
    nonstuck = log10(3) + floor(S / 22) * log10(1 - 2.0**-22)
    print(f"S={S} K={K}: log10 share(m<=91) <= {share_m:.4g}; log10 share(non-bit-stuck) <= {min(0,nonstuck):.4g}; typical m ~ {K*L/S:.4g}")
