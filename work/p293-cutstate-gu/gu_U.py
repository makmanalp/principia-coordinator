"""Pandoro293: Gu's Thm 1.2 (n-046244d718) turned into an upper bound on the max height of a cycle with m minima,
started at its global minimum: h_max <= U(m) := H*(1 + alpha*sum_{j<m} e^{F(j)}) + m, H = max(9283000, h_min).
Also K <= H*sum_{j<m} e^{F(j)}.  Float log10 only (an order-of-magnitude bound, not a certificate)."""
import math

ALPHA = math.log2(3) - 1


def F(j: int) -> float:
    return min(max(16, 0.348508 * j), max(26, 0.324274 * j + 0.096), max(28, 0.319658 * j + 0.19))


def U(m: int, H: float = 9283000.0) -> tuple[float, float]:
    s = sum(math.exp(F(j)) for j in range(m))
    return H * (1 + ALPHA * s) + m, H * s


for m in (2, 14, 92, 170, 300):
    u, kb = U(m)
    print(f"m={m:>3}: U(m) ~ 10^{math.log10(u):.2f} bits (h_max bound); K <= 10^{math.log10(kb):.2f}")
