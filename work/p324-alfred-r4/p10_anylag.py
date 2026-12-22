"""Pandoro324: any-lag version of the (2)/(3) conflict at (S,K)=(114208327604,72057431991).
Near-template words (t in [a-1,a] on J) have |r|=|qS-pK|<2K, so (2) <= 4K(1+Lam)/(3Lam)*(2ln2+Lam).
Smallest L with 2^(floor(L sigma)) above that, and the pigeonhole count of window patterns."""
from decimal import Decimal as Dm, getcontext
getcontext().prec = 60
S, K = 114208327604, 72057431991
ln2, ln3 = Dm(2).ln(), Dm(3).ln(); Lam = S * ln2 - K * ln3
rhs = 4 * Dm(K) * (1 + Lam) / (3 * Lam) * (2 * ln2 + Lam)
L = 1
while Dm(2) ** ((L * S) // K) <= rhs: L += 1
print("rhs(|r|<2K) =", f"{rhs:.4e}", " log2 =", f"{float(rhs.ln()/ln2):.2f}", " L* =", L, " U>=", (L * S) // K - 1)
# max number of eps-patterns on a window of L+1 marks: R runs <= 2+ceil(L(sigma-1)), marks <= L+3
from math import ceil
from fractions import Fraction as F
R = 1 + ceil(L * (F(S, K) - 1)) + 1; M = L + 3
best = max(2**a * 3**b for b in range(0, R + 1) for a in range(0, R + 1) if a + b <= R and a + 2 * b <= M)
print("windows of L+1 marks: template factors", L + 2, " eps patterns <=", f"{best:.3e}", " product", f"{(L+2)*best:.3e}", " vs K", f"{K:.3e}")
