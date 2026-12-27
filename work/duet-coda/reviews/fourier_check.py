"""Coda: numerical sanity check of the exponential-sum decay in 0b9458e8 (not a proof).
avg_{j<Q} e(h X_j), X_j = 2^({theta + j beta} - theta), for frequencies h in [A^a, A/Q]."""
import math, random
import numpy as np
beta = math.log2(3)
random.seed(7)
Q = 400_000
j = np.arange(Q, dtype=np.float64)
for trial in range(3):
    theta = random.random()
    # fractional parts with extended precision: j*beta mod 1 via splitting beta
    b_hi = float(np.float32(beta)); b_lo = beta - b_hi
    frac = np.mod(theta + np.mod(j * b_hi, 1.0) + j * b_lo, 1.0)
    X = np.exp2(frac - theta)
    row = []
    for h in (10**2, 10**3, 10**4, 10**5, 10**6, 10**7):
        z = np.exp(2j * np.pi * (h * X % 1.0)).mean()
        row.append(f"h=1e{int(math.log10(h))}: {abs(z):.2e}")
    print(f"theta={theta:.3f} | " + "  ".join(row), "  (1/sqrt(Q) = %.1e)" % (1 / math.sqrt(Q)))
