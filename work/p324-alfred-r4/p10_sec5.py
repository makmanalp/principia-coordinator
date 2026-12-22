"""Section 5 of n-3eb3195778: the shapes S=2P+p, K=2Q+q from consecutive convergents P/Q > beta > p/q (Pandoro324)."""
from decimal import Decimal as Dm, getcontext
from math import gcd, ceil, log
getcontext().prec = 400
beta = Dm(3).ln() / Dm(2).ln()
# convergents
h0, h1, k0, k1 = 0, 1, 1, 0
x = beta; conv = []
for _ in range(40):
    a = int(x); h0, h1 = h1, a * h1 + h0; k0, k1 = k1, a * k1 + k0
    conv.append((h1, k1)); x = 1 / (x - a)
ln2 = Dm(2).ln()
for n in range(1, len(conv) - 1):
    (P, Q), (p, q) = conv[n], conv[n + 1]
    if not (Dm(P) / Q > beta > Dm(p) / q): continue
    S, K = 2 * P + p, 2 * Q + q
    c = K * (S - K * beta)
    Lam = float(ln2 * (S - K * beta))
    L = ceil(log(64 * K, 3))
    sig = S / K
    rhs2 = 4 * K * (1 + Lam) / (3 * Lam) * (2 * log(2) / K + Lam)
    U = int(L * sig) - 1
    print(f"P/Q={P}/{Q} p/q={p}/{q}: K={K} gcd={gcd(S,K)} qS-pK={q*S-p*K} K(S-Kb)={float(c):.3f} L={L} "
          f"rhs2/K={rhs2/K:.2f} 2^(U+1)/K={2**(U+1)/K:.1f} 2Q>L+2:{2*Q>L+2} q>K/3:{3*q>K} runs<=2+3L/5:{1+ceil(L*(sig-1))<=2+3*L/5}")
    if K > 10**25: break
