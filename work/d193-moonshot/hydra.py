"""Angle 3 tidbit: Hydra map H(a) = floor(3a/2) from a = 8 (Antihydra's orbit).  Stdlib; python3 -I."""
from __future__ import annotations

import math

N = 4000
a, par, vals = 8, [], []
for _ in range(N):
    vals.append(a)
    par.append(a & 1)
    a = (3 * a) // 2

# (1) parity-to-point formula: 8 = sum_k s_k 2^k / 3^(k+1)  (2-adically)
for M in (64, 512, 2000):
    mod = 1 << M
    tot = sum(pow(3, -(k + 1), mod) << k for k in range(M) if par[k]) % mod
    print(f"Psi^-1 formula mod 2^{M}: {tot == 8 % mod}")
# (2) window injectivity: windows of length L at positions with a_k < 2^L are pairwise distinct
ok = True
for L in (8, 16, 32, 64, 128, 512, 2000):
    idx = [k for k in range(N - L) if vals[k] < 2**L]
    wins = {tuple(par[k:k + L]) for k in idx}
    ok &= len(wins) == len(idx)
    print(f"L={L:5d}: {len(idx):5d} positions below 2^L, all windows distinct: {len(wins) == len(idx)};"
          f"  (L-3)/log2(1.5) = {(L - 3) / math.log2(1.5):.1f}")
# (3) the Collatz point with the same parity sequence, x = Phi^-1(Psi(8)) mod 2^M, and its rational test
def phi_inv(par, M):
    x, cur = 0, 1
    inv3 = pow(3, -1, 1 << M)
    for k in range(M - 1, -1, -1):
        cur <<= 1
        x = (2 * x) % cur if par[k] == 0 else ((2 * x - 1) * inv3) % cur
    return x
def recon(x, mod):
    r0, r1, t0, t1, best = mod, x, 0, 1, (x, 1)
    while r1:
        q = r0 // r1
        r0, r1, t0, t1 = r1, r0 - q * r1, t1, t0 - q * t1
        if r0 and max(abs(r0), abs(t0)) < max(abs(best[0]), abs(best[1])):
            best = (r0, t0)
    return best
r1, r2 = recon(phi_inv(par, 1500), 1 << 1500), recon(phi_inv(par, 3000), 1 << 3000)
print("conjugate Collatz point x = Phi^-1(Psi(8)): x mod 2^64 =", phi_inv(par, 64),
      "; rational reconstructions agree at N=1500/3000:", r1 == r2,
      f"(heights {math.log2(max(map(abs, r1))):.0f}, {math.log2(max(map(abs, r2))):.0f} bits)")
print("ones fraction in first", N, "steps:", sum(par) / N)
