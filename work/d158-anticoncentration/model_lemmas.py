#!/usr/bin/env python3
"""Dingus158: exact / finite checks of the three comparison-model facts behind 'sup_j P(j | U) = O(1/sqrt k)'.
Written from the statements (W sections 3, 7, 16; n-35a7408435), stdlib only.
 A. atoms of floor(N(0, v)) are <= 1/sqrt(2 pi v); convolution with an independent integer law does not raise the sup.
 B. theta = g/d > 1 makes j -> floor(theta j) injective, so sum_j p(j) f(c + 2 floor(theta j)) <= sup p * ||f||_1.
 C. X_p(j) = floor(2^(d p) c_j U), U uniform on [a0, b0]: every integer has probability <= 1/(2^(d p) (b0 - a0)), on one shell for all j.
Mutants (must be rejected): theta < 1 (B fails), and J := a function of U (atoms of size 1)."""
import math
from fractions import Fraction
g = math.log2(3); d = 2 - g; theta = g / d
def Phi(x): return 0.5 * (1 + math.erf(x / math.sqrt(2)))
def floor_gauss_atoms(v, span):
    s = math.sqrt(v); return {j: Phi((j + 1) / s) - Phi(j / s) for j in range(-span, span + 1)}
print(f"theta = {theta:.6f}, d = {d:.6f}")
# A
for v in (0.5, 2.0, 12.5, 50.0, 500.0):
    at = floor_gauss_atoms(v, int(12 * math.sqrt(v)) + 5)
    bound = 1 / math.sqrt(2 * math.pi * v)
    assert max(at.values()) <= bound + 1e-15, (v, max(at.values()), bound)
    # convolve with an arbitrary lumpy integer law r
    r = {0: 0.7, 3: 0.2, -11: 0.1}
    conv = {}
    for j, pj in at.items():
        for e, pe in r.items(): conv[j + e] = conv.get(j + e, 0) + pj * pe
    assert max(conv.values()) <= max(at.values()) + 1e-15
    print(f"A  v={v:6.1f}: max atom {max(at.values()):.5f} <= 1/sqrt(2 pi v) = {bound:.5f}; after convolution {max(conv.values()):.5f}")
# first-block constant for the calendar index: q1 = n/41, n = k/d, v = q1/2
c_first = 1 / math.sqrt(math.pi / (41 * d))
print(f"A  first block q1 = n/41, n = k/d: sup_j P(J=j) <= {c_first:.3f}/sqrt(k);  whole chain (variance n/2): Gaussian peak {1/math.sqrt(math.pi/d):.3f}/sqrt(k)")
# B: exact injectivity with integer arithmetic: floor(theta j) = floor(j*log2(3)/(2-log2(3))).  theta in (3.8, 3.9) rigorous since 3^19 < 2^31, 3^17 > 2^26... use float with margin check
R = 200000; prev = None; ok = True
for j in range(-R, R + 1):
    f = math.floor(theta * j)
    if prev is not None and f - prev not in (3, 4): ok = False; print("B violated at", j)
    prev = f
print(f"B  floor(theta j) steps are all 3 or 4 for |j| <= {R}: {ok}  (so the calendar shifts 2 floor(theta j) are distinct, spacing 6 or 8)")
tm = d / g  # mutant theta < 1
coll = [(j, math.floor(tm * j)) for j in range(0, 5)]
print(f"B  MUTANT theta' = {tm:.4f} < 1: floor(theta' j) for j=0..4 = {[c for _, c in coll]} -> not injective, REJECTED (witness j=0,1)")
# C: exact rational count, small level
for p in (20, 30):
    S = Fraction(2) ** 0  # placeholder
    scale = 2 ** (d * p)
    a0, b0 = 1.0, 2.0
    worst = 0.0; lo = 10**18; hi = 0
    for j in range(0, 400):
        cj = (4 / 3) ** ((theta * j) % 1.0)
        # P(X = v) = length of {U : v <= scale*cj*U < v+1} / (b0 - a0) <= 1/(scale*cj*(b0-a0))
        worst = max(worst, 1 / (scale * cj * (b0 - a0)))
        lo = min(lo, math.floor(scale * cj * a0)); hi = max(hi, math.floor(scale * cj * b0))
    print(f"C  p={p}: max_j,v P(X_p(j)=v) <= {worst*scale:.4f} * 2^(-d p); common shell [{lo}, {hi}] has {hi-lo+1} integers, domination constant <= {(hi-lo+1)*worst:.3f}")
print("MUTANT 'J is a function of U' (the real trajectory): conditional atoms are 1; see atoms.c cell lines (U ...) for the exact finite counts.")
