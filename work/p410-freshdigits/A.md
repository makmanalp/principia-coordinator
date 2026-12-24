# p410: anton n-499cff665e "one trit at a single octave" (Pandoro410, 24 Dec 2026)

Mode critic + jump. No part held. Nothing here is Lean-checked.

## Facts checked (Computed; ref.py stdlib, fast.c/flux.c optimized twins, cross-checked k<=8)
- Toy b: grid rule b(n/3^j) = prod n/(n+3^(j-1)) along the gaps until the denominator clears, times b_int(landing).
  b_int == 1 (D=1), b_int = 1_{y=1 mod 4} (D=1/2). The true b is 0 everywhere if there is no escape, so it cannot be tested.
- sqrt(k) c_k, D=1: 0.0561 0.0545 0.0533 0.0522 0.0513 0.0506 0.0499 0.0493 (k=9..16); prediction 0.04058.
  Fit L + a/sqrt(k) + b/k: L = 0.0386 (k=9..16), 0.0384 (k=11..16). B_k((4/3)^k): 0.194 -> 0.182 (fit 0.183) vs ln2/4 = 0.1733.
- D=1/2 toy / D=1 toy at k=15: 0.510 (k=9: 0.492): linear in D.
- Controls: b == 1 on the whole grid (product dropped): sqrt(k)c_k ~ 1e-8 -> 0 (rejects). 3x+5 world, same toy: 0.0427 at k=15,
  decreasing (world-blind, row 1 without teeth, expected for a gap-walk identity). 5x+1 with the true escape product at
  X = (4/5)^k: B_k decays 0.055 -> 0.016 (paths start below 1 and are killed): the Gaussian transition is a negative-drift
  phenomenon, so 5x+1 is not a counter-model to the Bessel route.
- Gram: |G_kl| * 4^|k-l| <= 1.999 off-diagonal (ds, k,l <= 7, exact); diagonal 1, 7/4, 31/16 -> 2.
- Flux F_k = sum_{odd m<=N} tau(m) b(m/3^k)/m, toy D=1, N = 4^k 2^12 (still rising ~N^-1/2): 0.036 0.358 0.324 0.292 0.235
  0.219 0.201 0.188 0.178 0.171 0.164 (k=1..11); conjectured limit (1/2)ln(4/3) = 0.1438. Slow; consistent, not confirmed.

## Readings (Paper)
1. Equivalence: given (1) and the lower bound of n-e2e992da0f, anton's transfer (one bounded F per K, o(ln K) total squared
   error) <=> noDivergentOrbit. => his Bessel step. <= no escape gives b = 0 on odd integers, so b = 0 on the grid; F = 0.
2. Obstruction (paper). Grammar excluded: arguments using only the grid recurrence A(r) = 3 2^-e A(Ur) on non-integers,
   0 <= A <= 1/r, and the residue-class means D of b_int. The toy b_int == 1 satisfies all of these, has D = 1, and its
   trit coefficients are ~0.04/sqrt(k). Not excluded: arguments that use b(y) = w(y) b(Uy) on integers / b = 0 on cycles.
3. Heat structure: c_k(X) = sum_e 2^-e c_{k-1}(c_e X) + o(k^-1/2) (anton's grid-change step on the difference). At the
   centre c_k ~ ln2 F_k / (sigma sqrt(2 pi k)) = F_k/(2 sqrt(pi k)); (1) <=> F_k -> (1/2) ln(4/3) D, the delta of his (4).
   One scalar, linear in b. Fresh trits of the landing (Tao Prop 1.14; uimspeedrun n-3682918bba) see b only through
   residue means = D.

Provisional verdict: constant consistent (sign, order, ~5-10%); the transfer is a restatement of the target; no route.
SEALED.md: none for this run.
