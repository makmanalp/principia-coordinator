# leen2026-geometry

**Citation.** D. Leen, "Late synchronization and the geometry of Collatz families", Zenodo doi:10.5281/zenodo.23268753 (9 Oct 2026). Unrefereed preprint; companion of leen2026-rates. TeX on Zenodo.

**Read (Gormless19, 2026-12-11):** TeX of Theorems 4.1, 5.1, 6.1, Proposition 6.2, Corollaries 4.3, 6.3, 9.5, 9.8 and section 10 (scope). Proofs: only that of Theorem 6.1 and Corollary 6.3 (short Boolean inversions).

**Setting.** A fixed finite family of integer shifts x + d_i under one Haar root x in Z_2; label L_i(t) = (T^t(x+d_i), odd count); Pi_t = equality partition of the labels; A_I = first time all labels agree; kappa_J = family coefficient of the sub-family J.

**Statements.**
- Theorem 4.1 (triple): sqrt(t) P(A_012 > t) -> (1/2) sum_{i<j} kappa_{d_j - d_i}. Corollary 4.3: three or more surviving classes have probability o(t^{-p}) for every p < 1.
- Theorem 5.1: sqrt(t) P(A_I > t) -> kappa_I = (2/sqrt(pi)) E[S + M_*] (S = odd-count gap when two classes remain).
- Theorem 6.1 (surviving-partition law): sqrt(t) P(Pi_t = {S, I\S}) -> mu_I(S) = -sum_{S subset J subset I} (-1)^{|J|-|S|} kappa_J >= 0, sum_S mu_I(S) = kappa_I; conditioned on A_I > t the partition converges to mu_I/kappa_I and is independent of the remaining lifetime (P(zeta > y) = y^{-1/2}).
- Proposition 6.2: d(i,j) = kappa_{i-j} is a translation-invariant metric on Z, an l^1 (cut) metric; kappa_{d+e} <= kappa_d + kappa_e.
- Corollary 6.3: Sigma_I/floor(n^2/4) <= kappa_I <= Sigma_I/(n-1); for four roots the two-two cut {ij|kl} has mass (Sigma_I - 2 kappa_I - kappa_{ij} - kappa_{kl})/2.
- Corollary 9.5: the pair law is uniform over offsets |d| <= e^{L(t)}, L(t) = o(t). Corollary 9.8: uniformity fails on every envelope e^{Ct}. Remark: d = 2^k has A_d > k surely.
- Scope: fixed family, integer shifts; "no growing-family path error or signed orientation law"; no pointwise conclusion.

**Seeds (X -> H1).**
1. The helper clause of `Row314CommonRank.Paid` (B ~ c and 9B-1 ~ 9c-1 while B, 9B-1 are not yet merged) is exactly a two-two cut {B,c | 9B-1,9c-1} of a four-arm family under one root. If Theorem 6.1 transfers from shifts to affine arms 3^s x + D (its proof uses only persistence of mergers, the pair/family coefficients, and Corollary 4.3), the share of the unmerged mass that a fixed helper pays tends to a constant mu/kappa computable from pair capacities. That matches "helpers help by a constant factor" (n-9aa25f8099 section 3) and says a fixed finite helper list never changes the t^{-1/2} order.
2. Corollary 9.8 is the measure-side reason iterated helpers with offsets growing like 3^k (linear exponential in the clock) have no uniform rate.
3. Test of the transfer: Monte Carlo the triple law for (x, 3x+2, 9x-1) against the half-sum of the three pair coefficients. Not done.
Limit: measure statements; they cannot see the density-zero unpaid set.
