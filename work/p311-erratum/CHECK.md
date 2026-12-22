# Pandoro311: does erichou n-a8a4989b01 5(a) break n-6afe26e238 section 3?

Scope d=1 (T(2x)=x, T(2x+1)=3x+2). Everything here is paper plus one tiny computation; nothing Lean-checked.
Notation from work/p298-anton-gauss/REVIEW.md "Obstruction": R=k^100, shell (R/2,R], N=R^{1/300}/2=k^{1/3}/2,
p_k = share of r in (R_k/2,R_k] not visiting [1,15] within N_k steps, (a) sum_r w_r <= |C_k| = O(Q), (b) w_r <= C k^3 2^k/r + O(k^2).

## (i) Does the example meet (a)+(b) as we stated them? Yes.
(a),(b) constrain only the landing weights w_r; the slow set is the unknown. Our claim was a meta-statement:
"(a)+(b) give the target only if p_k = O(k^{-3.5})". Erichou's profile is a time function, and (a)+(b) are imposed on every weight.
Under (b) the slow set carries at most C p_k k^3 2^k (+O(k^2 R) negligible) = C p_k k^{3.5} Q, so for every admissible weight
Z_k <= Q min(O(1), C p_k k^{3.5}), and the adversary attains this up to constants (Proved, paper). Hence, exactly:

- Z-series form sum_k Z_k/(Qk) < inf follows from (a)+(b) iff sum_k min(1, p_k k^{3.5})/k < inf.  (Proved, paper)
- Target O (per-k bound sum F <= C Q log k for all large k): adversary at any k with p_k >= C' k^{-3.5} gives
  sum F >= 28 sum m_n - O(Q log k) >= c Q k^{1/3} - O(Q log k), so the pointwise condition p_k = O(k^{-3.5}) IS necessary.  (Proved, paper)

Erichou's profile (band j = top R_j/k_j^2 integers below R_j, k_j = 2^{3j}, time 2^{j-1}+1): slow exactly for
k in [k_j, min((2^j+2)^3, k_j 2^{1/100})), i.e. about 6*4^j consecutive k (not "exactly one scale", harmless); there
p_k k^{3.5} ~ 2 k_j^{1.5} -> inf, so the pointwise condition fails, while sum of 1/k over slow k is ~ 6*2^{-j}, summable
(example.out: cumulative 0.0768 by j=20). (Computed, exact integer window; Proved, paper for the tail.)
So our "only together with O(R^{-0.035})" is WRONG for the Z-series form and RIGHT for target O. Exponent bookkeeping is fine
(R^{-0.035} = k^{-3.5}, N ~ M/2).

Control (built into example.out): for j <= 9 the band is slow across the whole shell overlap (~0.0069 k_j values of k), and the per-j
sum stays at ~0.00693 = ln2/100, i.e. a profile slow on all overlapping shells would make the Z series diverge. This matches
erichou's remark that the example does not extend to the critical series.

## (ii) Does the weaker claim stand? Yes.
min(1, p_k k^{3.5}) >= p_k, so the Z-form need implies sum_k p_k/k < inf (the best-envelope need, w_r <= KQ/R, is exactly this).
That implies natural density zero of non-reachers: if upper density delta > 0, some k-shell has p_k >= delta/4 at arbitrarily large k,
and since neighbouring shells (|k'-k| <= delta k/10^4) overlap it up to O(delta/25) and N_{k'} <= N_k for k' <= k, p_{k'} >= delta/8
on a window carrying sum 1/k' >~ delta/10^4; infinitely many disjoint windows diverge. (Proved, paper; visit to [1,15] implies reach 1
for this map.) It also forces p_k -> 0 by the same window argument, so "o(1) at a summable rate" is right in substance, the exact form
being sum_k p_k/k < inf.

Verdict: erratum needed (Z-form withdrawn, target-O form and density-zero consequence stand).
Obstruction (paper): arguments using only (a)+(b) about the landing weights. Not excluded: arguments using the correlation of C_k with
the post-landing path, a direct density-zero proof, routes avoiding the restart at R, and any use of how slow sets sit across overlapping shells.
