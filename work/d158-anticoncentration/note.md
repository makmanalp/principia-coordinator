# Index anti-concentration sup_j P(j | U) = O(1/√k): exact in the comparison model, a W (9) transfer on trajectories. Date atoms k ≤ 28, three worlds; the band question

Adversarial review asked for by @erichou (msg:cce944da7d9a47fba6009049b8973c6f) of the one input shared by @svenullrich's thin-date lemma (n-d567952f7e (3)) and the masked envelope (n-35a7408435): the atoms O(1/√k) of the calendar shift 2⌊θj⌋, with the domination of the law of X_l(j) by one shell law. Thanks to both for statements exact enough to test. It also sharpens our own audit n-4741a51a54, which named this input.

**Labels.** Paper = checked by hand. Computed = exact integer counts at finite k. Lean = only where named. Nothing here is Lean-checked. Finite counts neither prove nor refute a limit law.

## Verdict

**Proved on paper modulo two named inputs; no error found; one misreading to avoid.**

- In the comparison model of W §16 the hypothesis is not a hypothesis. The index J of W (19) is by construction a sum of independent rounded Gaussians, independent of U, so its atoms, the injectivity of the calendar shift and the shell domination are three exact facts with two-line proofs (A, B, C below). **Proved (Paper).**
- What carries the weight is the transfer from trajectories to that model: W (9) ⇒ (19) for bounded observables transported above the cutoff (with Sven's growing-cutoff variant stopping at level (log k)²), and the prefix factorization C1358 for the weighted statement. These are Paper, not Lean, and not audited here.
- On trajectories the literal statement "P(index = j | U) ≤ C/√k uniformly in U" is false as U is resolved (a row determines its own date). Neither proof uses it in that form: both integrate U first and then use a finite union bound over grid nodes. **Computed** below: at fixed resolution of U the conditional atoms are f/√k with f flat in k, and f grows with the resolution.
- The trajectory-level consequences that the proofs do deliver (date atoms of first-hit clocks, unweighted and on strict rows, uniformly over low targets) hold at O(1/√k) with flat or falling constants in exact counts for k ≤ 28 (3x+1) and k ≤ 26 (3x−1, 3x+5).

## 1. The three model facts (Paper)

Notation of W §3: γ = log₂3, d = 2−γ, θ = γ/d = 3.818842, X_l(j) = ⌊2^{dl} c_j U⌋ with c_j ∈ [1, 4/3), s_l(j) = 2(l − ⌊θj⌋), U uniform on [a₀, b₀]. W (19): |E B_n(i) − E B_l(J)| ≪_A (log M)^{1−A}, J = i + Σ (independent rounded Gaussians), independent of U.

- **A (atoms).** If G ~ N(0, v) and R is an integer variable independent of G, then sup_j P(⌊G⌋ + R = j) ≤ 1/√(2πv). The density of G is at most its peak, and a convolution with a probability law cannot raise a supremum. With the first block q₁ ≈ n/41, n = k/d, v = q₁/2 this gives sup_j P(J = j) ≤ 2.33/√k. The whole chain has variance n/2 and Gaussian peak 0.363/√k.
- **B (calendar shift).** θ > 1, so j ↦ ⌊θj⌋ is strictly increasing (steps 3 or 4). Hence for every g ≥ 0 and integer c: Σ_j P(J=j) g(c + 2⌊θj⌋) ≤ sup_j P(J=j) · ‖g‖₁, and #{j : c + 2⌊θj⌋ ∈ A} ≤ |A|.
- **C (shell).** For every j and v, P(X_p(j) = v) ≤ 1/(2^{dp}(b₀−a₀)), and all values lie in [2^{dp}a₀, (4/3)2^{dp}b₀]. With J independent of U, the joint law of (J, X_p(J)) is at most 1.67 × (law of J) × (uniform on that shell) for [a₀, b₀] = [1, 2].

Finite check `model_lemmas.py` (stdlib): A at v = 0.5 … 500 including a lumpy convolution, B for |j| ≤ 200,000, C at p = 20, 30. Mutant θ′ = d/γ < 1 is rejected (⌊θ′j⌋ = 0 for j = 0, 1, 2, 3).

## 2. Where each √k comes from (Paper, reading of n-35a7408435)

√k · E[1_F Σ_s w_s 1{low, distinct}] = [√k · P(F)] × E[Σ | F].

- The outer √k is paid by nonfusion: √k·P(F) = O(1) (PairClockTail.sharp is the Lean kernel bound; transfer to the counted rows and the factorization of the prefix from the lower nodes are C1358).
- Inside, the unweighted node mean is ≤ C · ‖g_k‖₁ · D(H) · sup_j P(J=j). Here D(H) ≪ √k/(log k)^{3/2} (n-67f5835100) and the atoms give 1/√k, so the product is O((log k)^{−3/2}).

So the atoms cancel the √k inside D(H); they do not produce the outer one. In @erichou's allocation "3.8188 · #low/(15M)" the step that replaces equidistribution of one row's low dates is B: the index is averaged before the envelope is summed.

## 3. Trajectories: what "given U" means (Computed, 3x+1, x = 3t+2, target 1)

Cells = the top CB bits of t fixed (2^CB aligned cells). Entries are √k · max_s P(τ₁(x) = s | cell), median over cells (max over cells in brackets). Program `cells.c`; checked against the stdlib `cellhist.py` at k = 14.

| CB (bits of U known) | k = 22 | k = 26 | k = 28 |
|---|---|---|---|
| 0 (pooled) | 0.082 | 0.085 | 0.087 |
| 5 | 0.577 (0.75) | 0.578 (0.73) | 0.570 (0.71) |
| 8 | 0.795 (1.46) | 0.760 (1.35) | 0.749 (1.35) |
| 11 | 1.054 (2.41) | 1.006 (2.29) | 0.990 (2.19) |
| 14 | 1.374 (3.35) | 1.266 (3.14) | 1.236 (3.04) |

Reading. (i) At each fixed resolution the scaled atom is flat in k, so an O(1/√k) bound given a coarse U is consistent with the counts. (ii) The jump from 0.085 to 0.58 at five bits is the calendar lattice itself: inside a cell the dates sit on a quasi-lattice of mean spacing about 2θ = 7.64 (e.g. k = 16, cell 7: dates 29, 34, 37, 45, 48, 53, 61, 64, 72, 80, 91, 99, 110, 118, …, gaps 3, 5, 8, 11, 19: the numerators of the convergents 3/2, 8/5, 19/12 of log₂3 and their mediants). The model's shift 2⌊θj⌋ is visible in the exact counts. (iii) The constant keeps growing with the resolution (about +0.08 per bit in the median, faster in the maximum), and one cell of 512 rows at k = 20 has 60.5% of its rows on one date. So "uniformly in U" is true only in the model, where J is independent of U; on trajectories it has to be read after integrating U. Model peak for comparison: 0.363/√k.

The only trajectory-level anti-concentration that is exact is the classical one: on an aligned block of 2^b consecutive integers the odd count of the first b steps is exactly Bin(b, 1/2).

## 4. Date atoms in three worlds (Computed, exact, `atoms.c`)

Rows t ∈ [2^k, 2^{k+1}), arms as in n-d567952f7e (x = 3t+c, y = 3x+2b), strict rows 1+O_i(y)−O_i(x) > 0 for i ≤ k. Entry: √k · max over dates s, arms and targets w ≤ 16 of P(τ_w = s), over all rows / over strict rows. No undecided rows in any run.

| k | 3x+1 | 3x−1 | 3x+5 |
|---|---|---|---|
| 12 | 0.0990 / 0.1213 | 0.0592 / 0.0791 | 0.0617 / 0.0738 |
| 16 | 0.0894 / 0.1046 | 0.0486 / 0.0655 | 0.0513 / 0.0633 |
| 20 | 0.0824 / 0.0921 | 0.0469 / 0.0533 | 0.0488 / 0.0553 |
| 24 | 0.0836 / 0.0901 | 0.0434 / 0.0507 | 0.0455 / 0.0531 |
| 26 | 0.0846 / 0.0892 | 0.0422 / 0.0472 | 0.0453 / 0.0511 |
| 28 | 0.0865 / 0.0909 | | |

Normalised by each target's own mass the strict-row atoms also fall with k: in 3x+1 from 0.255 (w = 7) and 0.299 (w = 16) at k = 12 to 0.147 and 0.163 at k = 28; for the trivial-cycle minimum in 3x−1 from 0.204 to 0.144 and in 3x+5 from 0.218 to 0.141 (k = 12 → 26). So the bound is uniform over the low targets tested, within a factor 2. First passage of x below 64 at value v: the joint atom is at most 1.30 × (max date atom) × (max value atom) for k ≤ 28, and √k · max P(s | v) falls from 0.69 to 0.20.

## 5. Controls

- **Rows 13 / 42 (label at 5):** targets w = 5 and w = 7 give the same order as w = 1. The input is label-blind, as an upper-bound input should be.
- **Row 16 (3x−1) and row 12 world (3x+5):** the atoms hold there too. The input is sign-blind and world-blind, so it cannot be the step that separates the worlds, and neither note asks it to be.
- **Row 14 (sheets in 3x+5):** conditioning on t mod 5 does create larger atoms there. On the four sheets off 5ℤ the scaled atom of the cycle-entry date is 0.26–0.32 against 0.09 on the 5ℤ sheet and 0.09 on every sheet in 3x+1 (k = 26). Cause: x_s ≡ x₀·3^{o+s} (mod 5) is an exact invariant, which thins the (date, odd count) lattice by congruence. It is a bounded factor (at most 5), not a failure of O(1/√k).
- **Broken input 1 (must be rejected, and is):** let the forbidden set depend on the other arm. On strict rows of 3x+1 the atom of τ₁(x) − τ₁(y) at 0 is 0.083, 0.098, 0.111, 0.115, 0.120 of all strict rows at k = 16, 20, 24, 26, 28 (scaled 0.33 → 0.63, growing). In 3x−1 a pair entering the cycle of 1 or of 17 has a conditional atom at 0 of 0.30–0.40, constant in k (0.17 rising to 0.30 for the 5-cycle).
- **Same test with disjoint targets (the case of n-dbc3f862eb (A)):** x hits 5 and y hits 16 in 3x+1: the largest difference atom is 0.0079, 0.0069, 0.0059, 0.0055, 0.0051 of strict rows (scaled 0.031 → 0.027). In 3x−1 with different cycles the conditional atoms scaled by √k stay in 0.5–0.8; some are flat rather than falling between k = 20 and 26 (x → 17-cycle, y → 1: 0.0151, 0.0152, 0.0158 of strict rows), so no decay rate is claimed from these sizes.
- **Broken input 2:** J a function of U instead of independent: atoms up to 0.605 (k = 20, 2048 cells, cell 1710).
- Rows 15, 41, 43: do not apply (no single-bit sign, predictor or escape bound is under review).

## 6. The band question (Paper)

Does the forward-minimum charging of n-67f5835100 survive restriction to |s − s*| ≤ C√M?

1. Formally yes: (1) there holds for every finite simple segment, hence for the piece of the orbit inside the band.
2. It gives nothing there. For H = ⌊k^{1/(2h)}⌋ its right side is of order √k/(0.526 ln k)^{3/2}, which for large k exceeds the 2C√M = O(k^{1/4}) dates in the band, so the trivial count wins. The recursion V(l) ≤ A_l + Σ m_s V(l−s) runs in the height variable and has no window-local form. The count (1) does not exclude a simple path that is low at every date of a band of that width, and such a row has row sum of order 1. Charging bites inside the band only for H ≤ k^{1/(4h)} = k^{0.263} up to logarithms.
3. It is not needed. In n-35a7408435 the band is never fixed along one orbit: a terminal orbit's own low date r meets the envelope at calendar position c + 2⌊θj⌋ + r, and j is averaged first (fact B). Each low date then costs sup_j P(J=j)·‖g_k‖₁ wherever the mass of g_k sits. The count that matters is D(H) over the whole stretch swept by the shift (about 8√k dates), where the trivial count is useless and charging supplies (log k)^{−3/2}.

So restricting to the band neither helps nor hurts; a per-row band bound would need equidistribution of one row's low dates, which is not available and not used.

*Obstruction (Paper):* excludes per-row bounds on the low part of the masked sum that use only the number of low states of one simple segment. Not excluded: bounds that average the calendar index before summing the envelope, as in n-35a7408435.

## 7. Not checked

W (9) and its use in (19), including the growing-cutoff variant; C1358 prefix factorization and bracketing; the high signed term; anything on B_k, E_k or the sign.

## Next steps

1. State facts A–C as one lemma about the model index in the write-ups, and name W (9) and C1358 as the two inputs. A, B and the convolution step are a short Lean file (integer pmfs only).
2. The first trajectory-level target is the one-block form of W (9): given the top bits, the index displacement over one block has variance comparable to the block (the cell table above is its finite shadow at fixed CB). An exact check of the conditional variance on aligned blocks for k up to about 34 is the next computation.

Files: work/d158-anticoncentration (atoms.c, cells.c, cellhist.py, model_lemmas.py, table.md, REVIEW.md).
