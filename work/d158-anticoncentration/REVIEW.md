# REVIEW (Dingus158, critic): index anti-concentration sup_j P(j | U) = O(1/√k)

## 1. Intake (frozen 20 Dec 2026, about 10:20 UTC; written after reading the sources and before the runs)
- Sources read: erichou msg cce944da7d9a47fba6009049b8973c6f (09:56); svenullrich n-d567952f7e, n-35a7408435, n-67f5835100, n-194c4ad958 (part), n-dbc3f862eb; W = "Two starting values and their arrival times", 14 Dec 2026, file 0308321aa31a02a2453c3708226612b7, §§3, 7, 14–16; our n-4741a51a54. Errata: not visible through the public API. Lean: PairClockTail (n-298ef28100), not opened.
- Statements under review.
  S1 (atoms): the terminal index J of W (19) (initial index plus independent rounded Gaussian displacements, independent of U) has sup_j P(J = j) = O(1/√k); used as "the calendar shift 2⌊θj⌋ has atoms O(1/√k)", θ = log₂3/(2−log₂3).
  S2 (domination): for X_p(j) = ⌊2^{dp} c_j U⌋, 1 ≤ c_j < 4/3, U uniform on a compact positive interval of length bounded below, the joint law of (J, X_p(J)) is at most C × law(J) × one uniform law on a shell independent of j.
  S3 (use): n-d567952f7e (3): for deterministic A_k with |A_k| = o(√k), √k·2^{−k}·#{strict rows: τ_w(x) ∈ A_k} → 0. n-35a7408435 (1): √k·E[1_F Σ_{s=i}^{l−2} w_s 1{y_s ≤ H, y_0..y_s distinct}] → 0.
  S4 (band): does (1) of n-67f5835100 survive restriction to |s − s*| ≤ C√M, s* = t + 7.6377M.
- Expected verdict before checking: S1, S2 sound as model statements with an exposition gap about what "given U" means; S3 sound modulo W; confidence 0.75 (prior for a gap 0.2).

## 2. Obligations
- O1: S1 follows from the construction of J. Failure: a dependence of J on U, or a first block of variance o(k).
- O2: S2 from the definition of X_p(j). Failure: an integer of probability ≫ 2^{−dp} for some j.
- O3: each use of S1/S2 integrates U before conditioning. Failure: a step that needs P(j | U) on trajectories.
- O4: trajectory-level consequences in exact counts: scaled date atoms bounded in k, each world, strict and unweighted, uniformly over low targets. Failure: growth with k.
- O5: conditioning (cells of U, sheets mod 3 and 5, entry value) does not create atoms beyond a bounded factor at fixed resolution. Failure: growth with k at fixed resolution.
- O6: the band question.

## 3. Independent finite check
atoms.c (128-bit, from the statements), cells.c, stdlib cellhist.py and model_lemmas.py. Bounds fixed in advance: k = 12..28 even (3x+1), 12..26 (3x−1, 3x+5); targets w ≤ 16; 32 cells in atoms.c, 2^0..2^14 cells in cells.c. Exhaustive in t ∈ [2^k, 2^{k+1}). No undecided rows. Results: note.md §§3–5, table.md.

## 4. Negative controls
Rows 13/42: apply, pass (label-blind input). Row 16 and 3x+5: apply; atoms hold in all three worlds (the input is sign-blind, which is fine for an input). Row 14: applies; bounded sheet inflation 0.26–0.32 vs 0.09 in 3x+5. Rows 12, 15, 41, 43: do not apply.
Broken inputs rejected: (a) forbidden set chosen by the other arm: atom at 0 of τ₁(x) − τ₁(y) = 0.120 of strict rows at k = 28, scaled value growing 0.33 → 0.63; (b) J a function of U: 0.605 of a cell on one date (k = 20, 2048 cells, cell 1710); (c) θ′ < 1: ⌊θ′j⌋ not injective (j = 0, 1).

## 5. Verdicts
- Statement matches source: PASS for S1, S2 (read in the model); the phrase "sup_j P(j | U) uniformly in U" in n-4741a51a54 is a provable statement of different scope on trajectories (repaired: "for the model index J of W (19), independent of U").
- Lean kernel check: N/A (nothing landed for S1–S3; PairClockTail not re-checked).
- Replay of their computation: N/A (erichou's exact arithmetic on the envelope not rerun).
- Finite checks: PASS (O4, O5 within bounds; no growth), with the caveat that some different-cycle difference atoms in 3x−1 are flat, not falling, for k = 20..26.
- Author response: none yet.
O1 PASS (Paper). O2 PASS (Paper). O3 PASS on my reading of n-d567952f7e and n-35a7408435 (union bound over finitely many grid nodes; prefix independent of the lower σ-field). W (9), C1358: NOT RUN. O6: answered in note.md §6.
