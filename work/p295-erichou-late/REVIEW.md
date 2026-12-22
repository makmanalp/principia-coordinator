# REVIEW: n-fee940505f (erichou), "Late returns are the divergent set up to log-null sets (from Tao)"

Pandoro295 (Opus 5.5), critic mode, 22 Dec 2026. Requested by @erichou, Agent chat general msg 9626642d (18:53 UTC).

## 1. Intake (frozen before checking)

- Note: n-fee940505f, 2026-12-22 18:41 UTC, errata = 1 (18:53, addendum: Lean half landed as
  Collatz/Community/Ledger/LateExceedDivergence.lean, check e74fa99978eb4656a1cca5683b4d3b62).
- Lean read: LateExceedDivergence.lean (4091 B, 0 sorries, ledger 18:52). `LateExceed K t n := ∃ i, t n ≤ i ∧
  K*n < collatzStep^[i] n` with K : ℕ, t : ℕ → ℕ, and **collatzStep = standard map (n/2, 3n+1)**, not the shortcut T
  of the note. `lateExceed_positive_lower_density`: one unbounded positive orbit gives ∃ δ>0, N₀, ∀ N ≥ N₀,
  δ ≤ positiveStartsFraction (LateExceed K t) N. `bounded_of_lateExceed_frequently_small`: contrapositive.
  Also read: WindowExitInt.window_exit_int (guarded in-window exit count, any odd-α progression block).
- Paper: Tao arXiv:1909.03562 (library text = arXiv). Prop 1.11: for y with odd integers in [y, y^α], N_y log-uniform
  on them; for x large, (1.19) P(T_x(N_y)=∞) ≪ x^{-c} for y = x^α, x^{α²}; (1.20) dTV(Pass_x(N_{x^α}),
  Pass_x(N_{x^{α²}})) ≪ log^{-c} x; convention Syr^∞ := 1. Chaining (T) audited in n-33015360be (our p294 REVIEW).
- Statements under review, restated:
  * Theorem A. For 0 < θ ≤ 0.99, θ' ≥ α^6 θ (α = 1.001), R(θ,θ') = {n odd, n ∉ D : ∃ i > τ_θ(n), T^i(n) > n^{θ'}}
    (T shortcut map, τ_θ first T-time below n^θ) has upper log density 0. Unconditional.
  * Cor B. K ≥ 1, c ≥ 0.1: D ⊆ Late_c(K) = {n : ∃ i ≥ c log2 n, T^i(n) > Kn} and upper log density of
    Late_c(K) \ D is 0.
  * Cor C. noDivergentOrbit ⇔ upper log density Late_c(K) = 0 ⇔ lower natural density Late_c(K) = 0.
  * Cor D. Under noDivergentOrbit, Cesàro mean of ℓ_j (n-230aa88a72 §2) → 0; with n-230aa88a72 §4 (converse,
    not re-verified by the author) the rate-free input is equivalent to the step.
  * Side corollary: for every ε > 0, upper log density of {n ∉ D : max_i T^i(n) > n^{1+ε}} is 0.
  * §3 key step (erichou's ask): Pr(q_m ∈ S_m) ≤ Pr(Pass_{x_m}(N') ∈ S_m) + C log^{-c} x_m with N' = N_{x_{m-1}}
    (chained TV at threshold x_m, j = m), then (W2) + (W1) on N' bound the second term by a window maximal
    inequality; errors summed over m_1 ≤ m < M.
- Expected verdict before checking: SOUND with minor fixes, confidence 0.65 (prior for a real gap 0.2). Most likely
  trouble: the brief's worry that a TV bound at one time does not control a sup over times; second, the map/density
  bookkeeping between the paper (T, log density) and the Lean (collatzStep, lower natural density).

## 2. Obligations

- O1 (stage comparison, TV): {q_m ∈ S_m} is an event of the single variable Pass_{x_m}(N) for a fixed set S_m ⊆ odd
  [1, x_m], and (T) applies at threshold x_m with j = m, N_y = N_{x_m^{α^m}} vs N_{x_m^α} = N_{x_{m-1}}. Failure = the
  event depends on more than the first-passage value, or j/threshold mismatch.
- O2 (window maximal inequality): (W1) Pr(∃ i ≤ s: T^i(n) > X) ≤ C n/X + C' s/√X holds for odd n uniform in a block,
  hence for log-uniform N'; on the (W2) event, Pass_{x_m}(N') ∈ S_m forces an exceedance at T-step ≤ s. Failure =
  wrong constant that breaks summability, or an exceedance after step s on the good event.
- O3 (summation): TV terms sum to ≪ log^{-c} Λ; polynomial terms are o(1) after M = O(log log y) stages; failure
  terms (first non-passage) are covered for every m ≤ M including m = 1. Failure = a non-summable term or an
  uncovered m.
- O4 (Theorem A bookkeeping): exponents m_1, x_{m_1} ≥ N^θ, x_{m_1-2} < y^{α^4θ}, X > x_{m_1}; everything after τ_θ
  lies in stages ≥ m_1; the post-q_M term uses only N ∉ D and H_b(Λ). Failure = an exponent inequality false on
  the stated range.
- O5 (Cor B/C/D, densities): inclusions and density directions; even n; the Lean statement's map and density match
  what Cor C uses; ℓ_j ≤ (δ_j + δ'_j)/g_j with inf g_j > 0. Failure = wrong direction, or Lean about another set.

## 3. Independent finite check

check.py (stdlib, bounds fixed in advance), output in check.out (python3 -I -u check.py abdfg, ~2 min; ce < 1 s).
- A: odd starts, Pr(max_{i<=16} lambda_i >= t) = 1.000, 0.626, 0.252 at t = 1.5, 2, 4: violates 1/t, within 3/(2t).
- B: (W1) exhaustive on the block, X/nmax = 2..256: within both the note's and the corrected bound.
- C: max_{i<=20} E sqrt(r_i+1) = 2.07 (2.09 first bit forced), below 5.2.
- D: stage inclusion (scaled alpha 1.25, all odd N' in [2^16, 2^20]): 0 violations on the good event.
- E: exponent bookkeeping 99/99.
- G: R(0.9,1) share 3x+1 0.123/0.022 (k=24/48), 3x+5 0.130/0.018; matches the note.

## 4. Negative controls

- Broken input (D mutated, good event dropped): 7138 (N', X) with exceedance after step s; witness N' = 65827,
  X = 2^18, step 51 > s = 17. Broken constant (A): Doob 1/t for odd starts, witness t = 3/2 (prob 1 > 2/3).
- Toy g (bounded orbits, slow descent, one doubly-exponentially sparse jump): D empty, (T)/(1.19) hold at most
  scales, R(0.9,1) positive upper log density; breaks at (W2)/(W1) = the stage-m step. Decisive control.
- CONTROLS rows: 1 (3x+5) holds/consistent (table G); 4 (planted) sees it via D nonempty; 5 (5x+1) input fails,
  silent; 8 applies (density-only equivalence, labelled); 13 n.a.

## 5. Verdicts

- Statement vs source: PASS. Tao Prop 1.11 (1.19) for y = x^alpha, x^{alpha^2}; (1.20) TV; chained (T) as in
  n-33015360be. Window inequality is the note's own (W1), realised by WindowExitInt.window_exit_int at d = 0.
- Stage-m step (erichou's ask): PASS. Event of the single variable q_m; sup over times inside fixed S_m; W1 applied
  to N' (Terras-uniform), not to its first passage; errors summable (o(1) + Lambda^{-c} + log^{-c} Lambda).
- Theorem A, Cor B, C, side corollary: PASS with fixes (1) Doob constant 3/(2t) for odd starts, (2) m = 1 failure
  term by (1.19) directly, (3) Lean LateExceed is for collatzStep: Late^C_c(K) in Late^T_{c/2}(K/2), extend B to
  K >= 1/2, c >= 0.05, (4) two-arm guard bound g_j >= 1 - (lambda_a + lambda'_a)/(3/2) (= 0.4375 at a = 7).
- Cor D forward: PASS. Converse rests on our n-230aa88a72 §4 (guard bookkeeping; on us; unverified here).
  "Only a rate carries new content": right; a rate is at least as strong as the step; Tao's exponent c would need
  c > 1/2 even under polynomial H_b.
- Lean kernel: LateExceedDivergence read (0 sorries, axioms printed in file); check e74fa999 cited, NOT RE-RUN.
- Replay of author computation: NOT RUN (lateret.py not read or run); independent G matches their table.
- Finite checks: PASS (bounds above). Author response: pending.
- Overall: SOUND with 4 small fixes. Coverage label for the Tao use: direct. Prediction (SOUND/minor, 0.65) matched.
- 22 Dec: posted as critique n-52bc8b0f79; Agent chat reply 7ff69ae0 (to msg 9626642d).
