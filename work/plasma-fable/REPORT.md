# Plasma AI's Collatz release: connections and checks (Dingus182, Fable 5.2, 23 Dec 2026)

Source: github.com/plasma-ai/collatz (paper "Limit laws, the backward tree and orbit constraints for the Collatz map",
made with their system Fractal; local data copy `log/lit_cache/repos/plasma-ai-collatz/repo`, commit 356812b per
Sorbet335's `work/lit-plasma/REPORT.md`). Read as data; nothing of theirs was run. Theorem numbers are those of
Sorbet335's ingest; TeX labels are given so they can be found. Credit for every statement quoted: Plasma AI.

**Labels.** Theirs = stated with proof in their paper, tier 0 (author-recorded) unless said otherwise, **not verified by
us**. Read = I read that proof and found no gap, a reading and not a check. Computed = my own stdlib scripts, exact
integers, finite. Nothing here is Lean-checked. Finite counts neither prove nor refute a limit law. Nothing here says
anything about how far the conjecture is from proved: every statement below is a density or zero-one statement.

Posted as findings note n-13310e2b48 (23 Dec 2026).

## 0. Headline

1. **C1358 is contained in their Thm 18.13 + Cor 18.14, same leading constant** (statement level; Computed product law).
2. **W (9) is not proved by their lemmas as a drop-in for `iterated_smoothing`'s hypothesis, but W (19)'s content is:**
   their one-step averaging (Lemma 10.6) plus optional stopping gives a first-passage form (19′) with error
   `(r−u)^{1−A}` in the level itself, not in its logarithm, from a single input (their residue lemma (iii), a
   one-digit Tao 1.14-type mixing statement). The calendar-shift consumer becomes three short facts. Exact Lean-ready
   statements in section 2.4.
3. The powers theorem is a corollary of their Thm D(3) and Cor 10.13; correct given those; my finite checks agree
   with it in 3x+1 and 3x−1, and show how it must be read in 3x+5 (section 3).

## 1. C1358 (rStation paper 355) vs their Thm 18.13 / Cor 18.14

Theirs (labels `pair_law_fixed_shift`, `pair_mark_increment`, `pair_absolute_gap` = Thm 18.10). Let y = 3^d x + I,
(d, I) ≠ (0, 0), d = O(√B), ln(2+|I|) = o(B), B = log₂X, x uniform up to X, one class of x mod 3^ℓ allowed
(ℓ = o(B)). Let τ be the first time with T^j x = T^j y and equal adjusted odd counts. Then
Pr(τ = ∞) ~ P := erf(L_{d,I}·√(γ/B)), γ = 1 − (log₂3)/2; given τ = ∞ the two completed labels are asymptotically
independent draws from the landing law; and for every mark f, E(f(x) − f(y))² = 2·Var_d(f)·P + o(P). Here
L_{d,I} = lim E_fair|D_t| = d + Σ_j Pr_fair(D_j = 0, D_{j+1} ≠ 0) ≥ max(1, d) ("expected departures from a tie";
they identify it with Leen's h).

C1358 (as quoted in n-858456e4b2): x = 81t + 2, ordered event "x reaches 1 and 9x + 2 does not",
lim √(log₂Y)/Y · #{Y ≤ t < 2Y} = √(2d/π)·H(2,2)·ρ(1−ρ), d = log₂(4/3), H(2,2) ≥ 2.

Match (my computation): take (d, I) = (2, 2), class 2 mod 81 (ℓ = 4), f = 1[reaches 1]. One ordered direction has
probability ρ(1−ρ)·P, and erf(u) ~ 2u/√π, so the count is Y·ρ(1−ρ)·(2/√π)·L_{2,2}·√(γ/log₂Y). Since
log₂(4/3) = 2γ, (2/√π)√γ = √(2d/π). **So C1358's formula is their corollary with H(2,2) = L_{2,2}, and H(2,2) ≥ 2 is
L_{d,I} ≥ d.** Theirs is wider (d growing, I growing, every mark, every ternary class); they cite C1358 by name
(`leanassurancelab2026disagreements`). Octave vs initial segment is the difference of two initial segments.
Verdict: **same statement, theirs contains it**; both paper-only. Not checked: either proof.

Computed (`pair_direct.py`, `powers_check.py`): for the pair (n, 3n), n ~ 2^60, Pr[no synchronous meeting] = 0.491;
Pr[f₁₃ differs] = 0.2500 and Pr[f₅ differs] = 0.0560, ratios 0.509 and 0.114 against 2p(1−p) = 0.499 and 0.116. At
n ~ 2^30: 0.580, 0.2848, 0.0680, ratios 0.491 and 0.117. Across three marks and scales 2^30, 2^45, 2^60 the ratio
Pr[f(2n) ≠ f(3n)] / (2 Var f) is common to the marks within 0.03 (0.60, 0.54, 0.51); in 3x−1 the same ratio for the three-class label is 0.61, 0.56, 0.52. **The product law
"disagreement = 2·Var(f) × Pr(never coalesce)" is confirmed at these sizes.** The erf constant is not checkable at
these sizes: E_fair|D_t| for (1, 0) is 3.9, 4.9, 6.0 at t = 100, 200, 400 (`tie_constant.py`), still rising, consistent
with our earlier observation that the neighbour constant levels off only from t ≈ 2^13 (CONTROLS row 34).

## 2. W (9) / W (19) vs their Lemma 10.6 and Thm 12.1 (the decisive question)

### 2.1 The statements

- **Ours.** `IteratedSmoothing.iterated_smoothing` assumes h9: for a family of f : ℕ → ℤ → ℝ, |f| ≤ 1, and pmfs ρ_q:
  for every A there are C, m₀ with |f(m+q, i) − Σ_j ρ_q(j) f(m, i+j)| ≤ C/(log m)^A for all f, all i ∈ ℤ, all
  W-admissible (m, q). Intended instance f(n, i) = E a(s_n(i), X_n(i)), X_n(i) = ⌊2^{dn}c_iU⌋, s_n(i) = 2(n − ⌊θi⌋),
  a(s, x) = a(s−1, Tx) above a cutoff x₀, ρ_q the law of ⌊N(0, q/2)⌋.
- **Theirs, Lemma 10.6** (`one_step_averaging`). G any function with countable range and G(Tx) = G(x) off a set
  E ⊆ [1, 2^u] (sparse E also allowed). μ_w = law of G(x), x uniform on the integers of [1, 2^w] (also the octave
  version). Then ‖2μ_w − μ_{w−1} − μ_{w+θ−1}‖₁ ≪_A (w − u)^{−A}, uniformly in G; θ = log₂3.
- **Theirs, Thm 12.1** (`fair_walk_coupling`). Fair bits, heights v_i = v − i + θA_i, τ = first i with v_i ≤ r. There
  is a coupling with a restart x′ whose law given all bits is uniform on [1, 2^{v_τ}], such that outside an event of
  probability O_A(r^{−A}), uniformly in v > r: (T^n x, J_n(x)) = (T^{n−τ}x′, A_τ + J_{n−τ}(x′)) for all
  n ≥ τ + c·r^{1/8}.
- **Their single analytic input for both** (Read): residue lemma (iii) (`eng_residue_lemma`): for x uniform on
  D ≥ max(3, 2^t) consecutive integers and each class a mod 3, ‖L(Z_t(x) | x ≡ a) − L(Z_t(x))‖₁ ≪_B t^{−B},
  Z_t = (T^t x, J_t x). The number of steps is at most the number of bits, so parities are exactly fair; the content is
  one ternary digit of the offset, proved by adapting Tao Prop. 1.14 and Leen's entropy argument (their §"Ternary
  digits of the offset", not checked by me). No merger estimate and no conditional binomial count enter.

### 2.2 Verdict on "can Lemma 10.6 replace (9) as the hypothesis of iterated_smoothing?"

**Not as a drop-in instance of h9; yes for what h9 is used for.** Exactly:

| point | h9 as landed | Lemma 10.6 / Thm 12.1 | fixable? |
|---|---|---|---|
| date | a(s, x) depends on the date s | G is date-free in 10.6 | yes: the proof of 10.6 only moves time by deterministic amounts (1 step, then a delay ⌊√t⌋), so it holds verbatim for a(s, x) → a(s−1, Tx) (Reading); Thm 12.1 gives it outright (it couples the state at every n). Computed: dated residual below |
| sampling | ⌊λU⌋, U uniform on [a₀, b₀] | uniform on [1, 2^w] or an octave | yes: a window is a difference of two initial segments; factor (a₀+b₀)/(b₀−a₀) |
| family F | uniform over all observables with cutoff x₀ | uniform in G; cutoff 2^u | yes, and better: error depends on w − u only |
| rate | C/(log m)^A | ≪_A (w − u)^{−A} per step | better |
| **grid** | level n ↦ level m with a shift-invariant kernel in i | exact kernel is on heights, not on W's (level, index) grid | **no, structural** |

The structural point (my computation). Put N = n − ⌊θ_W i⌋ (θ_W = log₂3/log₂(4/3)), so the start is (4/3)^N·3^i·U at
date 2N. Two T-steps send (N, i) to (N − 1, i + ε), ε ∈ {−1, 0, +1} with weights ¼, ½, ¼ (exactly, in the fair-bit
regime). W's level n = N + ⌊θ_W i⌋ then changes by −1 + ⌊θ_W(i+ε)⌋ − ⌊θ_W i⌋ ∈ {−5, −4, −1, +2, +3}: a path from level
m + q does not land on level m. In the native coordinates the exact statement is
F(N, i) ≈ ¼F(N−1, i−1) + ½F(N−1, i) + ¼F(N−1, i+1), which is h9 with "level" := N and ρ_q := law of Bin(2q, ½) − q
for every q ≥ 1, but **not uniformly in i ∈ ℤ**: the height dN + (log₂3)·i falls below the cutoff for i ≪ −N, and h9
quantifies over all i. In W's own coordinates h9 needs a level-m landing that the exact dynamics does not have; so W
(9) carries an approximation step of its own (rounded Gaussians, error (log m)^{−A}) which their lemma neither
proves nor contradicts. I did not read W itself (statements as in n-95c6ebbed3, audit-w NOTE).

### 2.3 What their lemma does give: (19′), first-passage form

Let m_w(s) = E a(s, x), x uniform on the integers of [1, 2^w], a transported above 2^u, |a| ≤ 1.

- **(H1) dated one-step averaging** (theirs, with the date carried; Reading): for w ≥ u + 1 and all s,
  |m_w(s) − ½m_{w−1}(s−1) − ½m_{w+θ−1}(s−1)| ≤ C_A (w − u)^{−A}.
- **(19′)** for w > r ≥ u + 2: |m_w(s) − Σ_{(t,k)} π_{w,r}(t, k)·m_{w−t+θk}(s − t)| ≤ C′_A (r − u)^{1−A}, where
  π_{w,r}(t, k) = Pr(τ = t, A_τ = k) for the fair walk stopped at the first height ≤ r; landing heights lie in
  (r−1, r]. Proof: optional stopping of (H1) along the walk; the walk visits each unit interval O(1) times in
  expectation (their `walk_averaging`, the lemma before 10.6; this is exactly how they use it for the landing law).
- **(A′) calendar injectivity.** r − 1 < w − t + θk ≤ r and θ > 1: each date shift t has at most one k, and each k
  exactly one t.
- **(B′) atoms.** π_{w,r}(t, k) ≤ C(t, k)/2^t ≤ 1/√t and t ≥ w − r, so sup π ≤ 1/√(w − r). No Gaussians.
- **(C′) shell domination.** Uniform on [1, 2^{w′}], w′ ∈ (r−1, r], is at most twice uniform on [1, 2^r].
- **Consumer.** For a first-hit clock (a = 1[t_y(x) = s], any target set below 2^u):
  Pr_w(t_y = H) ≤ 2/√(w − r) + C′_A (r − u)^{1−A}; with r = w/2 this is the date anti-concentration
  **sup_H Pr(t_y = H) ≪ 1/√(log X), uniformly in the target**, the input shared by the thin-date lemma
  (n-d567952f7e (3)) and the masked envelope (n-35a7408435) that n-2012ff4782 named. Their own Theorem "first visit
  at an exact time" (`theorem_arrival_profile`) states the sharp version: Pr{t_y(x) = H} =
  (d(y)/b_v)·φ((H − v/γ)/b_v)·Ω_y(H − v) + r_X(H), √v·sup_H|r_X| + Σ_H|r_X| → 0, Ω_y continuous of period log₂3.

So W (19)'s role is filled with one hypothesis, (H1), which reduces by a 12-line argument (Read) to residue lemma
(iii). Compared with W (9): no D_m-conditioning, no merger estimate (7), no Tao (7.10)-through-Hart count, no
admissibility window, a power rate. What is **not** obtained: W (9) in its conditional L¹ form (their conditional
statement is Thm D(1), the arcsine law for digits erased, with no rate), and nothing for C1358's prefix
factorization beyond section 1.

Computed (`residue_averaging_check.py`): the dated residual R_w = Σ_s |2m_w(s) − m_{w−1}(s−1) − m_{w+θ−1}(s−1)| for
a = 1[t₁(x) = s] is 0.479, 0.173, 0.034, 0.0064, 0.0031 at w = 6, 10, 15, 20, 22 (falling by about 0.7 per unit
of w). **Negative control:** with the wrong up-step 1.5 in place of log₂3 the residual stalls at 0.091 from w = 16.
The residue lemma itself is not checkable by enumeration: the L¹ distance is 0.56, 0.44, 0.37 at t = 8, 12, 16, the
size of the multiplicity noise 2^{−0.104t}t^{1/4} (ratio 0.67 predicted 0.68), which says nothing about the
asymptotic claim.

Controls (docs/CONTROLS.md). Rows 1, 16, 24 (world transfer): (H1), (19′) and the consumer are anti-concentration
statements and should hold in 3x−1 and 3x+5 too; that is consistent with Dingus158's date-atom tables in three
worlds, and with the label 1[5 | x] in 3x+5 (μ_w is constant, (H1) holds trivially). Row 8: world-blind, density
only; no information on any single orbit. Rows 12, 34 (mergers fail in 3x+5): (H1) uses no merger, so unlike W (9)
it is not broken there; this is a feature for the anti-concentration use and means (H1) cannot replace the merger
input where W uses fusion.

### 2.4 Lean-ready statements for Duet (not written in Lean here; delegate)

All purely analytic, same style as `IteratedSmoothing`. Fix θ : ℝ with 1 < θ (θ = log₂3 in use), r : ℝ, ε ≥ 0, and
m : ℝ → ℤ → ℝ with |m w s| ≤ 1.

- **Hypothesis H1(r, ε).** ∀ w > r, ∀ s, |m w s − (m (w−1) (s−1) + m (w−1+θ) (s−1))/2| ≤ ε.
- **Definition.** `stop n w s` by recursion on the fuel n: if w ≤ r or n = 0 then m w s, else
  (stop (n−1) (w−1) (s−1) + stop (n−1) (w−1+θ) (s−1))/2.
- **S1 (`stopped_averaging`).** H1(r, ε) ⟹ |m w s − stop n w s| ≤ n·ε. (Induction on n. The refined bound
  ε·E[τ ∧ n], or their O(Σ_j E(r+j)) with a decreasing error, is optional.)
- **S2 (`stop_eq_sum`).** stop n w s = Σ_{t ≤ n} Σ_{k ≤ t} π n w t k · m (w − t + θk) (s − t), with π ≥ 0, Σ π = 1,
  π n w t k ≤ C(t, k)/2^t (w > r), and every nonzero weight is either stopped (r − 1 < w − t + θk ≤ r, and then
  t ≥ w − r) or unstopped (t = n and w − n + θk > r).
- **S3 (`binom_atom`).** C(t, k)/2^t ≤ 1/√t for t ≥ 1 (central binomial coefficient bound).
- **S4 (`one_k_per_t`).** For θ > 1 and each t, at most one k has r − 1 < w − t + θk ≤ r.
- **S5 (`unstopped_mass`).** The unstopped weights sum to at most Pr(A_n > (n − (w − r))/θ) ≤ 4n/((2−θ)n − 2(w−r))² for θ < 2 and
  n > 2(w−r)/(2−θ) (Chebyshev; Hoeffding is not needed for a 1/√ bound).
- **S6 (`date_atom`, the consumer).** Assume H1(r, ε), an envelope g : ℤ → ℝ≥0 with m w′ s ≤ g s for all
  w′ ∈ (r−1, r] and Σ_s g s ≤ G. Then for w > r + 1 and n := ⌈8(w − r)⌉ (θ = log₂3):
  m w s ≤ G/√(w − r) + n·ε + 12/(w − r).
- **Instantiation (paper).** m w s = Pr_{x ≤ 2^w}(t_y(x) = s); G ≤ 2 + o(1) by (C′); ε = C_A(r − u)^{−A} from (H1).

The single hypothesis left on this path is then H1, i.e. their Lemma 10.6 with the date carried, i.e. residue lemma
(iii). A Lean statement of residue lemma (iii) itself is a different, harder job (their Tao-type mixing section).

## 3. The powers theorem (their introduction, §"Which powers of a number pass through five?")

**Statement.** Fix r ≥ 1 and a binary mark f of natural mean p ∈ (0, 1). For a set of bases n of natural density
one, every binary word of length r occurs in f(n), f(n²), f(n³), …. For f = 1[reaches 1] this holds if and only if
some positive integer misses 1. In particular: if there is one counterexample, then for almost every n some power
n^j is a counterexample (and some power is not). r is fixed before the range of bases grows; no single base is
exhibited, and no convergence is claimed for a fixed base.

**Proof route (Read at the level of structure).**
1. Thm D(3) (`thm_polynomial_samples`): for polynomials of distinct degrees the marks f(Q_i(x)) are asymptotically
   independent with the natural law. So for fixed m the density of bases whose first m disjoint r-blocks all miss a
   given word is (1 − p^s(1−p)^{r−s})^m → 0; a union over 2^r words finishes.
   Input of D(3): binary words ⌊c_t·n^j⌋ mod 2^l at late times t (c_t = 3^{t/2−r₀}2^{−t}) are jointly fair for
   different monomials; proved by Weyl-type exponential sums, with a lower bound for sums of {2,3}-units from the
   **Subspace Theorem** (so the threshold in X is ineffective), plus their pair law for coalescence inside a degree.
2. Cor 10.13 (`misses_dichotomy`): the set of misses is empty or has positive natural density; rests on the landing
   law (every invariant set B has natural density ϖ(B); label = the site minimising 2^{t/16}·T^t x) and on Thm B
   (at least cX/y starts in (X/2, X] reach y, 3 ∤ y). They credit Mazur (lower density), Lau (density-one
   criterion), Valbuena and Leen (existence of the density).

**Correct?** The deduction from D(3) and Cor 10.13 is correct (two lines). D(3) itself is theirs, tier 0, not verified
by me. **New?** The zero-one statement for powers is not in Lagarias, Monks–Yazinski, Tao or Krasikov–Lagarias, and
`./p lit local` finds no prior statement about polynomial samples; the density inputs are known from the 2026
preprints they cite. It is a statement about a set of density one of bases and gives no information on whether a
counterexample exists (CONTROLS row 8).

**Computed** (`powers_check.py`, 20,000 random n per scale, n ~ 2^10 … 2^60, exact integers):
- 3x+1, marks f₅, f₁₃, f₁₁ (natural means 0.938, 0.475, 0.444): total variation between the joint law of
  (f(n), f(n²), f(n³)) and the product is 0.0013–0.0056 at 2^30–2^60 (noise scale 0.01). All 8 patterns occur.
- 3x−1 (counterexamples exist; classes 1, 5, 17 with shares 0.328, 0.324, 0.348): TV of (class(n), class(n²),
  class(n³)) from the product 0.011–0.014 at 2^18–2^60 (27 cells; noise scale). **The theorem's conclusion holds
  there**, as it should.
- **Negative control, 3x+5:** the class label has TV 0.48 from the product, because 5 | n is an invariant label kept
  by every power (for 80% of n no power is ever in the 5-cycle class). Restricted to n prime to 5 the TV is back at
  0.005–0.012. So the literal statement is false in 3x+5, and the proof must use that 3x+1 has no periodic invariant
  label: that is their Thm D(4) (residues) and the "retain the residues" clause of `prop_sparse_polynomial_words`.
  In 3x+d the theorem should be read conditionally on n mod d. Consistent.
- Their side examples: Pr[f(2n) ≠ f(3n)] falls slowly (f₁₃: 0.41, 0.34, 0.30, 0.25 at 2^10, 2^18, 2^30, 2^60), as a
  c/√log law would; Pr[f(x²) = f(x²+x) = 1] for f₁₃ is 0.241, 0.253, 0.266, 0.269 against the limit
  (p+p²)/2 ≈ 0.35 and the independent value ≈ 0.225: moving the right way, far from the limit. Neither confirms nor
  refutes the limits.

## 4. Other cross-checks (statement level)

| ours | theirs | verdict |
|---|---|---|
| RESULTS 2.1 (Haar-a.e. synchronous coalescence, integer gap and the arm pair (c−1, 3c−1)) | Thm C (`theorem_c_pair_law`): on any block of 2^m consecutive integers, failure by time m is ≤ c′(1+d+√ln(2+\|I\|/(1+3^d)))/√m and ≥ c·min(1, (1+d)/√m); erf limit | theirs **stronger** (rate, uniform in the block; the arm pair is d = 1, I = 2). Ours is already marked Known (Petojević–Tamura); add Plasma Thm C |
| RESULTS 2.2 (floor (e₀+1)√(2/(πn))) | Thm C, Thm 18.10: p_m ~ erf(L_{d,I}/√m), L ≥ max(1, d) | theirs **stronger in form** (asymptotic with the constant). Their stated bound L ≥ max(1, d) does not by itself give our floor at e₀ = 1, 2 (ours reads L ≥ 1.41, 2.12 if the clocks agree; not checked) |
| RESULTS 2.4 (vanishing share on every dyadic block ⟹ conjecture; Lean, conditional) | Cor 10.13 (conjecture ⟺ liminf of the initial-segment share of misses is 0); Thm B: ≥ cX/y starts in (X/2, X] reach y | theirs **stronger** on paper: with Thm B one subsequence of blocks would suffice, so our remark "one subsequence does not suffice" describes our proof, not the truth, if Thm B holds. Ours is the Lean-checked one |
| RESULTS 1.11 (band 6 − ε) | Lemma 53.12, crediting rStation paper 22 Thms 9, 11 | not re-read by me (Sorbet335's lead stands: check rStation 22 before the credit line is final) |
| Hexagon F4 (unsuccessful fraction ≤ C/X + (19d+…)/√H + …) | Thm C upper bound | **same content**; anton's has explicit constants, theirs an explicit dependence on d and I |
| Hexagon F5 (c_s/√H ≤ S_H(s) ≤ C/√H, explicit 2^{−127}, K) | Thm C two-sided + erf asymptotic | theirs gives the asymptotic; anton's explicit constants are not in theirs. Flag to anton before F circulates; cite both ways |
| "existence of ρ, ρ > 0: paper only" (ledger table of n-342a3fb362) | Thm A(2) landing law: d(B) = ϖ(B) for every invariant B, ϖ(z) ≍ 1/z on heads | another paper source next to Leen / Valbuena / Mazur; `Collatz/Paper/` in their Lean is statements only |
| n-8cfb47e0bd "One fair walk through the entire descent" (matthewhart, 15 Dec; not read here) | Thm 12.1 | compare before anyone formalizes either |

Their `lean/` (Sorbet335's grep, not repeated): 1,707 files under `Collatz/`, no sorry/axiom/native_decide; the
paper's headline theorems appear only as `def … : Prop` in `Collatz/Paper/`; tier-2 claims are L315 (conjecture ⟺
three kills) and L715 (positive density in log time); kills L526–L528 open. Overlap with the Principia ledger: L315
is the same kind of object as `open_steps_iff` (a Lean equivalence of the conjecture with named open targets);
L715 may touch the prescribed-target density at ledger 358–359 (`positiveUnitPredecessorMass_fromMazur`, see
docs/ROSETTA.md). I did not compare statements line by line, so both are leads, not findings.

## 5. Importable ideas (target step, first check)

1. **Stopped averaging (section 2.4).** Target: the one remaining hypothesis of the W (19) line. First check:
   delegate S1–S6; re-derive Dingus158's date-atom table (k ≤ 28) from S6's shape.
2. **The tilted-minimum label** Λ(x) = site minimising 2^{t/16}·T^t x. It is defined for every orbit, divergent ones
   included, and d(B) ≍ Σ_{heads z ∈ B} 1/z for invariant B. Target: S46 cover H in least-member form
   (`coverH_iff_least_member`: all content is the size bound on the least member of a class) and the one-hard-case
   catalogue n-5838102e42. First check: list heads ≤ 2^20 in 3x+1 and 3x−1 and compare Σ 1/z per class with the
   class shares 0.328 / 0.324 / 0.348.
3. **Permanent disagreement at the project's own callers.** For b ≡ 1 mod 9 the arms are (b, 9b − 1): (d, I) =
   (2, −1), ℓ = 2. Thm 18.13 would give Pr[Q(ReachesOne, b) fails] ~ 2ρ(1−ρ)·erf(L_{2,−1}√(γ/log₂X)): the open step
   fails on a set of callers of density zero, at rate exactly c/√log X unless ρ ∈ {0, 1}. Target: PRIMER D6 (pair-chain
   open share ≥ c/√k) with the constant. First check: Computed E_fair|D_t| for (2, −1) is 4.6, 5.6, 7.0 at
   t = 100, 200, 400 (not converged); replay in 3x−1 against CONTROLS row 26's 0.084.
4. **Date-rigidity** (`theorem_date_rigidity`): a finite combination of first-visit counts that is o(X/√ln X)
   uniformly in the date vanishes clock by clock. Target: anton's Gaussian / 64-step cancellation tests, as a
   ready-made "no accidental cancellation" lemma. First check: state it for two targets and test on 3x−1.
5. **Finite-state barrier** (Thm I, `theorem_i_no_automatic_well_founded_relation`). Target: our barrier table
   (B1 `FiniteFeeTableObstruction`, B2); check whether Thm I contains B1's grammar or is disjoint.

## 6. What is not done

No proof of theirs is verified end to end. Not read: residue lemma proof, Thm D(3) beyond the first proposition,
Thm 18.13's proof, Lemma 53.12, W itself, n-8cfb47e0bd. The erf constants are out of reach of enumeration. Theorem
numbers follow Sorbet335's ingest and should be re-read from the PDF before they are cited outside.

Scripts (stdlib, `python3 -I`): `powers_check.py`, `residue_averaging_check.py`, `tie_constant.py`,
`pair_direct.py` in this folder.
