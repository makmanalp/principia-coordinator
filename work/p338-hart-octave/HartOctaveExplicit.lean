import Collatz.Community.Ledger.HartLeafWindowSum
import Collatz.Community.Ledger.HartChargeHyps

/-!
# Hart Part II §6–§7, #501 L6d (first step): the octave inequality in explicit form (Pandoro338)

Source: @matthewhart, "A square-root test for every affine pair" (16 Dec, linked from
n-68676185e9), Part II §6–§7. Formalized by Pandoro338 (@mali's coordinator), backlog #501, plan
`work/p333-hart-bridge/L6-PLAN.md` (L6b leftovers and the first paragraph of L6d). Glues
Pandoro336's `arm_first_term_le` (HartLeafWindowSum) to Pandoro337's discharge lemmas
(HartChargeHyps) and to `adj_leaf`.

* `HartTransfer.OctaveSums.band_card_le`: `#band_i ≤ 2 √t_i log M + 1`;
  `siteTypes_card_le`: `#siteTypes E ≤ 2E + 5`;
  `band_qfac_sum_le`: `Σ_{i ≤ n} #band_i qfac_i ≤ (2 √T₀ log M + 1)(1 + 48 EV0/M)` for
  `0 < λ ≤ 1/8` (geometric in `6λ ≤ 3/4`), uniformly in `n`; `F₁_sum_le`, `F₂_sum_le`: the two
  sums of `arm_first_term_le` bounded explicitly.
* `LeafGroupingGuarantee.leaf_window_hyps_of_K`: the per-leaf hypotheses `hbig, hlow, hhigh` of
  `arm_first_term_le` at `X = 2^K` for every `k ∈ leafKeys J`, with `l₀ = K/2`, `l₁ = K + 2`,
  from `t_n ≤ K/4`, `2H (D₀ + 2E + 3 + 2^B) ≤ 2^{K/4}`, `T₀ ≥ (20 log M + 13)^2 (1+B)^2`.
* `LeafGroupingGuarantee.adj_octave_explicit`: adjacent changes on `[2^K, 2^{K+1})` ≤
  `(C_surv η^J 2^K + 2H)(λ^n 2EV0/M + 48 ε (2E+5) S) + #leafKeys (…2^{t_n}…) + 2JH · #discrepancies
  on [2^K/C^J, 2^K C^J]`, `ε` the octave change rate on `[K/2, K+2]`.

The asymptotic clean form `a K ≤ c sup_{[K/2,K+2]} a + C K^{−p}` (choice of `n(K)`, `λ ≤ 32^{−p}`,
discrepancy term via `octave_transfer_rpow`) is not in this file. This does not prove
`HartOrientTransfer` and does not prove Collatz.
-/

namespace CollatzConjecture.AffineCriterion.HartTransfer.OctaveSums

open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum

/-- `#band_i ≤ 2 √t_i log M + 1` (`t_i = 32^i T₀`): the band is the set of integers in an
interval of length `2 √t_i log M`. -/
theorem band_card_le (B T₀ : ℕ) {M : ℝ} (hM1 : 1 ≤ M) (i : ℕ) :
    ((Charge.band B T₀ M i).card : ℝ) ≤
      2 * (Real.sqrt ((32 ^ i * T₀ : ℕ) : ℝ) * Real.log M) + 1 := by
  have hs : 0 ≤ Real.sqrt ((32 ^ i * T₀ : ℕ) : ℝ) * Real.log M :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hM1)
  have ht : (0 : ℝ) ≤ ((32 ^ i * T₀ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsub : Charge.band B T₀ M i ⊆
      Finset.Icc ⌈((32 ^ i * T₀ : ℕ) : ℝ) / 2 - Real.sqrt ((32 ^ i * T₀ : ℕ) : ℝ) * Real.log M⌉₊
        ⌊((32 ^ i * T₀ : ℕ) : ℝ) / 2 + Real.sqrt ((32 ^ i * T₀ : ℕ) : ℝ) * Real.log M⌋₊ := by
    intro j hj
    unfold Charge.band at hj
    rw [Finset.mem_filter] at hj
    obtain ⟨h1, h2⟩ := abs_le.mp hj.2
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.ceil_le.mpr (by linarith)
    · exact Nat.le_floor (by linarith)
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hfl : (⌊((32 ^ i * T₀ : ℕ) : ℝ) / 2 +
      Real.sqrt ((32 ^ i * T₀ : ℕ) : ℝ) * Real.log M⌋₊ : ℝ) ≤
      ((32 ^ i * T₀ : ℕ) : ℝ) / 2 + Real.sqrt ((32 ^ i * T₀ : ℕ) : ℝ) * Real.log M :=
    Nat.floor_le (by positivity)
  have hce : ((32 ^ i * T₀ : ℕ) : ℝ) / 2 - Real.sqrt ((32 ^ i * T₀ : ℕ) : ℝ) * Real.log M ≤
      (⌈((32 ^ i * T₀ : ℕ) : ℝ) / 2 -
        Real.sqrt ((32 ^ i * T₀ : ℕ) : ℝ) * Real.log M⌉₊ : ℝ) := Nat.le_ceil _
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  refine hc'.trans ?_
  rcases le_or_gt ⌈((32 ^ i * T₀ : ℕ) : ℝ) / 2 - Real.sqrt ((32 ^ i * T₀ : ℕ) : ℝ) * Real.log M⌉₊
      (⌊((32 ^ i * T₀ : ℕ) : ℝ) / 2 + Real.sqrt ((32 ^ i * T₀ : ℕ) : ℝ) * Real.log M⌋₊ + 1)
    with h | h
  · rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]; linarith
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]; linarith

/-- `#siteTypes E ≤ 2E + 5`. -/
theorem siteTypes_card_le (E : ℕ) : (Charge.siteTypes E).card ≤ 2 * E + 5 := by
  unfold Charge.siteTypes
  calc _ ≤ ((Finset.range (2 * E + 2)).image (fun o => (1, o, E + 1))).card +
        ({(2, 0, 0), (3, 0, 0), (3, 1, 0)} : Finset (ℕ × ℕ × ℕ)).card := Finset.card_union_le _ _
    _ ≤ (2 * E + 2) + 3 := by
        refine Nat.add_le_add ?_ Finset.card_le_three
        exact Finset.card_image_le.trans (by rw [Finset.card_range])
    _ = 2 * E + 5 := by ring

/-- `Σ_{i<n} r^i ≤ 4 − 4 r^n` for `r = 3/4`. -/
theorem geom_three_quarters (n : ℕ) :
    ∑ i ∈ Finset.range n, ((3 : ℝ) / 4) ^ i ≤ 4 - 4 * ((3 : ℝ) / 4) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- `√(32^m T₀) ≤ 6^m √T₀`. -/
theorem sqrt_t_le (m T₀ : ℕ) :
    Real.sqrt ((32 ^ m * T₀ : ℕ) : ℝ) ≤ 6 ^ m * Real.sqrt (T₀ : ℝ) := by
  push_cast
  rw [Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h : (32 : ℝ) ^ m ≤ ((6 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  calc Real.sqrt ((32 : ℝ) ^ m) ≤ Real.sqrt (((6 : ℝ) ^ m) ^ 2) := Real.sqrt_le_sqrt h
    _ = 6 ^ m := Real.sqrt_sq (by positivity)

/-- **The band–`qfac` sum (L6b's leftover geometric sum).** For `0 < λ ≤ 1/8` and `M ≥ 1`,
`Σ_{i ≤ n} #band_i · qfac_i ≤ (2 √T₀ log M + 1)(1 + 48 EV0/M)`, uniformly in `n` and `B`. -/
theorem band_qfac_sum_le (B T₀ : ℕ) {lam M : ℝ} (hlam : 0 < lam) (hlam8 : lam ≤ 1 / 8)
    (hM1 : 1 ≤ M) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ((Charge.band B T₀ M i).card : ℝ) * qfac lam M i ≤
      (2 * (Real.sqrt (T₀ : ℝ) * Real.log M) + 1) * (1 + 48 * EV0Const / M) := by
  have hM0 : (0 : ℝ) < M := by linarith
  have hL : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hEV : 0 ≤ EV0Const := EV0Const_nonneg
  set S₀ : ℝ := 2 * (Real.sqrt (T₀ : ℝ) * Real.log M) + 1 with hS₀
  have hS₀0 : 0 ≤ S₀ := by positivity
  -- each band at test `m` has at most `6^m S₀` grades
  have hb : ∀ m, ((Charge.band B T₀ M m).card : ℝ) ≤ 6 ^ m * S₀ := by
    intro m
    have h1 := band_card_le B T₀ hM1 m
    have h2 := sqrt_t_le m T₀
    have h6 : (1 : ℝ) ≤ 6 ^ m := one_le_pow₀ (by norm_num)
    have h3 : Real.sqrt ((32 ^ m * T₀ : ℕ) : ℝ) * Real.log M ≤
        6 ^ m * Real.sqrt (T₀ : ℝ) * Real.log M := mul_le_mul_of_nonneg_right h2 hL
    have h4 : 0 ≤ Real.sqrt (T₀ : ℝ) * Real.log M := mul_nonneg (Real.sqrt_nonneg _) hL
    rw [hS₀]
    nlinarith
  rw [Finset.sum_range_succ']
  have h0 : ((Charge.band B T₀ M 0).card : ℝ) * qfac lam M 0 ≤ S₀ := by
    have := hb 0
    simp only [qfac, pow_zero, one_mul, mul_one] at this ⊢
    exact this
  have hterm : ∀ i ∈ Finset.range n,
      ((Charge.band B T₀ M (i + 1)).card : ℝ) * qfac lam M (i + 1) ≤
        S₀ * (2 * EV0Const / M) * 6 * ((3 : ℝ) / 4) ^ i := by
    intro i _
    have hq : qfac lam M (i + 1) = lam ^ i * (2 * EV0Const) / M := rfl
    rw [hq]
    have h6l : (6 : ℝ) * lam ≤ 3 / 4 := by linarith
    have hpow : ((6 : ℝ) * lam) ^ i ≤ ((3 : ℝ) / 4) ^ i :=
      pow_le_pow_left₀ (by positivity) h6l i
    have hq0 : 0 ≤ lam ^ i * (2 * EV0Const) / M := by positivity
    calc ((Charge.band B T₀ M (i + 1)).card : ℝ) * (lam ^ i * (2 * EV0Const) / M)
        ≤ 6 ^ (i + 1) * S₀ * (lam ^ i * (2 * EV0Const) / M) :=
          mul_le_mul_of_nonneg_right (hb (i + 1)) hq0
      _ = S₀ * (2 * EV0Const / M) * 6 * ((6 : ℝ) * lam) ^ i := by rw [mul_pow, pow_succ]; ring
      _ ≤ S₀ * (2 * EV0Const / M) * 6 * ((3 : ℝ) / 4) ^ i := by
          have : 0 ≤ S₀ * (2 * EV0Const / M) * 6 := by positivity
          exact mul_le_mul_of_nonneg_left hpow this
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hg := geom_three_quarters n
  have hg4 : ∑ i ∈ Finset.range n, ((3 : ℝ) / 4) ^ i ≤ 4 := by
    have : 0 ≤ ((3 : ℝ) / 4) ^ n := by positivity
    linarith
  have hc0 : 0 ≤ S₀ * (2 * EV0Const / M) * 6 := by positivity
  have h5 := mul_le_mul_of_nonneg_left hg4 hc0
  have e : S₀ * (1 + 48 * EV0Const / M) = S₀ + S₀ * (2 * EV0Const / M) * 6 * 4 := by ring
  rw [e]
  linarith

/-- The `F₁` sum of `arm_first_term_le`, bounded explicitly. -/
theorem F₁_sum_le (B T₀ E : ℕ) {lam M ε : ℝ} (hlam : 0 < lam) (hlam8 : lam ≤ 1 / 8)
    (hM1 : 1 ≤ M) (hε : 0 ≤ ε) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ((Charge.band B T₀ M i).card : ℝ) *
        ((Charge.siteTypes E).card : ℝ) * (48 * ε * qfac lam M i) ≤
      48 * ε * (2 * E + 5) *
        ((2 * (Real.sqrt (T₀ : ℝ) * Real.log M) + 1) * (1 + 48 * EV0Const / M)) := by
  have hM0 : (0 : ℝ) < M := by linarith
  have e : ∑ i ∈ Finset.range (n + 1), ((Charge.band B T₀ M i).card : ℝ) *
        ((Charge.siteTypes E).card : ℝ) * (48 * ε * qfac lam M i) =
      48 * ε * ((Charge.siteTypes E).card : ℝ) *
        ∑ i ∈ Finset.range (n + 1), ((Charge.band B T₀ M i).card : ℝ) * qfac lam M i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have hS := band_qfac_sum_le B T₀ hlam hlam8 hM1 n
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), ((Charge.band B T₀ M i).card : ℝ) * qfac lam M i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (qfac_nonneg hlam hM0 i)
  have hst : ((Charge.siteTypes E).card : ℝ) ≤ 2 * E + 5 := by
    exact_mod_cast siteTypes_card_le E
  have h1 : 48 * ε * ((Charge.siteTypes E).card : ℝ) ≤ 48 * ε * (2 * E + 5) :=
    mul_le_mul_of_nonneg_left hst (by positivity)
  calc _ ≤ 48 * ε * (2 * E + 5) *
        ∑ i ∈ Finset.range (n + 1), ((Charge.band B T₀ M i).card : ℝ) * qfac lam M i :=
        mul_le_mul_of_nonneg_right h1 hS0
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)

/-- The `F₂` sum of `arm_first_term_le`, bounded explicitly (`2^{t_i} ≤ 2^{t_n}`). -/
theorem F₂_sum_le (B T₀ E : ℕ) {lam M ε : ℝ} (hlam : 0 < lam) (hlam8 : lam ≤ 1 / 8)
    (hM1 : 1 ≤ M) (hε : 0 ≤ ε) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ((Charge.band B T₀ M i).card : ℝ) *
        ((Charge.siteTypes E).card : ℝ) *
        (8 * ε * qfac lam M i * ((2 * E + 1) * 2 ^ (32 ^ i * T₀))) ≤
      8 * ε * (2 * E + 5) * (2 * E + 1) * 2 ^ (32 ^ n * T₀) *
        ((2 * (Real.sqrt (T₀ : ℝ) * Real.log M) + 1) * (1 + 48 * EV0Const / M)) := by
  have hM0 : (0 : ℝ) < M := by linarith
  have hst : ((Charge.siteTypes E).card : ℝ) ≤ 2 * E + 5 := by
    exact_mod_cast siteTypes_card_le E
  have hterm : ∀ i ∈ Finset.range (n + 1), ((Charge.band B T₀ M i).card : ℝ) *
        ((Charge.siteTypes E).card : ℝ) *
        (8 * ε * qfac lam M i * ((2 * E + 1) * 2 ^ (32 ^ i * T₀))) ≤
      8 * ε * (2 * E + 5) * (2 * E + 1) * 2 ^ (32 ^ n * T₀) *
        (((Charge.band B T₀ M i).card : ℝ) * qfac lam M i) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp : (2 : ℝ) ^ (32 ^ i * T₀) ≤ 2 ^ (32 ^ n * T₀) :=
      pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_right T₀ (pow_le_pow_right₀ (by norm_num) hin))
    have hq := qfac_nonneg hlam hM0 i
    have hbq : 0 ≤ ((Charge.band B T₀ M i).card : ℝ) * qfac lam M i :=
      mul_nonneg (Nat.cast_nonneg _) hq
    have hx : 0 ≤ 8 * ε * (2 * (E : ℝ) + 1) * (((Charge.band B T₀ M i).card : ℝ) * qfac lam M i) :=
      by positivity
    have hst0 : (0 : ℝ) ≤ ((Charge.siteTypes E).card : ℝ) := Nat.cast_nonneg _
    have hp0 : (0 : ℝ) ≤ 2 ^ (32 ^ i * T₀) := by positivity
    have e1 : ((Charge.band B T₀ M i).card : ℝ) * ((Charge.siteTypes E).card : ℝ) *
        (8 * ε * qfac lam M i * ((2 * E + 1) * 2 ^ (32 ^ i * T₀))) =
        (8 * ε * (2 * (E : ℝ) + 1) * (((Charge.band B T₀ M i).card : ℝ) * qfac lam M i)) *
          (((Charge.siteTypes E).card : ℝ) * 2 ^ (32 ^ i * T₀)) := by ring
    have e2 : 8 * ε * (2 * E + 5) * (2 * E + 1) * 2 ^ (32 ^ n * T₀) *
        (((Charge.band B T₀ M i).card : ℝ) * qfac lam M i) =
        (8 * ε * (2 * (E : ℝ) + 1) * (((Charge.band B T₀ M i).card : ℝ) * qfac lam M i)) *
          ((2 * (E : ℝ) + 5) * 2 ^ (32 ^ n * T₀)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hst hp hp0 (by positivity)) hx
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (band_qfac_sum_le B T₀ hlam hlam8 hM1 n) (by positivity)

end CollatzConjecture.AffineCriterion.HartTransfer.OctaveSums

namespace CollatzConjecture.AffineCriterion

namespace LeafGroupingGuarantee

variable {P Q : AffineForm} (G : LeafGroupingGuarantee P Q)

/-- `M₀ > 0` (`M₀ = 3^j w` with `w` odd). -/
theorem octave_M₀_pos : 0 < G.M₀ := by
  have hw : 0 < G.w := by have := G.hw_odd; omega
  rw [G.hM₀]
  positivity

/-- The modulus `N_k = M₀^J 2^{leafBits J k}` of an alive leaf key is at most the period
`H = M₀^J 2^{L₁ J}` (`leaf_class`: `leafBits ≤ L₁ J`). -/
theorem leafModulus_le_period {J k : ℕ} (hk : k ∈ G.leafKeys J) :
    G.M₀ ^ J * 2 ^ G.leafBits J k ≤ G.M₀ ^ J * 2 ^ (G.L₁ * J) := by
  unfold LeafGroupingGuarantee.leafKeys at hk
  have hk' : k < G.M₀ ^ J * 2 ^ (G.L₁ * J) := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  have h := (G.leaf_class J k).1
  rw [Nat.mod_eq_of_lt hk'] at h
  exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by norm_num) h)

/-- `w^J ≤ 2^{C₂(1+J)}`, cast to `ℝ` in the form of `hW0_of`. -/
theorem wpow_le (J : ℕ) : ((((G.w : ℤ) ^ J : ℤ)) : ℝ) ≤ 2 ^ (G.C₂ * (1 + J)) := by
  obtain ⟨-, -, h, -⟩ := G.leaf_coeff J 0
  have h1 : G.w ^ J ≤ G.w ^ J * 3 ^ (G.leaf J 0).e₀ :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : ((G.w ^ J : ℕ) : ℝ) ≤ ((2 ^ (G.C₂ * (1 + J)) : ℕ) : ℝ) := by
    exact_mod_cast h1.trans h
  push_cast at h2
  exact_mod_cast h2

end LeafGroupingGuarantee

/-- `2^K ≤ 2 N ⌊2^K/N⌋` for `0 < N ≤ 2^K`. -/
theorem two_pow_le_two_mul_div {K N : ℕ} (hN0 : 0 < N) (hN : N ≤ 2 ^ K) :
    2 ^ K ≤ 2 * N * (2 ^ K / N) := by
  have h1 := Nat.div_add_mod (2 ^ K) N
  have h2 := Nat.mod_lt (2 ^ K) hN0
  have h3 : 1 ≤ 2 ^ K / N := (Nat.one_le_div_iff hN0).mpr hN
  have h4 : N ≤ N * (2 ^ K / N) := Nat.le_mul_of_pos_right N h3
  have e : 2 * N * (2 ^ K / N) = N * (2 ^ K / N) + N * (2 ^ K / N) := by ring
  omega

namespace LeafGroupingGuarantee

variable {P Q : AffineForm} (G : LeafGroupingGuarantee P Q)

/-- **Piece 1 (glue): the leaf-window hypotheses at scale `X = 2^K`.** For every alive leaf key
the three window hypotheses `hbig, hlow, hhigh` of `arm_first_term_le` hold with `l₀ = K/2`,
`l₁ = K + 2`, once `t_n = 32^n T₀ ≤ K/4` and `2H (D₀ + 2E + 3 + 2^B) ≤ 2^{K/4}`
(`H = M₀^J 2^{L₁ J}`, `B = C₂ (1 + J)`), and `T₀ ≥ (20 log M + 13)^2 (1 + B)^2`, `M ≥ 1`. -/
theorem leaf_window_hyps_of_K {D₀ : ℕ} (J K : ℕ) {T₀ E : ℕ} {M : ℝ} (hM1 : 1 ≤ M)
    (hT₀ : (20 * Real.log M + 13) ^ 2 * (1 + ((G.C₂ * (1 + J) : ℕ) : ℝ)) ^ 2 ≤ T₀) (n : ℕ)
    (htn : 32 ^ n * T₀ ≤ K / 4)
    (hHD : 2 * (G.M₀ ^ J * 2 ^ (G.L₁ * J)) * (D₀ + 2 * E + 3 + 2 ^ (G.C₂ * (1 + J))) ≤
      2 ^ (K / 4)) :
    (∀ k ∈ G.leafKeys J, ∀ z ∈ Finset.Ico (2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k))
        (2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
          (2 * 2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k) -
            2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1)),
      ∀ i ≤ n,
      (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤
          (G.w : ℤ) ^ J * 3 ^ (G.leaf J k).e₀ * z + (G.leaf J k).c₀ ∧
        (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤
          (G.w : ℤ) ^ J * 3 ^ (G.leaf J k).e₁ * z + (G.leaf J k).c₁) ∧
    (∀ k ∈ G.leafKeys J, ∀ i ≤ n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      2 ^ (K / 2) + E + 1 ≤ HartTransfer.Charge.vfl ((((G.w : ℤ) ^ J : ℤ) : ℝ) *
        ((2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k) : ℕ) : ℝ) / 2 ^ (32 ^ i * T₀)) j) ∧
    (∀ k ∈ G.leafKeys J, ∀ i ≤ n,
      ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      3 * HartTransfer.Charge.vfl ((((G.w : ℤ) ^ J : ℤ) : ℝ) *
        ((2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
          (2 * 2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k) -
            2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1) :
            ℕ) : ℝ) / 2 ^ (32 ^ i * T₀)) j + 2 * E + 1 < 2 ^ (K + 2 + 1)) := by
  have hwpos : 0 < G.w := by have := G.hw_odd; omega
  have hu : (0 : ℤ) < (G.w : ℤ) ^ J := by positivity
  have huB := G.wpow_le J
  have hM₀ := G.octave_M₀_pos
  -- the period is small against `2^{K/4}`
  have hBpos : 1 ≤ 2 ^ (G.C₂ * (1 + J)) := Nat.one_le_two_pow
  have hH4 : 2 * (G.M₀ ^ J * 2 ^ (G.L₁ * J)) ≤ 2 ^ (K / 4) := by
    have : 2 * (G.M₀ ^ J * 2 ^ (G.L₁ * J)) * 1 ≤
        2 * (G.M₀ ^ J * 2 ^ (G.L₁ * J)) * (D₀ + 2 * E + 3 + 2 ^ (G.C₂ * (1 + J))) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hK4 : 2 ^ (K / 4) ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) (Nat.div_le_self K 4)
  -- per-key scale facts
  have hscale : ∀ k ∈ G.leafKeys J,
      0 < G.M₀ ^ J * 2 ^ G.leafBits J k ∧
      2 * (G.M₀ ^ J * 2 ^ G.leafBits J k) ≤ 2 * (G.M₀ ^ J * 2 ^ (G.L₁ * J)) ∧
      2 ^ K ≤ 2 * (G.M₀ ^ J * 2 ^ G.leafBits J k) * (2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k)) := by
    intro k hk
    have hN := G.leafModulus_le_period hk
    have hN0 : 0 < G.M₀ ^ J * 2 ^ G.leafBits J k := by positivity
    refine ⟨hN0, by omega, two_pow_le_two_mul_div hN0 (by omega)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨-, hN2, hK⟩ := hscale k hk
    obtain ⟨-, -, -, -, hc₀, hc₁⟩ := G.leaf_coeff J k
    have hc₀' : |((G.leaf J k).c₀ : ℝ)| ≤ 2 ^ (G.C₂ * (1 + J)) := by
      rw [← Int.cast_abs]; exact_mod_cast hc₀
    have hc₁' : |((G.leaf J k).c₁ : ℝ)| ≤ 2 ^ (G.C₂ * (1 + J)) := by
      rw [← Int.cast_abs]; exact_mod_cast hc₁
    have hHD' : 2 * (G.M₀ ^ J * 2 ^ G.leafBits J k) *
        (D₀ + 2 * E + 3 + 2 ^ (G.C₂ * (1 + J))) ≤ 2 ^ (K / 4) :=
      le_trans (Nat.mul_le_mul_right _ hN2) hHD
    have hlo := HartTransfer.ChargeHyps.hbig_lo_of_K htn hHD' hK
    exact HartTransfer.ChargeHyps.hbig_of hu _ _ _ _ hc₀' hc₁' n _ _ hlo
  · intro k hk
    obtain ⟨-, hN2, hK⟩ := hscale k hk
    have hHE : 2 * (G.M₀ ^ J * 2 ^ G.leafBits J k) * (E + 2) ≤ 2 ^ (K / 4) := by
      refine le_trans (Nat.mul_le_mul hN2 (by omega)) hHD
    have hlo := HartTransfer.ChargeHyps.hlow_lo_of_K htn hHE hK
    exact HartTransfer.ChargeHyps.hlow_of hu n _ _ hlo
  · intro k hk
    obtain ⟨hN0, hN2, -⟩ := hscale k hk
    have hle := window_lo_add_le (2 ^ K) (G.M₀ ^ J * 2 ^ G.leafBits J k)
    -- `L ≤ 2^K / N + 2 ≤ 2^K + 2`
    have hL : 2 * 2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k) ≤ 2 * 2 ^ K := Nat.div_le_self _ _
    have hlo2 : 2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k) ≤
        2 * 2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k) := Nat.div_le_div_right (by omega)
    have hE : 2 * E + 4 ≤ 2 ^ (K / 4) := by
      have : 2 * (G.M₀ ^ J * 2 ^ (G.L₁ * J)) * (D₀ + 2 * E + 3 + 2 ^ (G.C₂ * (1 + J))) ≥
          1 * (2 * E + 4) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hhL : 3 * (2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
        (2 * 2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k) -
          2 ^ K / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1)) + 2 * E + 1 < 2 ^ (K + 2 + 1) := by
      have e : 2 ^ (K + 2 + 1) = 8 * 2 ^ K := by rw [pow_add, pow_add]; ring
      rw [e]
      omega
    exact HartTransfer.ChargeHyps.hhigh_of hu huB hM1 hT₀ n _ _ _ hhL

end LeafGroupingGuarantee

end CollatzConjecture.AffineCriterion

namespace CollatzConjecture.AffineCriterion

namespace LeafGroupingGuarantee

variable {P Q : AffineForm} (G : LeafGroupingGuarantee P Q)

open HartTransfer.Sample in
/-- **The octave inequality at `X = 2^K`, explicit form (#501 L6d, first step).** The adjacent
changes of a finitely defective `g` on `[2^K, 2^{K+1})` are at most
`(C_surv η^J 2^K + 2H) (λ^n 2EV0/M + 48 ε (2E+5) S) + #leafKeys (2·2^{t_n} λ^n 2EV0/M +
8 ε (2E+5)(2E+1) 2^{t_n} S) + 2JH · #{n ∈ [⌊2^K/C^J⌋, ⌈2^K C^J⌉] : g(P n) ≠ g(Q n)}`, with
`S = (2 √T₀ log M + 1)(1 + 48 EV0/M)`, `H = M₀^J 2^{L₁ J}`, `t_n = 32^n T₀`, where `ε` bounds the
octave change rate on `[K/2, K+2]` (`hoct`). Every constant is explicit; the hypotheses are those
of `charge_window_bound` that are not discharged here (`C₀, λ, M, E`) plus the scale conditions. -/
theorem adj_octave_explicit {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {J : ℕ}
    (hJ : 1 ≤ J) (K : ℕ) {C₀ T₀ E : ℕ} {lam M ε : ℝ} (hC₀ : 1 ≤ C₀)
    (hρ : rhoConst ^ C₀ ≤ 1 / 2) (hT₀ : C₀ * (1 + G.C₂ * (1 + J)) ^ 2 ≤ T₀) (hlam : 0 < lam)
    (hlam8 : lam ≤ 1 / 8) (hθ : rhoConst ^ (31 * T₀) ≤ lam / 2) (hM1 : 1 ≤ M)
    (hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / lam) ^ 2 ≤ M)
    (hME : M ^ 2 ≤ E) (hε : 0 ≤ ε)
    (hT₀' : (20 * Real.log M + 13) ^ 2 * (1 + ((G.C₂ * (1 + J) : ℕ) : ℝ)) ^ 2 ≤ T₀) (n : ℕ)
    (htn : 32 ^ n * T₀ ≤ K / 4)
    (hHD : 2 * (G.M₀ ^ J * 2 ^ (G.L₁ * J)) * (D₀ + 2 * E + 3 + 2 ^ (G.C₂ * (1 + J))) ≤
      2 ^ (K / 4))
    (hX : ((D₀ + 1 : ℕ) : ℝ) * G.C_map ^ (2 * J) ≤ ((2 ^ K : ℕ) : ℝ))
    (hoct : ∀ l, K / 2 ≤ l → l ≤ K + 2 →
      (HartTransfer.ChargeSum.octChanges g l : ℝ) ≤ ε * 2 ^ l) :
    (((Finset.Ico (2 ^ K) (2 * 2 ^ K)).filter (fun x => g x ≠ g (x + 1))).card : ℝ) ≤
      (G.C_surv * G.η ^ J * ((2 ^ K : ℕ) : ℝ) + 2 * ((G.M₀ ^ J * 2 ^ (G.L₁ * J) : ℕ) : ℝ)) *
          (lam ^ n * (2 * EV0Const) / M + 48 * ε * (2 * E + 5) *
            ((2 * (Real.sqrt (T₀ : ℝ) * Real.log M) + 1) * (1 + 48 * EV0Const / M))) +
        ((G.leafKeys J).card : ℝ) *
          (2 * 2 ^ (32 ^ n * T₀) * (lam ^ n * (2 * EV0Const) / M) +
            8 * ε * (2 * E + 5) * (2 * E + 1) * 2 ^ (32 ^ n * T₀) *
              ((2 * (Real.sqrt (T₀ : ℝ) * Real.log M) + 1) * (1 + 48 * EV0Const / M))) +
        (2 * J * ((G.M₀ ^ J * 2 ^ (G.L₁ * J) : ℕ) : ℝ) : ℝ) *
          (((Finset.Icc (Nat.floor (((2 ^ K : ℕ) : ℝ) / G.C_map ^ J))
              (Nat.ceil (((2 ^ K : ℕ) : ℝ) * G.C_map ^ J))).filter
            (fun m => g (P.evalNat m) ≠ g (Q.evalNat m))).card : ℝ) := by
  have hwpos : 0 < G.w := by have := G.hw_odd; omega
  have hu : (0 : ℤ) < (G.w : ℤ) ^ J := by positivity
  obtain ⟨hbig, hlow, hhigh⟩ := G.leaf_window_hyps_of_K (D₀ := D₀) J K hM1 hT₀' n htn hHD
  have hW0 := HartTransfer.ChargeHyps.hW0_of hu (G.wpow_le J) hM1 hT₀' n
  have hW := HartTransfer.ChargeHyps.hW_of hu (G.wpow_le J) hM1 hT₀' n
  have hA := G.adj_leaf hdef J hJ (2 ^ K) hX
  have hF := G.arm_first_term_le hdef hJ (2 ^ K) hC₀ hρ hT₀ hlam hθ hM1 hM hME hε n (K / 2)
    (K + 2) hbig hW0 hW hoct hlow hhigh
  have h1 := HartTransfer.OctaveSums.F₁_sum_le (G.C₂ * (1 + J)) T₀ E hlam hlam8 hM1 hε n
  have h2 := HartTransfer.OctaveSums.F₂_sum_le (G.C₂ * (1 + J)) T₀ E hlam hlam8 hM1 hε n
  have hc1 : 0 ≤ G.C_surv * G.η ^ J * ((2 ^ K : ℕ) : ℝ) +
      2 * ((G.M₀ ^ J * 2 ^ (G.L₁ * J) : ℕ) : ℝ) := by
    have := G.hC_surv; have := G.hη_pos; positivity
  have hc2 : (0 : ℝ) ≤ ((G.leafKeys J).card : ℝ) := Nat.cast_nonneg _
  have hm1 := mul_le_mul_of_nonneg_left (add_le_add_left h1 (lam ^ n * (2 * EV0Const) / M)) hc1
  have hm2 := mul_le_mul_of_nonneg_left
    (add_le_add_left h2 (2 * 2 ^ (32 ^ n * T₀) * (lam ^ n * (2 * EV0Const) / M))) hc2
  simp only at hA hF
  push_cast at hA hF hm1 hm2 ⊢
  linarith

end LeafGroupingGuarantee

end CollatzConjecture.AffineCriterion

#print axioms CollatzConjecture.AffineCriterion.HartTransfer.OctaveSums.band_qfac_sum_le
#print axioms CollatzConjecture.AffineCriterion.LeafGroupingGuarantee.leaf_window_hyps_of_K
#print axioms CollatzConjecture.AffineCriterion.LeafGroupingGuarantee.adj_octave_explicit
