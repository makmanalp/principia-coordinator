import Collatz.Community.Ledger.CycleComplexityRhin

/-!
# The all-`K` cycle complexity corollary without the restriction `λ < 1`

Part lean-ef374f97e3f3, follow-up to lean-2a067840df40 (`CycleComplexityRhin.lean`, n-76cf86a76b).
The corollary `blockComplexity_gt_of_rhin` there assumes `2^S < 2·3^K` (`λ < 1`). Here that
hypothesis is dropped, at the price of explicitly adjusted constants.

Setting: `T = shortcutStep`, `T^[S] m = m` with least period `S`, `0 < m` the cycle minimum,
`K = oddBefore m S`, `v = parityWord m S`, `λ = S - K log₂ 3`.

* `logb_lt_muStar`: under `PeriodicRank.RhinTwoLogBound` (explicit hypothesis), `log₂ m < μ*(K) - 1`
  for every cycle, with no restriction on `λ`.
* `blockComplexity_ge_forward`: a forward head count (from `growth_upper`) gives
  `min S (γ_m (L - log₂ m) - 1) ≤ p_v(L)` with `γ_m = 1 + log 2 / log((3m+1)/(2m))`; `γ_m → γ` as
  `m → ∞`, and `λ` does not enter.
* `blockComplexity_gt_of_rhin_lam`: the landed corollary with threshold
  `(γ (μ*(K) - 1 + λ) + β + 1)/(γ - α)`; for `λ < 1` this is below the landed threshold.
* `blockComplexity_gt_of_rhin_gammaM`: slope `γ_m` instead of `γ`, threshold
  `(γ_m (μ*(K) - 1) + β + 1)/(γ_m - α)`, no `λ` at all.
-/

namespace CollatzConjecture.CycleComplexityAllLambda

open CycleBlockArithmetic BinaryAlphabet BinaryRounded CycleLevelSandwich CycleComplexityRhin

/-- `λ = S - K log₂ 3`. -/
noncomputable def lam (S K : ℕ) : ℝ := (S * Real.log 2 - K * Real.log 3) / Real.log 2

/-- `γ_m = 1 + log 2 / log((3m+1)/(2m))`. -/
noncomputable def gammaM (m : ℕ) : ℝ := 1 + Real.log 2 / Real.log ((3 * m + 1) / (2 * m))

theorem mu_eq (m S K : ℕ) : mu m S K = Real.logb 2 m + lam S K := by
  rw [mu, lam, Real.logb, ← add_div]; ring_nf

theorem oddBefore_pos {m S : ℕ} (hcyc : shortcutStep^[S] m = m) (hm : 0 < m)
    (hmin : ∀ t < S, m ≤ shortcutStep^[t] m) (hS : 0 < S) : 0 < oddBefore m S := by
  rcases Nat.eq_zero_or_pos (oddBefore m S) with h0 | h0
  · have h := size_bound hcyc hm hmin
    rw [h0, pow_zero, pow_zero, mul_one] at h
    have : 2 ≤ 2 ^ S := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS
    omega
  · exact h0

/-- **Rhin bound on the minimum, no `λ` restriction.** `log₂ m < μ*(K) - 1`. -/
theorem logb_lt_muStar (hrhin : PeriodicRank.RhinTwoLogBound) {m S : ℕ}
    (hcyc : shortcutStep^[S] m = m) (hm : 0 < m) (hmin : ∀ t < S, m ≤ shortcutStep^[t] m)
    (hS : 0 < S) :
    Real.logb 2 m < muStar (oddBefore m S) - 1 := by
  set K := oddBefore m S with hK
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hKpos : 0 < K := oddBefore_pos hcyc hm hmin hS
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  set Λ : ℝ := S * Real.log 2 - K * Real.log 3 with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have h1 : ((3 ^ K : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
      exact_mod_cast three_pow_le_two_pow hcyc hm
    push_cast at h1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2
    linarith
  have hmΛ : (m : ℝ) * Λ ≤ K / 3 := by
    have h1 : ((2 ^ S * m ^ K : ℕ) : ℝ) ≤ (((3 * m + 1) ^ K : ℕ) : ℝ) := by
      exact_mod_cast size_bound hcyc hm hmin
    push_cast at h1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at h2
    have h3 : Real.log (3 * (m : ℝ) + 1) - Real.log (3 * m) ≤ 1 / (3 * m) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have := Real.log_le_sub_one_of_pos (x := (3 * (m : ℝ) + 1) / (3 * m)) (by positivity)
      have e : (3 * (m : ℝ) + 1) / (3 * m) - 1 = 1 / (3 * m) := by field_simp; ring
      linarith
    have h4 : Real.log (3 * (m : ℝ)) = Real.log 3 + Real.log m :=
      Real.log_mul (by norm_num) (by positivity)
    have h5 : Λ ≤ K * (1 / (3 * m)) := by
      have := mul_le_mul_of_nonneg_left h3 hKR.le
      rw [hΛ]; nlinarith
    have h6 : (m : ℝ) * (K * (1 / (3 * m))) = K / 3 := by field_simp
    calc (m : ℝ) * Λ ≤ m * (K * (1 / (3 * m))) := mul_le_mul_of_nonneg_left h5 hmR.le
      _ = K / 3 := h6
  have hR := hrhin K hKpos (S : ℤ)
  push_cast at hR
  rw [abs_of_nonneg hΛ0] at hR
  set P : ℝ := (K : ℝ) ^ (133 / 10 : ℝ) with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos hKR _
  have hR' : 1 < 484 * P * Λ := by
    rw [div_lt_iff₀ (by positivity)] at hR; linarith
  have hmlt : (m : ℝ) < 484 * P * K / 3 := by
    have : (m : ℝ) * 1 < m * (484 * P * Λ) := mul_lt_mul_of_pos_left hR' hmR
    nlinarith
  have hlogm : Real.log m < Real.log (484 / 3) + (133 / 10) * Real.log K + Real.log K := by
    have h1 := Real.log_lt_log hmR hmlt
    have e : (484 : ℝ) * P * K / 3 = (484 / 3) * P * K := by ring
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      hP, Real.log_rpow hKR] at h1
    linarith
  have hstar : (muStar K - 1) * Real.log 2 =
      (143 / 10) * Real.log K + Real.log (484 / 3) := by
    rw [muStar, Real.logb, Real.logb]; field_simp; ring
  have hlb : Real.logb 2 m * Real.log 2 = Real.log m := by
    rw [Real.logb]; field_simp
  have : Real.logb 2 m * Real.log 2 < (muStar K - 1) * Real.log 2 := by
    rw [hlb, hstar]; linarith
  exact lt_of_mul_lt_mul_right this l2.le

/-- Theorem 2 count with arbitrary low head positions. -/
theorem min_le_blockComplexity_of_low {m S L p q : ℕ} (hcyc : shortcutStep^[S] m = m)
    (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m)
    (hp : ∀ t < p, t < S → shortcutStep^[t] m < 2 ^ L)
    (hq : ∀ j, 0 < j → j ≤ q → 2 ^ j * m < 2 ^ L) :
    min S (p + q) ≤ blockComplexity (parityWord m S) L := by
  refine le_trans (card_head_tail S p q) (le_trans (Finset.card_le_card ?_)
    (low_position_count_le_blockComplexity hcyc hprim L))
  intro t ht
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Finset.mem_filter] at ht ⊢
  rcases ht with ht | ht
  · exact ⟨by omega, hp t (by omega) (by omega)⟩
  · exact ⟨ht.2, tail_low hcyc ht.2 (hq (S - t) (by omega) (by omega))⟩

/-- Forward head positions are low: from `growth_upper` at the cycle minimum. -/
theorem forward_low {m S L t : ℕ} (hm : 0 < m) (hmin : ∀ i < S, m ≤ shortcutStep^[i] m)
    (ht : t ≤ S) (h : (3 * m + 1) ^ t * m < 2 ^ (L + t) * m ^ t) :
    shortcutStep^[t] m < 2 ^ L := by
  have hg := growth_upper m t m (fun i hi => hmin i (by omega))
  set k := oddBefore m t
  have hkt : k ≤ t := oddBefore_le_self m t
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkt
  have hmd : m ^ d ≤ (3 * m + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  set x := shortcutStep^[t] m
  have h1 : 2 ^ t * m ^ t * x ≤ (3 * m + 1) ^ t * m :=
    calc 2 ^ t * m ^ t * x = m ^ d * (2 ^ t * m ^ k * x) := by rw [hd]; ring
      _ ≤ (3 * m + 1) ^ d * ((3 * m + 1) ^ k * m) :=
          Nat.mul_le_mul hmd hg
      _ = (3 * m + 1) ^ t * m := by rw [hd]; ring
  have h2 : 2 ^ t * m ^ t * x < 2 ^ t * m ^ t * 2 ^ L := by
    calc 2 ^ t * m ^ t * x ≤ (3 * m + 1) ^ t * m := h1
      _ < 2 ^ (L + t) * m ^ t := h
      _ = 2 ^ t * m ^ t * 2 ^ L := by ring
  exact Nat.lt_of_mul_lt_mul_left h2

/-- **Forward Theorem 2.** `min S (γ_m (L - log₂ m) - 1) ≤ p_v(L)`, no `λ`. -/
theorem blockComplexity_ge_forward {m S : ℕ} (hcyc : shortcutStep^[S] m = m)
    (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m) (hm : 0 < m)
    (hmin : ∀ t < S, m ≤ shortcutStep^[t] m) (L : ℕ) :
    min (S : ℝ) (gammaM m * (L - Real.logb 2 m) - 1) ≤
      (blockComplexity (parityWord m S) L : ℝ) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set lm := Real.log (m : ℝ) with hlm
  set la : ℝ := Real.log ((3 * m + 1) / (2 * m)) with hla
  have hla_eq : la = Real.log (3 * m + 1) - Real.log 2 - lm := by
    rw [hla, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]; ring
  have hlapos : 0 < la := by
    rw [hla]; apply Real.log_pos
    rw [one_lt_div (by positivity)]; linarith
  set c : ℝ := L - lm / Real.log 2 with hc
  have hcmul : c * Real.log 2 = L * Real.log 2 - lm := by
    rw [hc, sub_mul, div_mul_cancel₀ _ l2.ne']
  set p : ℕ := ⌈c * Real.log 2 / la⌉₊ with hp
  set q : ℕ := ⌈c⌉₊ - 1 with hq
  have key := min_le_blockComplexity_of_low (L := L) (p := p) (q := q) hcyc hprim ?hp ?hq
  case hp =>
    intro t ht htS
    apply forward_low hm hmin htS.le
    have ht' : (t : ℝ) < c * Real.log 2 / la := Nat.lt_ceil.mp ht
    rw [lt_div_iff₀ hlapos] at ht'
    have hlog : Real.log (((3 : ℝ) * m + 1) ^ t * m) < Real.log ((2 : ℝ) ^ (L + t) * m ^ t) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      rw [hla_eq] at ht'
      nlinarith
    have hlt := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
    exact_mod_cast hlt
  case hq =>
    intro j hj hjq
    have hj' : j < ⌈c⌉₊ := by omega
    have hjc : (j : ℝ) < c := Nat.lt_ceil.mp hj'
    have hlog : Real.log ((2 : ℝ) ^ j * m) < Real.log ((2 : ℝ) ^ L) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have := mul_lt_mul_of_pos_right hjc l2
      linarith
    have hlt := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
    exact_mod_cast hlt
  have hkeyR : ((min S (p + q) : ℕ) : ℝ) ≤ (blockComplexity (parityWord m S) L : ℝ) := by
    exact_mod_cast key
  refine le_trans ?_ hkeyR
  rw [Nat.cast_min, Nat.cast_add]
  refine min_le_min le_rfl ?_
  have hpge : c * Real.log 2 / la ≤ (p : ℝ) := Nat.le_ceil _
  have hqge : c - 1 ≤ (q : ℝ) := by
    rcases Nat.eq_zero_or_pos ⌈c⌉₊ with h0 | h0
    · have : c ≤ 0 := Nat.ceil_eq_zero.mp h0
      have hq0 : q = 0 := by omega
      rw [hq0]; push_cast; linarith
    · have hq1 : (q : ℝ) = (⌈c⌉₊ : ℝ) - 1 := by
        rw [hq, Nat.cast_sub (by omega)]; push_cast; ring
      rw [hq1]
      linarith [Nat.le_ceil c]
  have hcL : (L : ℝ) - Real.logb 2 m = c := by rw [hc, Real.logb]
  have hgam : gammaM m * c = c * Real.log 2 / la + c := by
    rw [gammaM, ← hla]; field_simp; ring
  rw [hcL, hgam]
  linarith

/-- **Corollary, `λ` in the threshold.** Under Rhin, with no restriction on `λ`, every
`L ≥ (γ (μ*(K) - 1 + λ) + β + 1)/(γ - α)` with `α L + β < S` has `α L + β < p_v(L)`. -/
theorem blockComplexity_gt_of_rhin_lam (hrhin : PeriodicRank.RhinTwoLogBound) {m S : ℕ}
    (hcyc : shortcutStep^[S] m = m) (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m)
    (hm : 0 < m) (hmin : ∀ t < S, m ≤ shortcutStep^[t] m) (hS : 0 < S)
    {α β : ℝ} (hα : α < gamma) (L : ℕ)
    (hL : (gamma * (muStar (oddBefore m S) - 1 + lam S (oddBefore m S)) + β + 1) / (gamma - α)
      ≤ L)
    (hroom : α * L + β < S) :
    α * L + β < (blockComplexity (parityWord m S) L : ℝ) := by
  have hT := blockComplexity_ge hcyc hprim hm L
  have hlog := logb_lt_muStar hrhin hcyc hm hmin hS
  have hmu : mu m S (oddBefore m S) < muStar (oddBefore m S) - 1 + lam S (oddBefore m S) := by
    rw [mu_eq]; linarith
  have hgpos : 0 < gamma := by
    unfold gamma
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hga : 0 < gamma - α := by linarith
  rw [div_le_iff₀ hga] at hL
  have h1 : α * L + β < gamma * (L - mu m S (oddBefore m S)) - 1 := by
    have := mul_lt_mul_of_pos_left hmu hgpos
    nlinarith
  exact lt_of_lt_of_le (lt_min hroom h1) hT

theorem gammaM_pos {m : ℕ} (hm : 0 < m) : 0 < gammaM m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have : 0 < Real.log ((3 * (m : ℝ) + 1) / (2 * m)) := by
    apply Real.log_pos
    rw [one_lt_div (by positivity)]; linarith
  unfold gammaM
  have := div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) this
  linarith

/-- **Corollary, slope `γ_m`.** Under Rhin, with no restriction on `λ`, for `α < γ_m` every
`L ≥ (γ_m (μ*(K) - 1) + β + 1)/(γ_m - α)` with `α L + β < S` has `α L + β < p_v(L)`. -/
theorem blockComplexity_gt_of_rhin_gammaM (hrhin : PeriodicRank.RhinTwoLogBound) {m S : ℕ}
    (hcyc : shortcutStep^[S] m = m) (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m)
    (hm : 0 < m) (hmin : ∀ t < S, m ≤ shortcutStep^[t] m) (hS : 0 < S)
    {α β : ℝ} (hα : α < gammaM m) (L : ℕ)
    (hL : (gammaM m * (muStar (oddBefore m S) - 1) + β + 1) / (gammaM m - α) ≤ L)
    (hroom : α * L + β < S) :
    α * L + β < (blockComplexity (parityWord m S) L : ℝ) := by
  have hT := blockComplexity_ge_forward hcyc hprim hm hmin L
  have hlog := logb_lt_muStar hrhin hcyc hm hmin hS
  have hgpos := gammaM_pos hm
  have hga : 0 < gammaM m - α := by linarith
  rw [div_le_iff₀ hga] at hL
  have h1 : α * L + β < gammaM m * (L - Real.logb 2 m) - 1 := by
    have := mul_lt_mul_of_pos_left hlog hgpos
    nlinarith
  exact lt_of_lt_of_le (lt_min hroom h1) hT

end CollatzConjecture.CycleComplexityAllLambda
