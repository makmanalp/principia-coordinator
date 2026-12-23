import Collatz.Community.Ledger.CycleLevelSandwich

/-!
# Linear factor complexity of integral cycle words, and the all-`K` corollary under Rhin

Part lean-2a067840df40; source: n-d0ae4bd635 (Pandoro356), Theorem 2 and Corollary 3, with the
attribution erratum: the counting argument behind the slope `1/log₂(3/2)` is A. Dubickas (2009,
Glasgow Math. J. 51, Thm. 5 / Cor. 4); the cycle-word form here runs it on the level sandwich.
Built on `CycleLevelSandwich` (n-6290be8484), `LocalTwoAdicRepeatBound` (n-b07c4b766b) and
@ChristianKudeba's `blockComplexity` (CycleProfileComplexity.lean).

Setting: `T = shortcutStep`, `T^[S] m = m` with least period `S`, `0 < m`, `K = oddBefore m S`,
`v = parityWord m S`.

* `min_le_blockComplexity` (pure `ℕ`): `p` head positions with `2^S m 3^t < 2^(L+t) 3^K` and
  `q` tail positions with `2^j m < 2^L` give `min S (p+q) ≤ blockComplexity v L`.
* `blockComplexity_ge`: `min S (γ (L - μ) - 1) ≤ blockComplexity v L`, with
  `γ = log 3 / log (3/2)` and `μ = log₂ m + S - K log₂ 3`.
* `size_bound`: at the cycle minimum, `2^S m^K ≤ (3m+1)^K`.
* `blockComplexity_gt_of_rhin`: under `PeriodicRank.RhinTwoLogBound` (an explicit hypothesis,
  not an axiom) and `2^S < 2·3^K` (the case `λ < 1`, i.e. `S = ⌈K log₂ 3⌉`), every
  `L ≥ (γ μ*(K) + β + 1)/(γ - α)` with `α L + β < S` has `α L + β < blockComplexity v L`, where
  `μ*(K) = 14.3 log₂ K + log₂(484/3) + 1`. So no cycle word of this kind has
  `p_v(L) ≤ α L + β` at such an `L`, for any `K`.
-/

namespace CollatzConjecture.CycleComplexityRhin

open CycleBlockArithmetic BinaryAlphabet BinaryRounded CycleLevelSandwich

theorem oddBefore_le_self (n t : ℕ) : oddBefore n t ≤ t := by
  unfold oddBefore
  calc ∑ i ∈ Finset.range t, shortcutStep^[i] n % 2 ≤ ∑ _i ∈ Finset.range t, 1 :=
        Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))
    _ = t := by simp

theorem oddBefore_mono (n : ℕ) {t u : ℕ} (h : t ≤ u) : oddBefore n t ≤ oddBefore n u := by
  have := oddBefore_add n t (u - t)
  rw [show t + (u - t) = u by omega] at this
  omega

/-- Head positions are low. -/
theorem head_low {m S L t : ℕ} (hcyc : shortcutStep^[S] m = m) (ht : t < S)
    (h : 2 ^ S * m * 3 ^ t < 2 ^ (L + t) * 3 ^ oddBefore m S) :
    shortcutStep^[t] m < 2 ^ L := by
  by_contra hc
  have hc' : 2 ^ L ≤ shortcutStep^[t] m := not_lt.mp hc
  have hup := level_sandwich_upper hcyc ht.le
  have hkt : oddBefore m t ≤ t := oddBefore_le_self m t
  have hkK : oddBefore m t ≤ oddBefore m S := oddBefore_mono m ht.le
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkK
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ht.le
  rw [hd, hr] at h
  rw [hd, hr, show oddBefore m t + d - oddBefore m t = d by omega,
    show t + r - t = r by omega] at hup
  set k := oddBefore m t
  have h1 : 3 ^ d * 2 ^ L ≤ 2 ^ r * m := le_trans (Nat.mul_le_mul_left _ hc') hup
  have h4 : 3 ^ k ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) hkt
  have h5 : 2 ^ (L + t) * 3 ^ (k + d) ≤ 2 ^ (t + r) * m * 3 ^ t :=
    calc 2 ^ (L + t) * 3 ^ (k + d) = (3 ^ d * 2 ^ L) * (3 ^ k * 2 ^ t) := by ring
      _ ≤ (2 ^ r * m) * (3 ^ k * 2 ^ t) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (t + r) * m * 3 ^ k := by ring
      _ ≤ 2 ^ (t + r) * m * 3 ^ t := Nat.mul_le_mul_left _ h4
  exact absurd h (not_lt.mpr h5)

/-- Tail positions are low. -/
theorem tail_low {m S L t : ℕ} (hcyc : shortcutStep^[S] m = m) (ht : t < S)
    (h : 2 ^ (S - t) * m < 2 ^ L) : shortcutStep^[t] m < 2 ^ L := by
  have hup := level_sandwich_upper hcyc ht.le
  have h1 : shortcutStep^[t] m ≤ 3 ^ (oddBefore m S - oddBefore m t) * shortcutStep^[t] m :=
    Nat.le_mul_of_pos_left _ (by positivity)
  exact lt_of_le_of_lt (le_trans h1 hup) h

theorem card_head_tail (S p q : ℕ) :
    min S (p + q) ≤ (Finset.range (min S p) ∪ Finset.Ico (S - q) S).card := by
  by_cases hpq : p + q ≤ S
  · have hdisj : Disjoint (Finset.range (min S p)) (Finset.Ico (S - q) S) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_range, Finset.mem_Ico] at ha hb
      omega
    have hc := Finset.card_union_add_card_inter (Finset.range (min S p)) (Finset.Ico (S - q) S)
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, Finset.card_range,
      Nat.card_Ico] at hc
    omega
  · have hsub : Finset.range S ⊆ Finset.range (min S p) ∪ Finset.Ico (S - q) S := by
      intro a ha
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at ha ⊢
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    omega

/-- **Theorem 2, pure `ℕ` form.** -/
theorem min_le_blockComplexity {m S L p q : ℕ} (hcyc : shortcutStep^[S] m = m)
    (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m)
    (hp : ∀ t < p, 2 ^ S * m * 3 ^ t < 2 ^ (L + t) * 3 ^ oddBefore m S)
    (hq : ∀ j, 0 < j → j ≤ q → 2 ^ j * m < 2 ^ L) :
    min S (p + q) ≤ blockComplexity (parityWord m S) L := by
  refine le_trans (card_head_tail S p q) (le_trans (Finset.card_le_card ?_)
    (low_position_count_le_blockComplexity hcyc hprim L))
  intro t ht
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Finset.mem_filter] at ht ⊢
  rcases ht with ht | ht
  · exact ⟨by omega, head_low hcyc (by omega) (hp t (by omega))⟩
  · exact ⟨ht.2, tail_low hcyc ht.2 (hq (S - t) (by omega) (by omega))⟩

/-- `γ = log 3 / log (3/2) ≈ 2.7095`. -/
noncomputable def gamma : ℝ := Real.log 3 / Real.log (3 / 2)

/-- `μ = log₂ m + S - K log₂ 3` (natural logs over `log 2`). -/
noncomputable def mu (m S K : ℕ) : ℝ := (Real.log m + S * Real.log 2 - K * Real.log 3) / Real.log 2

theorem three_pow_le_two_pow {m S : ℕ} (hcyc : shortcutStep^[S] m = m) (hm : 0 < m) :
    3 ^ oddBefore m S ≤ 2 ^ S := by
  have h := level_sandwich_upper hcyc (Nat.zero_le S)
  have h0 : oddBefore m 0 = 0 := by simp [oddBefore]
  rw [h0, Nat.sub_zero, Nat.sub_zero, Function.iterate_zero_apply] at h
  exact Nat.le_of_mul_le_mul_right h hm

theorem log_three_eq : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num

/-- **Theorem 2, real form.** `min S (γ (L - μ) - 1) ≤ p_v(L)`. -/
theorem blockComplexity_ge {m S : ℕ} (hcyc : shortcutStep^[S] m = m)
    (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m) (hm : 0 < m) (L : ℕ) :
    min (S : ℝ) (gamma * (L - mu m S (oddBefore m S)) - 1) ≤
      (blockComplexity (parityWord m S) L : ℝ) := by
  set K := oddBefore m S with hK
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have l3 := log_three_eq
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set lm := Real.log (m : ℝ) with hlm
  set H : ℝ := L - mu m S K with hH
  set c : ℝ := L - lm / Real.log 2 with hc
  -- λ ≥ 0
  have hlam : 0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3 := by
    have h1 : ((3 ^ K : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
      exact_mod_cast three_pow_le_two_pow hcyc hm
    push_cast at h1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2
    linarith
  have hmu2 : mu m S K * Real.log 2 = lm + S * Real.log 2 - K * Real.log 3 := by
    rw [mu]; exact div_mul_cancel₀ _ l2.ne'
  have hHmul : H * Real.log 2 = L * Real.log 2 - (lm + S * Real.log 2 - K * Real.log 3) := by
    rw [hH, sub_mul, hmu2]
  have hcmul : c * Real.log 2 = L * Real.log 2 - lm := by
    rw [hc, sub_mul, div_mul_cancel₀ _ l2.ne']
  set p : ℕ := ⌈H * Real.log 2 / Real.log (3 / 2)⌉₊ with hp
  set q : ℕ := ⌈c⌉₊ - 1 with hq
  have key := min_le_blockComplexity (L := L) (p := p) (q := q) hcyc hprim ?hp ?hq
  case hp =>
    intro t ht
    have ht' : (t : ℝ) < H * Real.log 2 / Real.log (3 / 2) := Nat.lt_ceil.mp ht
    rw [lt_div_iff₀ l32] at ht'
    have hlog : Real.log ((2 : ℝ) ^ S * m * 3 ^ t) < Real.log ((2 : ℝ) ^ (L + t) * 3 ^ K) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_pow]
      push_cast
      have e1 : (t : ℝ) * Real.log 3 = t * Real.log 2 + t * Real.log (3 / 2) := by
        rw [l3]; ring
      have e2 : ((L : ℝ) + t) * Real.log 2 = L * Real.log 2 + t * Real.log 2 := by ring
      linarith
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
  have hpge : H * Real.log 2 / Real.log (3 / 2) ≤ (p : ℝ) := Nat.le_ceil _
  have hqge : c - 1 ≤ (q : ℝ) := by
    rcases Nat.eq_zero_or_pos ⌈c⌉₊ with h0 | h0
    · have : c ≤ 0 := Nat.ceil_eq_zero.mp h0
      have hq0 : q = 0 := by omega
      rw [hq0]; push_cast; linarith
    · have hq1 : (q : ℝ) = (⌈c⌉₊ : ℝ) - 1 := by
        rw [hq, Nat.cast_sub (by omega)]; push_cast; ring
      rw [hq1]
      linarith [Nat.le_ceil c]
  have hcH : H ≤ c := by
    have : (c - H) * Real.log 2 = S * Real.log 2 - K * Real.log 3 := by
      rw [sub_mul, hcmul, hHmul]; ring
    have h2 : 0 ≤ (c - H) * Real.log 2 := by rw [this]; exact hlam
    have := nonneg_of_mul_nonneg_left h2 l2
    linarith
  have hgam : gamma * H = H * Real.log 2 / Real.log (3 / 2) + H := by
    rw [gamma, l3]; field_simp
  linarith

/-- One step of the size bound: at a value `n ≥ m`, `2 m^{n%2} T(n) ≤ (3m+1)^{n%2} n`. -/
theorem step_upper {m n : ℕ} (hmn : m ≤ n) :
    2 * m ^ (n % 2) * shortcutStep n ≤ (3 * m + 1) ^ (n % 2) * n := by
  unfold shortcutStep
  rcases Nat.even_or_odd n with h | h
  · rw [if_pos h, Nat.even_iff.mp h]
    obtain ⟨a, ha⟩ := h
    have : n / 2 = a := by omega
    rw [this, pow_zero, pow_zero]; omega
  · rw [if_neg (Nat.not_even_iff_odd.mpr h), Nat.odd_iff.mp h]
    obtain ⟨a, ha⟩ := h
    have : (3 * n + 1) / 2 = 3 * a + 2 := by omega
    rw [this, pow_one, pow_one]
    subst ha
    nlinarith

theorem growth_upper (m j : ℕ) : ∀ n : ℕ, (∀ i < j, m ≤ shortcutStep^[i] n) →
    2 ^ j * m ^ oddBefore n j * shortcutStep^[j] n ≤ (3 * m + 1) ^ oddBefore n j * n := by
  induction j with
  | zero => intro n _; simp [oddBefore]
  | succ j ih =>
      intro n hmin
      have hadd := oddBefore_add n 1 j
      rw [add_comm 1 j] at hadd
      rw [hadd]
      have h1 : oddBefore n 1 = n % 2 := by simp [oddBefore]
      rw [h1, Function.iterate_one, Function.iterate_succ_apply]
      have hs := step_upper (m := m) (n := n) (by simpa using hmin 0 (by omega))
      have hi := ih (shortcutStep n) (fun i hi => by
        have := hmin (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this)
      set o := oddBefore (shortcutStep n) j
      calc 2 ^ (j + 1) * m ^ (n % 2 + o) * shortcutStep^[j] (shortcutStep n)
          = 2 * m ^ (n % 2) * (2 ^ j * m ^ o * shortcutStep^[j] (shortcutStep n)) := by ring
        _ ≤ 2 * m ^ (n % 2) * ((3 * m + 1) ^ o * shortcutStep n) := Nat.mul_le_mul_left _ hi
        _ = (3 * m + 1) ^ o * (2 * m ^ (n % 2) * shortcutStep n) := by ring
        _ ≤ (3 * m + 1) ^ o * ((3 * m + 1) ^ (n % 2) * n) := Nat.mul_le_mul_left _ hs
        _ = (3 * m + 1) ^ (n % 2 + o) * n := by ring

/-- **Size bound at the minimum.** If `m` is the least value of its cycle, `2^S m^K ≤ (3m+1)^K`. -/
theorem size_bound {m S : ℕ} (hcyc : shortcutStep^[S] m = m) (hm : 0 < m)
    (hmin : ∀ t < S, m ≤ shortcutStep^[t] m) :
    2 ^ S * m ^ oddBefore m S ≤ (3 * m + 1) ^ oddBefore m S := by
  have h := growth_upper m S m hmin
  rw [hcyc] at h
  exact Nat.le_of_mul_le_mul_right h hm

/-- `μ*(K) = 14.3 log₂ K + log₂(484/3) + 1`. -/
noncomputable def muStar (K : ℕ) : ℝ :=
  (143 / 10) * Real.logb 2 K + Real.logb 2 (484 / 3) + 1

/-- Under Rhin and `λ < 1`, `μ < μ*(K)` at the cycle minimum. -/
theorem mu_lt_muStar (hrhin : PeriodicRank.RhinTwoLogBound) {m S : ℕ}
    (hcyc : shortcutStep^[S] m = m) (hm : 0 < m) (hmin : ∀ t < S, m ≤ shortcutStep^[t] m)
    (hS : 0 < S) (hlam : 2 ^ S < 2 * 3 ^ oddBefore m S) :
    mu m S (oddBefore m S) < muStar (oddBefore m S) := by
  set K := oddBefore m S with hK
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0, pow_zero] at hlam
      have : 2 ≤ 2 ^ S := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS
      omega
    · exact h0
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  set Λ : ℝ := S * Real.log 2 - K * Real.log 3 with hΛ
  -- Λ ≥ 0
  have hΛ0 : 0 ≤ Λ := by
    have h1 : ((3 ^ K : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
      exact_mod_cast three_pow_le_two_pow hcyc hm
    push_cast at h1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2
    linarith
  -- Λ < log 2
  have hΛ2 : Λ < Real.log 2 := by
    have h1 : ((2 ^ S : ℕ) : ℝ) < ((2 * 3 ^ K : ℕ) : ℝ) := by exact_mod_cast hlam
    push_cast at h1
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h2
    linarith
  -- m Λ ≤ K / 3
  have hmΛ : (m : ℝ) * Λ ≤ K / 3 := by
    have h1 : ((2 ^ S * m ^ K : ℕ) : ℝ) ≤ (((3 * m + 1) ^ K : ℕ) : ℝ) := by
      exact_mod_cast size_bound hcyc hm hmin
    push_cast at h1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at h2
    -- log(3m+1) - log(3m) ≤ 1/(3m)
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
  -- Rhin
  have hR := hrhin K hKpos (S : ℤ)
  push_cast at hR
  rw [abs_of_nonneg hΛ0] at hR
  set P : ℝ := (K : ℝ) ^ (133 / 10 : ℝ) with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos hKR _
  have hR' : 1 < 484 * P * Λ := by
    rw [div_lt_iff₀ (by positivity)] at hR; linarith
  -- m < 484 P K / 3
  have hmlt : (m : ℝ) < 484 * P * K / 3 := by
    have : (m : ℝ) * 1 < m * (484 * P * Λ) := mul_lt_mul_of_pos_left hR' hmR
    nlinarith
  have hlogm : Real.log m < Real.log (484 / 3) + (133 / 10) * Real.log K + Real.log K := by
    have h1 := Real.log_lt_log hmR hmlt
    have e : (484 : ℝ) * P * K / 3 = (484 / 3) * P * K := by ring
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      hP, Real.log_rpow hKR] at h1
    linarith
  -- assemble
  have hmu : mu m S K * Real.log 2 = Real.log m + Λ := by
    rw [mu, hΛ]; field_simp; ring
  have hstar : muStar K * Real.log 2 =
      (143 / 10) * Real.log K + Real.log (484 / 3) + Real.log 2 := by
    rw [muStar, Real.logb, Real.logb]; field_simp
  have : mu m S K * Real.log 2 < muStar K * Real.log 2 := by
    rw [hmu, hstar]; linarith
  exact lt_of_mul_lt_mul_right this l2.le

/-- **Corollary 3 (all `K`, Rhin explicit).** Under `PeriodicRank.RhinTwoLogBound` and
`2^S < 2·3^K`, at the minimum `m` of a positive integral cycle of least period `S`, every length
`L ≥ (γ μ*(K) + β + 1)/(γ - α)` with `α L + β < S` has `α L + β < p_v(L)`. -/
theorem blockComplexity_gt_of_rhin (hrhin : PeriodicRank.RhinTwoLogBound) {m S : ℕ}
    (hcyc : shortcutStep^[S] m = m) (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m)
    (hm : 0 < m) (hmin : ∀ t < S, m ≤ shortcutStep^[t] m) (hS : 0 < S)
    (hlam : 2 ^ S < 2 * 3 ^ oddBefore m S) {α β : ℝ} (hα : α < gamma) (L : ℕ)
    (hL : (gamma * muStar (oddBefore m S) + β + 1) / (gamma - α) ≤ L)
    (hroom : α * L + β < S) :
    α * L + β < (blockComplexity (parityWord m S) L : ℝ) := by
  have hT := blockComplexity_ge hcyc hprim hm L
  have hmu := mu_lt_muStar hrhin hcyc hm hmin hS hlam
  have hgpos : 0 < gamma := by
    unfold gamma
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hga : 0 < gamma - α := by linarith
  rw [div_le_iff₀ hga] at hL
  have h1 : α * L + β < gamma * (L - mu m S (oddBefore m S)) - 1 := by
    have := mul_lt_mul_of_pos_left hmu hgpos
    nlinarith
  exact lt_of_lt_of_le (lt_min hroom h1) hT

end CollatzConjecture.CycleComplexityRhin
