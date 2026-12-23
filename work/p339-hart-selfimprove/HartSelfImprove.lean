import Mathlib

/-!
# Self-improvement step of Hart's transfer (backlog #501, L6d)

Pure real analysis, independent of the Collatz-specific files.

* `selfImprove_bound`: if `0 ≤ a K ≤ A₀` and, for `K ≥ K₀`, every bound `M` on `a` over the window
  `Icc (K/2) (K+2)` gives `a K ≤ c * M + C * K^(-p)`, with `c * 2^p < 1` (no sign needed on `c`), `0 ≤ C`, `0 ≤ p`,
  then `a K ≤ C' * K^(-p)` for all `K ≥ 1`, with the explicit constant
  `C' = 2^p * max (A₀ * (K₀+1)^p) (C / (1 - c * 2^p))`.
* `selfImprove_sup`: the same with the window maximum written as `Finset.sup'`.
* `exists_J_small`: for `0 < η < 1`, `C₃ ≥ 0`, any real `q`, `c* > 0` there is `J ≥ 1` with
  `C₃ (1+J)^q η^J ≤ c*`.
* `selfImprove_octave`: the combination in the octave-inequality shape
  `c = C₃ (1+J)^(2+2p) η^J`, with `K₀` and `C` allowed to depend on `J`.

Condition on `c`: the proof goes through the dyadic tails `K ≥ 2^j (K₀+1)`, and needs
`c * 2^p < 1`. This is sharp: with `c = 1/2`, `p = 1`, the sequence `a K = log K / K` satisfies the
hypothesis (for `C ≥ log 2`) but is not `O(1/K)`; so `c ≤ 1/2` alone does not suffice at `p = 1`.
The forward reach `K+2` of the window costs nothing, since every window element is `≥ K/2`.
-/

namespace HartSelfImprove

open Filter Topology

/-- The dyadic induction: on the tail `K ≥ 2^j m₀` the bound `B (2^j m₀)^(-p)` holds. -/
theorem dyadic_tail (a : ℕ → ℝ) (A₀ c C p : ℝ) (K₀ : ℕ)
    (ha : ∀ K, a K ≤ A₀) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hrec : ∀ K, K₀ ≤ K → ∀ M : ℝ, (∀ l ∈ Finset.Icc (K / 2) (K + 2), a l ≤ M) →
      a K ≤ c * M + C * (K : ℝ) ^ (-p))
    (B : ℝ) (hB0 : A₀ * ((K₀ + 1 : ℕ) : ℝ) ^ p ≤ B) (hB1 : c * 2 ^ p * B + C ≤ B) :
    ∀ j : ℕ, ∀ K, 2 ^ j * (K₀ + 1) ≤ K → a K ≤ B * ((2 ^ j * (K₀ + 1) : ℕ) : ℝ) ^ (-p) := by
  intro j
  induction j with
  | zero =>
    intro K _
    have hm : (0 : ℝ) < ((2 ^ 0 * (K₀ + 1) : ℕ) : ℝ) := by positivity
    have hpow : 0 < ((2 ^ 0 * (K₀ + 1) : ℕ) : ℝ) ^ p := Real.rpow_pos_of_pos hm p
    have e : ((2 ^ 0 * (K₀ + 1) : ℕ) : ℝ) = ((K₀ + 1 : ℕ) : ℝ) := by simp
    rw [Real.rpow_neg hm.le, e]
    rw [e] at hpow
    rw [← div_eq_mul_inv, le_div_iff₀ hpow]
    calc a K * ((K₀ + 1 : ℕ) : ℝ) ^ p ≤ A₀ * ((K₀ + 1 : ℕ) : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right (ha K) hpow.le
      _ ≤ B := hB0
  | succ j ih =>
    intro K hK
    set m : ℕ := 2 ^ j * (K₀ + 1) with hmdef
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2m : 2 ^ (j + 1) * (K₀ + 1) = 2 * m := by rw [hmdef, pow_succ]; ring
    rw [h2m] at hK ⊢
    have hK₀ : K₀ ≤ K := by
      have : K₀ + 1 ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have hwin : ∀ l ∈ Finset.Icc (K / 2) (K + 2), a l ≤ B * (m : ℝ) ^ (-p) := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      exact ih l (by omega)
    have h1 := hrec K hK₀ _ hwin
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have h2mpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
    have hKle : ((2 * m : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hKp : (K : ℝ) ^ (-p) ≤ ((2 * m : ℕ) : ℝ) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos h2mpos hKle (by linarith)
    have hsplit : (m : ℝ) ^ (-p) = 2 ^ p * ((2 * m : ℕ) : ℝ) ^ (-p) := by
      have e : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      rw [e, Real.mul_rpow (by norm_num) hmpos.le, Real.rpow_neg (x := (m : ℝ)) hmpos.le,
        Real.rpow_neg (x := (2 : ℝ)) (by norm_num)]
      have h2p : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos (by norm_num) p
      have hmp : (0 : ℝ) < (m : ℝ) ^ p := Real.rpow_pos_of_pos hmpos p
      field_simp
    have hX : 0 ≤ ((2 * m : ℕ) : ℝ) ^ (-p) := (Real.rpow_pos_of_pos h2mpos _).le
    calc a K ≤ c * (B * (m : ℝ) ^ (-p)) + C * (K : ℝ) ^ (-p) := h1
      _ ≤ c * (B * (m : ℝ) ^ (-p)) + C * ((2 * m : ℕ) : ℝ) ^ (-p) := by
          have := mul_le_mul_of_nonneg_left hKp hC
          linarith
      _ = (c * 2 ^ p * B + C) * ((2 * m : ℕ) : ℝ) ^ (-p) := by rw [hsplit]; ring
      _ ≤ B * ((2 * m : ℕ) : ℝ) ^ (-p) := mul_le_mul_of_nonneg_right hB1 hX

/-- **Self-improvement** (window bound form). Explicit constant
`C' = 2^p * max (A₀ * (K₀+1)^p) (C / (1 - c * 2^p))`. -/
theorem selfImprove_bound (a : ℕ → ℝ) (A₀ c C p : ℝ) (K₀ : ℕ)
    (ha0 : ∀ K, 0 ≤ a K) (ha : ∀ K, a K ≤ A₀) (hc2 : c * 2 ^ p < 1)
    (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hrec : ∀ K, K₀ ≤ K → ∀ M : ℝ, (∀ l ∈ Finset.Icc (K / 2) (K + 2), a l ≤ M) →
      a K ≤ c * M + C * (K : ℝ) ^ (-p)) :
    ∀ K : ℕ, 1 ≤ K →
      a K ≤ (2 ^ p * max (A₀ * ((K₀ + 1 : ℕ) : ℝ) ^ p) (C / (1 - c * 2 ^ p))) *
        (K : ℝ) ^ (-p) := by
  set B := max (A₀ * ((K₀ + 1 : ℕ) : ℝ) ^ p) (C / (1 - c * 2 ^ p)) with hBdef
  have hB0 : A₀ * ((K₀ + 1 : ℕ) : ℝ) ^ p ≤ B := le_max_left _ _
  have hr : 0 < 1 - c * 2 ^ p := by linarith
  have hB1 : c * 2 ^ p * B + C ≤ B := by
    have h := le_max_right (A₀ * ((K₀ + 1 : ℕ) : ℝ) ^ p) (C / (1 - c * 2 ^ p))
    rw [← hBdef, div_le_iff₀ hr] at h
    linarith
  have hA₀ : 0 ≤ A₀ := (ha0 0).trans (ha 0)
  have hBnn : 0 ≤ B := le_trans (by positivity) hB0
  have h2p : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) hp
  intro K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKp : 0 < (K : ℝ) ^ (-p) := Real.rpow_pos_of_pos hKpos _
  set m₀ := K₀ + 1 with hm₀
  by_cases hsmall : K < m₀
  · -- small `K`: `a K ≤ A₀ ≤ A₀ m₀^p K^(-p) ≤ B K^(-p) ≤ 2^p B K^(-p)`
    have hKm : (K : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hsmall.le
    have hpowle : (K : ℝ) ^ p ≤ (m₀ : ℝ) ^ p := Real.rpow_le_rpow hKpos.le hKm hp
    have hKpp : 0 < (K : ℝ) ^ p := Real.rpow_pos_of_pos hKpos p
    have e : A₀ * (m₀ : ℝ) ^ p * (K : ℝ) ^ (-p) = A₀ * ((m₀ : ℝ) ^ p / (K : ℝ) ^ p) := by
      rw [Real.rpow_neg hKpos.le]; ring
    have h1 : A₀ ≤ A₀ * (m₀ : ℝ) ^ p * (K : ℝ) ^ (-p) := by
      rw [e]; exact le_mul_of_one_le_right hA₀ ((one_le_div hKpp).2 hpowle)
    have hcast : ((K₀ + 1 : ℕ) : ℝ) = (m₀ : ℝ) := by rw [hm₀]
    have h2 : A₀ * (m₀ : ℝ) ^ p * (K : ℝ) ^ (-p) ≤ B * (K : ℝ) ^ (-p) := by
      rw [← hcast]; exact mul_le_mul_of_nonneg_right hB0 hKp.le
    have h3 : B * (K : ℝ) ^ (-p) ≤ 2 ^ p * B * (K : ℝ) ^ (-p) := by
      have := mul_le_mul_of_nonneg_right h2p (mul_nonneg hBnn hKp.le)
      linarith
    exact (ha K).trans (h1.trans (h2.trans h3))
  · -- large `K`: pick `j` with `2^j m₀ ≤ K < 2^(j+1) m₀`
    push Not at hsmall
    have hm₀pos : 0 < m₀ := by omega
    set q := K / m₀ with hq
    have hq1 : q ≠ 0 := by
      rw [hq]; exact (Nat.div_pos hsmall hm₀pos).ne'
    set j := Nat.log 2 q with hj
    have hlo : 2 ^ j ≤ q := Nat.pow_log_le_self 2 hq1
    have hhi : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    set N := 2 ^ j * m₀ with hN
    have hNK : N ≤ K := by
      calc N ≤ q * m₀ := Nat.mul_le_mul_right _ hlo
        _ ≤ K := Nat.div_mul_le_self K m₀
    have hKN : K ≤ 2 * N := by
      have h1 : K < q * m₀ + m₀ := Nat.lt_div_mul_add hm₀pos
      have h2 : (q + 1) * m₀ ≤ 2 ^ (j + 1) * m₀ := Nat.mul_le_mul_right _ hhi
      have h3 : 2 ^ (j + 1) * m₀ = 2 * N := by rw [hN, pow_succ]; ring
      nlinarith
    have hmain := dyadic_tail a A₀ c C p K₀ ha hC hp hrec B hB0 hB1 j K hNK
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by rw [hN]; positivity
      exact_mod_cast this
    have hK2 : (K : ℝ) / 2 ≤ (N : ℝ) := by
      have : (K : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hKN
      linarith
    have hNp : (N : ℝ) ^ (-p) ≤ ((K : ℝ) / 2) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hK2 (by linarith)
    have hhalf : ((K : ℝ) / 2) ^ (-p) = 2 ^ p * (K : ℝ) ^ (-p) := by
      rw [Real.div_rpow hKpos.le (by norm_num), Real.rpow_neg (x := (K : ℝ)) hKpos.le,
        Real.rpow_neg (x := (2 : ℝ)) (by norm_num)]
      have h2p' : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos (by norm_num) p
      have hKpp : (0 : ℝ) < (K : ℝ) ^ p := Real.rpow_pos_of_pos hKpos p
      field_simp
    have hcastN : ((2 ^ j * (K₀ + 1) : ℕ) : ℝ) = (N : ℝ) := by rw [hN, hm₀]
    rw [hcastN] at hmain
    calc a K ≤ B * (N : ℝ) ^ (-p) := hmain
      _ ≤ B * (2 ^ p * (K : ℝ) ^ (-p)) := by
          rw [← hhalf]; exact mul_le_mul_of_nonneg_left hNp hBnn
      _ = 2 ^ p * B * (K : ℝ) ^ (-p) := by ring

/-- **Self-improvement**, window maximum as `Finset.sup'` (the octave inequality's output form). -/
theorem selfImprove_sup (a : ℕ → ℝ) (A₀ c C p : ℝ) (K₀ : ℕ)
    (ha0 : ∀ K, 0 ≤ a K) (ha : ∀ K, a K ≤ A₀) (hc : 0 ≤ c) (hc2 : c * 2 ^ p < 1)
    (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hrec : ∀ K, K₀ ≤ K →
      a K ≤ c * (Finset.Icc (K / 2) (K + 2)).sup' (Finset.nonempty_Icc.2 (by omega)) a +
        C * (K : ℝ) ^ (-p)) :
    ∀ K : ℕ, 1 ≤ K →
      a K ≤ (2 ^ p * max (A₀ * ((K₀ + 1 : ℕ) : ℝ) ^ p) (C / (1 - c * 2 ^ p))) *
        (K : ℝ) ^ (-p) := by
  refine selfImprove_bound a A₀ c C p K₀ ha0 ha hc2 hC hp ?_
  intro K hK M hM
  have hsup : (Finset.Icc (K / 2) (K + 2)).sup' (Finset.nonempty_Icc.2 (by omega)) a ≤ M :=
    Finset.sup'_le _ _ hM
  have := hrec K hK
  have := mul_le_mul_of_nonneg_left hsup hc
  linarith

/-- **Choice of `J`**: for `0 < η < 1`, `C₃ ≥ 0`, any real `q` and any `c* > 0` there is `J ≥ 1` with
`C₃ (1+J)^q η^J ≤ c*`. -/
theorem exists_J_small (η C₃ q cstar : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hC₃ : 0 ≤ C₃)
    (hcs : 0 < cstar) :
    ∃ J : ℕ, 1 ≤ J ∧ C₃ * (1 + (J : ℝ)) ^ q * η ^ J ≤ cstar := by
  set k : ℕ := ⌈q⌉₊ with hk
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k hη0.le hη1).const_mul (2 ^ k * C₃)
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (ge_mem_nhds hcs))
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  set J := max N 1 with hJ
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast le_max_right N 1
  have h1 : (1 + (J : ℝ)) ^ q ≤ (1 + (J : ℝ)) ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil q)
  rw [Real.rpow_natCast] at h1
  have h2 : (1 + (J : ℝ)) ^ k ≤ (2 * (J : ℝ)) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  have hηJ : 0 ≤ η ^ J := pow_nonneg hη0.le J
  have hfin := hN J (le_max_left _ _)
  calc C₃ * (1 + (J : ℝ)) ^ q * η ^ J ≤ C₃ * (2 * (J : ℝ)) ^ k * η ^ J := by
        apply mul_le_mul_of_nonneg_right _ hηJ
        exact mul_le_mul_of_nonneg_left (h1.trans h2) hC₃
    _ = 2 ^ k * C₃ * ((J : ℝ) ^ k * η ^ J) := by rw [mul_pow]; ring
    _ ≤ cstar := hfin

/-- **Combined self-improvement** in the octave-inequality shape: if for every `J ≥ 1` there are
`K₀ J`, `C J ≥ 0` with `a K ≤ C₃ (1+J)^(2+2p) η^J · max_{Icc (K/2) (K+2)} a + C J · K^(-p)` for
`K ≥ K₀ J`, then `a K = O(K^(-p))` on `K ≥ 1`. -/
theorem selfImprove_octave (a : ℕ → ℝ) (A₀ η C₃ p : ℝ)
    (ha0 : ∀ K, 0 ≤ a K) (ha : ∀ K, a K ≤ A₀) (hη0 : 0 < η) (hη1 : η < 1) (hC₃ : 0 ≤ C₃)
    (hp : 0 ≤ p)
    (hoct : ∀ J : ℕ, 1 ≤ J → ∃ K₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ K, K₀ ≤ K →
      a K ≤ C₃ * (1 + (J : ℝ)) ^ (2 + 2 * p) * η ^ J *
          (Finset.Icc (K / 2) (K + 2)).sup' (Finset.nonempty_Icc.2 (by omega)) a +
        C * (K : ℝ) ^ (-p)) :
    ∃ C' : ℝ, ∀ K : ℕ, 1 ≤ K → a K ≤ C' * (K : ℝ) ^ (-p) := by
  have h2p : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos (by norm_num) p
  obtain ⟨J, hJ1, hJ⟩ := exists_J_small η C₃ (2 + 2 * p) (1 / (2 * 2 ^ p)) hη0 hη1 hC₃
    (by positivity)
  obtain ⟨K₀, C, hC, hrec⟩ := hoct J hJ1
  set c := C₃ * (1 + (J : ℝ)) ^ (2 + 2 * p) * η ^ J with hcdef
  have hc : 0 ≤ c := by
    have : (0 : ℝ) ≤ (1 + (J : ℝ)) ^ (2 + 2 * p) := Real.rpow_nonneg (by positivity) _
    positivity
  have hc2 : c * 2 ^ p < 1 := by
    have h := mul_le_mul_of_nonneg_right hJ h2p.le
    have e : 1 / (2 * 2 ^ p) * 2 ^ p = (1 / 2 : ℝ) := by field_simp
    rw [e] at h
    linarith
  exact ⟨_, selfImprove_sup a A₀ c C p K₀ ha0 ha hc hc2 hC hp hrec⟩

end HartSelfImprove
