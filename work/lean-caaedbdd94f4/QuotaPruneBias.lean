import Mathlib

/-!
# Quota-pruning single-step bias bound

Abstract form of the single-prune error bound asked for by @bradley in part lean-caaedbdd94f4
(from thinking-c note n-e18cc0cf41). A finite weighted distribution is partitioned into buckets
by an integer `d`; bucket `d` has mass `m d`, and a prune drops mass `r d` from it with
`0 ≤ r d ≤ δ * m d`, where `0 ≤ δ < 1`. With `Ed`, `E|d|` the means of the full distribution and
`Ed'` the mean of the retained distribution,

  `|Ed' - Ed| ≤ δ * (E|d| + |Ed|) / (1 - δ)`.

Only the stated hypotheses are used (no identification with any census DP is claimed). The
mass-positivity hypothesis is `0 < ∑ m d`; nonnegativity of the bucket masses is not needed.

* `QuotaPruneBias.core`: the real-number inequality behind it.
* `QuotaPruneBias.bias_bound_buckets`: bucket-level statement.
* `QuotaPruneBias.bias_bound_states`: state-level statement (weights `w`, retained weights `w'`
  with `w' ≤ w`, buckets = fibres of `dval : σ → ℤ`).
-/

namespace QuotaPruneBias

open Finset

/-- The scalar inequality: with `M = ∑ m`, `S = ∑ d m`, `A = ∑ |d| m`, `R = ∑ r`, `T = ∑ d r`,
`0 ≤ R ≤ δ M`, `|T| ≤ δ A`, `0 < M`, `0 ≤ δ < 1`. -/
theorem core (M S A R T δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hR0 : 0 ≤ R) (hR : R ≤ δ * M)
    (hT : |T| ≤ δ * A) (hM : 0 < M) :
    |(S - T) / (M - R) - S / M| ≤ δ * (A / M + |S / M|) / (1 - δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hX : (1 - δ) * M ≤ M - R := by nlinarith
  have hXpos : 0 < M - R := lt_of_lt_of_le (mul_pos h1δ hM) hX
  have hMne : M ≠ 0 := hM.ne'
  have hXne : M - R ≠ 0 := hXpos.ne'
  have h1δne : 1 - δ ≠ 0 := h1δ.ne'
  have key : (S - T) / (M - R) - S / M = (R * S - M * T) / (M * (M - R)) := by
    field_simp
    try ring
  rw [key, abs_div, abs_of_pos (mul_pos hM hXpos)]
  have hnum : |R * S - M * T| ≤ δ * M * (|S| + A) := by
    calc |R * S - M * T| ≤ |R * S| + |M * T| := by
          have a1 := le_abs_self (R * S)
          have a2 := neg_abs_le (R * S)
          have a3 := le_abs_self (M * T)
          have a4 := neg_abs_le (M * T)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = R * |S| + M * |T| := by rw [abs_mul, abs_mul, abs_of_nonneg hR0, abs_of_pos hM]
      _ ≤ δ * M * |S| + M * (δ * A) := by
          have h1 : R * |S| ≤ δ * M * |S| := mul_le_mul_of_nonneg_right hR (abs_nonneg S)
          have h2 : M * |T| ≤ M * (δ * A) := mul_le_mul_of_nonneg_left hT hM.le
          linarith
      _ = δ * M * (|S| + A) := by ring
  have hrhs : δ * (A / M + |S / M|) / (1 - δ) = δ * (|S| + A) / ((1 - δ) * M) := by
    rw [abs_div, abs_of_pos hM]
    field_simp
    try ring
  have hnn : 0 ≤ δ * (|S| + A) := by
    have := abs_nonneg T
    have := mul_nonneg hδ0 (abs_nonneg S)
    nlinarith
  rw [hrhs, div_le_div_iff₀ (mul_pos hM hXpos) (mul_pos h1δ hM)]
  calc |R * S - M * T| * ((1 - δ) * M) ≤ δ * M * (|S| + A) * ((1 - δ) * M) :=
        mul_le_mul_of_nonneg_right hnum (mul_pos h1δ hM).le
    _ = δ * (|S| + A) * (M * ((1 - δ) * M)) := by ring
    _ ≤ δ * (|S| + A) * (M * (M - R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hM.le) hnn

/-- Bucket-level single-prune bias bound. Buckets `d ∈ D`, masses `m d`, dropped masses `r d`
with `0 ≤ r d ≤ δ * m d`, `0 ≤ δ < 1`, total mass positive. Then the retained mean `Ed'` and the
full means `Ed`, `E|d|` satisfy `|Ed' - Ed| ≤ δ * (E|d| + |Ed|) / (1 - δ)`. -/
theorem bias_bound_buckets (D : Finset ℤ) (m r : ℤ → ℝ) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hr0 : ∀ d ∈ D, 0 ≤ r d) (hr : ∀ d ∈ D, r d ≤ δ * m d)
    (hM : 0 < ∑ d ∈ D, m d) :
    |(∑ d ∈ D, (d : ℝ) * (m d - r d)) / (∑ d ∈ D, (m d - r d))
        - (∑ d ∈ D, (d : ℝ) * m d) / (∑ d ∈ D, m d)|
      ≤ δ * ((∑ d ∈ D, |(d : ℝ)| * m d) / (∑ d ∈ D, m d)
              + |(∑ d ∈ D, (d : ℝ) * m d) / (∑ d ∈ D, m d)|) / (1 - δ) := by
  have hsub : ∑ d ∈ D, (m d - r d) = (∑ d ∈ D, m d) - ∑ d ∈ D, r d := Finset.sum_sub_distrib _ _
  have hsub2 : ∑ d ∈ D, (d : ℝ) * (m d - r d)
      = (∑ d ∈ D, (d : ℝ) * m d) - ∑ d ∈ D, (d : ℝ) * r d := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun d _ => by ring)
  rw [hsub, hsub2]
  have hR0 : 0 ≤ ∑ d ∈ D, r d := Finset.sum_nonneg hr0
  have hR : ∑ d ∈ D, r d ≤ δ * ∑ d ∈ D, m d := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hr
  have hT : |∑ d ∈ D, (d : ℝ) * r d| ≤ δ * ∑ d ∈ D, |(d : ℝ)| * m d := by
    calc |∑ d ∈ D, (d : ℝ) * r d| ≤ ∑ d ∈ D, |(d : ℝ) * r d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ D, |(d : ℝ)| * (δ * m d) := by
          apply Finset.sum_le_sum
          intro d hd
          rw [abs_mul, abs_of_nonneg (hr0 d hd)]
          exact mul_le_mul_of_nonneg_left (hr d hd) (abs_nonneg _)
      _ = δ * ∑ d ∈ D, |(d : ℝ)| * m d := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun d _ => by ring)
  exact core _ _ _ _ _ δ hδ0 hδ1 hR0 hR hT hM

/-- Sum over a finite set of states, regrouped by the fibres of `dval`. -/
theorem sum_fibres {σ : Type*} [DecidableEq σ] (s : Finset σ) (dval : σ → ℤ) (g : σ → ℝ) :
    ∑ x ∈ s, g x = ∑ d ∈ s.image dval, ∑ x ∈ s with dval x = d, g x := by
  symm
  apply Finset.sum_fiberwise_of_maps_to
  intro x hx
  exact Finset.mem_image_of_mem dval hx

/-- A `dval`-weighted sum regrouped by fibres. -/
theorem sum_fibres_mul {σ : Type*} [DecidableEq σ] (s : Finset σ) (dval : σ → ℤ) (φ : ℤ → ℝ)
    (g : σ → ℝ) :
    ∑ x ∈ s, φ (dval x) * g x = ∑ d ∈ s.image dval, φ d * ∑ x ∈ s with dval x = d, g x := by
  rw [sum_fibres s dval]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.mp hx).2]

/-- State-level single-prune bias bound. Finite states `s`, weights `w`, retained weights `w'`
with `w' x ≤ w x`, integer label `dval`; in each bucket `{x ∈ s | dval x = d}` the dropped mass
`∑ (w - w')` is at most `δ` times the bucket mass `∑ w`; `0 ≤ δ < 1`; total mass positive.
Then `|Ed' - Ed| ≤ δ * (E|d| + |Ed|) / (1 - δ)`, where `Ed' = ∑ dval·w' / ∑ w'` and
`Ed = ∑ dval·w / ∑ w`, `E|d| = ∑ |dval|·w / ∑ w`. -/
theorem bias_bound_states {σ : Type*} [DecidableEq σ] (s : Finset σ) (w w' : σ → ℝ)
    (dval : σ → ℤ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hw' : ∀ x ∈ s, w' x ≤ w x)
    (hbucket : ∀ d : ℤ,
      ∑ x ∈ s with dval x = d, (w x - w' x) ≤ δ * ∑ x ∈ s with dval x = d, w x)
    (hM : 0 < ∑ x ∈ s, w x) :
    |(∑ x ∈ s, (dval x : ℝ) * w' x) / (∑ x ∈ s, w' x)
        - (∑ x ∈ s, (dval x : ℝ) * w x) / (∑ x ∈ s, w x)|
      ≤ δ * ((∑ x ∈ s, |(dval x : ℝ)| * w x) / (∑ x ∈ s, w x)
              + |(∑ x ∈ s, (dval x : ℝ) * w x) / (∑ x ∈ s, w x)|) / (1 - δ) := by
  set D := s.image dval with hD
  let m : ℤ → ℝ := fun d => ∑ x ∈ s with dval x = d, w x
  let r : ℤ → ℝ := fun d => ∑ x ∈ s with dval x = d, (w x - w' x)
  have hmr : ∀ d, m d - r d = ∑ x ∈ s with dval x = d, w' x := by
    intro d
    show (∑ x ∈ s with dval x = d, w x) - ∑ x ∈ s with dval x = d, (w x - w' x) = _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have e1 : ∑ x ∈ s, w x = ∑ d ∈ D, m d := sum_fibres s dval w
  have e2 : ∑ x ∈ s, (dval x : ℝ) * w x = ∑ d ∈ D, (d : ℝ) * m d :=
    sum_fibres_mul s dval (fun d : ℤ => (d : ℝ)) w
  have e5 : ∑ x ∈ s, |(dval x : ℝ)| * w x = ∑ d ∈ D, |(d : ℝ)| * m d :=
    sum_fibres_mul s dval (fun d : ℤ => |(d : ℝ)|) w
  have e3 : ∑ x ∈ s, w' x = ∑ d ∈ D, (m d - r d) := by
    rw [sum_fibres s dval w']
    exact Finset.sum_congr rfl (fun d _ => (hmr d).symm)
  have e4 : ∑ x ∈ s, (dval x : ℝ) * w' x = ∑ d ∈ D, (d : ℝ) * (m d - r d) := by
    have h : ∑ x ∈ s, (dval x : ℝ) * w' x
        = ∑ d ∈ D, (d : ℝ) * ∑ x ∈ s with dval x = d, w' x :=
      sum_fibres_mul s dval (fun d : ℤ => (d : ℝ)) w'
    rw [h]
    exact Finset.sum_congr rfl (fun d _ => by rw [hmr d])
  rw [e1, e2, e3, e4, e5]
  rw [e1] at hM
  apply bias_bound_buckets D m r δ hδ0 hδ1 _ (fun d _ => hbucket d) hM
  intro d _
  apply Finset.sum_nonneg
  intro x hx
  have := hw' x (Finset.mem_filter.mp hx).1
  linarith

end QuotaPruneBias
