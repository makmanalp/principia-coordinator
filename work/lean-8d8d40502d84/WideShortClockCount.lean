import Mathlib

/-!
# Counting core of the short-clock bound on the wide paid progression

Analytic part of the short-clock section of n-d6da3a4496 (@uimspeedrun), audited in
n-054f069080. A prefix word of length `e` with `b` odd inputs is a subset `S` of `Fin e`
(`b = S.card`). With `X = 10000 z`, the growth constraint `3^b / 2^e ≥ X` lets the
congruence fraction `6 / 3^b` be bounded by the `3/2` power of the ratio, giving

  `∑_{eligible words} 3^{-b} ≤ X^{-3/2} ρ^e`,  `ρ = (1+√3)/(2√2) < 1`.

Summing in `e` (geometric) and over any finite set of positive starts `z` for each of
the two centers (`∑ z^{-3/2} ≤ 3`) gives an explicit total below `1/100`.
The Collatz-specific steps (congruence pullback, phase stride, correction bound,
physical multiplicities) are NOT formalized here.
-/

namespace WideShortClockCount

open Finset

/-- The geometric ratio `(1+√3)/(2√2)`. -/
noncomputable def ρ : ℝ := (1 + Real.sqrt 3) / (2 * Real.sqrt 2)

/-- The weight `z^{-3/2}`. -/
noncomputable def w (z : ℕ) : ℝ := ((z:ℝ) * Real.sqrt z)⁻¹

/-- Sum of `3^{-b}` over prefix words of length `e` (subsets of odd positions)
satisfying the growth constraint `X * 2^e ≤ 3^b`. -/
noncomputable def eligibleSum (e : ℕ) (X : ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin e)).powerset,
    (if X * 2^e ≤ (3:ℝ)^S.card then ((3:ℝ)^S.card)⁻¹ else 0)

theorem rho_nonneg : 0 ≤ ρ := by
  unfold ρ; positivity

theorem rho_le : ρ ≤ 97/100 := by
  unfold ρ
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have h3 : Real.sqrt 3 ≤ 17321/10000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have h2 : 1414/1000 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  nlinarith

theorem key_bound (b e : ℕ) (X : ℝ) (hX : 0 < X) (h : X * 2^e ≤ (3:ℝ)^b) :
    ((3:ℝ)^b)⁻¹ ≤ (X * Real.sqrt X)⁻¹ * (Real.sqrt 3 ^ b * ((2 * Real.sqrt 2)^e)⁻¹) := by
  have hr0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  have hp0 : 0 < Real.sqrt 3 ^ b := by positivity
  have hq0 : 0 < Real.sqrt 2 ^ e := by positivity
  have hXr : X = Real.sqrt X ^ 2 := (Real.sq_sqrt hX.le).symm
  have h3 : (3:ℝ)^b = (Real.sqrt 3 ^ b)^2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have h2 : (2:ℝ)^e = (Real.sqrt 2 ^ e)^2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have h22 : (2 * Real.sqrt 2)^e = (Real.sqrt 2 ^ e)^3 := by
    rw [mul_pow, h2]; ring
  generalize Real.sqrt X = r at hr0 hXr ⊢
  generalize Real.sqrt 3 ^ b = p at hp0 h3 ⊢
  generalize Real.sqrt 2 ^ e = q at hq0 h2 h22 ⊢
  subst hXr
  rw [h3, h2] at h
  rw [h3, h22]
  have hrq : r * q ≤ p := by
    by_contra hc
    push_neg at hc
    have := mul_self_lt_mul_self hp0.le hc
    nlinarith
  have hcube : (r*q)^3 ≤ p^3 := pow_le_pow_left₀ (by positivity) hrq 3
  have e1 : (r^2 * r)⁻¹ * (p * (q^3)⁻¹) = p / (r*q)^3 := by
    field_simp
  rw [e1, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The eligible-word sum: `∑ 3^{-b} ≤ X^{-3/2} ((1+√3)/(2√2))^e`. -/
theorem eligible_word_sum (e : ℕ) (X : ℝ) (hX : 0 < X) :
    eligibleSum e X ≤ (X * Real.sqrt X)⁻¹ * ρ^e := by
  unfold eligibleSum
  calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin e)).powerset,
        (X * Real.sqrt X)⁻¹ * (Real.sqrt 3 ^ S.card * ((2 * Real.sqrt 2)^e)⁻¹) := by
          apply Finset.sum_le_sum
          intro S _
          split_ifs with h
          · exact key_bound _ _ X hX h
          · positivity
    _ = (X * Real.sqrt X)⁻¹ * ((2 * Real.sqrt 2)^e)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset (Fin e)).powerset, Real.sqrt 3 ^ S.card := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; ring
    _ = (X * Real.sqrt X)⁻¹ * ρ^e := by
          have hs : ∑ S ∈ (Finset.univ : Finset (Fin e)).powerset, Real.sqrt 3 ^ S.card
              = (Real.sqrt 3 + 1)^e := by
            have := Finset.sum_pow_mul_eq_add_pow (Real.sqrt 3) 1 (Finset.univ : Finset (Fin e))
            simpa using this
          rw [hs]; unfold ρ; rw [div_pow, add_comm (Real.sqrt 3) 1]; ring

theorem geom_le (E : ℕ) : ∑ e ∈ Finset.range E, ρ^e ≤ (1 - ρ)⁻¹ := by
  have h1 : 0 < 1 - ρ := by linarith [rho_le]
  have hg := geom_sum_mul ρ E
  have hpow : 0 ≤ ρ^E := pow_nonneg rho_nonneg E
  rw [← one_div, le_div_iff₀ h1]
  nlinarith [hg, hpow]

theorem step_bound (n : ℕ) :
    (((n:ℝ)+2) * Real.sqrt ((n:ℝ)+2))⁻¹
      ≤ 2 / Real.sqrt ((n:ℝ)+1) - 2 / Real.sqrt ((n:ℝ)+2) := by
  have ha := Real.sqrt_pos.2 (show (0:ℝ) < n+1 by positivity)
  have hc := Real.sqrt_pos.2 (show (0:ℝ) < n+2 by positivity)
  have ha2 := Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity)
  have hc2 := Real.sq_sqrt (show (0:ℝ) ≤ n+2 by positivity)
  have hac : Real.sqrt ((n:ℝ)+1) ≤ Real.sqrt ((n:ℝ)+2) := Real.sqrt_le_sqrt (by linarith)
  generalize Real.sqrt ((n:ℝ)+1) = a at ha ha2 hac ⊢
  generalize Real.sqrt ((n:ℝ)+2) = c at hc hc2 hac ⊢
  rw [← hc2]
  have key : (c - a) * (c + a) = 1 := by nlinarith
  have h1 : a * c * (c + a) ≤ 2 * c^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hac (sq_nonneg c),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hac 2) hc.le]
  have h2 : a * c = a * c * ((c - a) * (c + a)) := by rw [key, mul_one]
  rw [inv_eq_one_div, div_sub_div _ _ ha.ne' hc.ne',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hac)]

theorem partial_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1))⁻¹
      ≤ 3 - 2 / Real.sqrt ((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := step_bound n
    push_cast
    have e1 : (n:ℝ) + 1 + 1 = n + 2 := by ring
    rw [e1]
    linarith

/-- `∑_{z ∈ Z} z^{-3/2} ≤ 3` for any finite set of positive integers. -/
theorem sum_w_le (Z : Finset ℕ) (hZ : ∀ z ∈ Z, 1 ≤ z) : ∑ z ∈ Z, w z ≤ 3 := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ Z, z ≤ M :=
    ⟨Z.sup id, fun z hz => Finset.le_sup (f := id) hz⟩
  have h1 : ∑ z ∈ Z, w z ≤ ∑ z ∈ Finset.Ico 1 (M+1), w z := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      rw [Finset.mem_Ico]
      exact ⟨hZ z hz, by have := hM z hz; omega⟩
    · intro i _ _; unfold w; positivity
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel] at h1
  have h2 : ∑ k ∈ Finset.range M, w (1+k) ≤ 3 := by
    cases M with
    | zero => simp
    | succ n =>
      have := partial_sum n
      have hpos : 0 ≤ 2 / Real.sqrt ((n:ℝ)+1) := by positivity
      have e : ∑ k ∈ Finset.range (n+1), w (1+k)
          = ∑ k ∈ Finset.range (n+1), (((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1))⁻¹ := by
        apply Finset.sum_congr rfl
        intro k _
        unfold w
        push_cast
        rw [add_comm (1:ℝ) (k:ℝ)]
      linarith
  linarith

theorem sqrt10000 : Real.sqrt 10000 = 100 := by
  rw [show (10000:ℝ) = 100^2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- For a fixed start `z ≥ 1` and center: summing `6 · (eligible sum)` over all prefix
lengths `e < E` gives at most `6·10000^{-3/2}/(1-ρ) · z^{-3/2}`. -/
theorem prefix_sum_bound (z : ℕ) (hz : 1 ≤ z) (E : ℕ) :
    ∑ e ∈ Finset.range E, 6 * eligibleSum e (10000 * (z:ℝ))
      ≤ 6 * (10000 * Real.sqrt 10000)⁻¹ * (1 - ρ)⁻¹ * w z := by
  have hz' : (0:ℝ) < z := Nat.cast_pos.mpr hz
  have hX : (0:ℝ) < 10000 * z := mul_pos (by norm_num) hz'
  have hI : 0 ≤ (1 - ρ)⁻¹ := by
    have : 0 < 1 - ρ := by linarith [rho_le]
    positivity
  calc ∑ e ∈ Finset.range E, 6 * eligibleSum e (10000 * (z:ℝ))
        ≤ ∑ e ∈ Finset.range E,
            6 * (((10000 * (z:ℝ)) * Real.sqrt (10000 * z))⁻¹ * ρ^e) :=
          Finset.sum_le_sum (fun e _ => by
            have := eligible_word_sum e _ hX; linarith)
    _ = 6 * ((10000 * (z:ℝ)) * Real.sqrt (10000 * z))⁻¹ * ∑ e ∈ Finset.range E, ρ^e := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
    _ ≤ 6 * ((10000 * (z:ℝ)) * Real.sqrt (10000 * z))⁻¹ * (1 - ρ)⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_le E) (by positivity)
    _ = 6 * (10000 * Real.sqrt 10000)⁻¹ * (1 - ρ)⁻¹ * w z := by
          rw [Real.sqrt_mul (by norm_num), sqrt10000]; unfold w; ring

/-- The explicit constant: `6·10000^{-3/2}/(1-ρ)` times the two centers' sums is below `1/100`. -/
theorem short_clock_constant_lt (Z₁ Z₂ : Finset ℕ)
    (h₁ : ∀ z ∈ Z₁, 1 ≤ z) (h₂ : ∀ z ∈ Z₂, 1 ≤ z) :
    6 * (10000 * Real.sqrt 10000)⁻¹ * (1 - ρ)⁻¹ * (∑ z ∈ Z₁, w z + ∑ z ∈ Z₂, w z) < 1/100 := by
  have s1 := sum_w_le Z₁ h₁
  have s2 := sum_w_le Z₂ h₂
  have n1 : 0 ≤ ∑ z ∈ Z₁, w z := Finset.sum_nonneg (fun z _ => by unfold w; positivity)
  have n2 : 0 ≤ ∑ z ∈ Z₂, w z := Finset.sum_nonneg (fun z _ => by unfold w; positivity)
  have h1 : 0 < 1 - ρ := by linarith [rho_le]
  have hI : (1 - ρ)⁻¹ ≤ 100/3 := by
    rw [inv_le_comm₀ h1 (by norm_num)]
    have := rho_le
    norm_num
    linarith
  have hI0 : 0 ≤ (1 - ρ)⁻¹ := by positivity
  rw [sqrt10000]
  generalize (1 - ρ)⁻¹ = I at hI hI0 ⊢
  generalize ∑ z ∈ Z₁, w z = A at s1 n1 ⊢
  generalize ∑ z ∈ Z₂, w z = B at s2 n2 ⊢
  have : I * (A + B) ≤ 100/3 * 6 :=
    mul_le_mul hI (by linarith) (by linarith) (by norm_num)
  norm_num
  nlinarith

/-- Uniform short-clock total: over both centers, any finite sets of positive reference
starts, and all prefix lengths `e < E`, the summed congruence fractions stay below `1/100`. -/
theorem short_clock_total_lt (Z₁ Z₂ : Finset ℕ)
    (h₁ : ∀ z ∈ Z₁, 1 ≤ z) (h₂ : ∀ z ∈ Z₂, 1 ≤ z) (E : ℕ) :
    ∑ z ∈ Z₁, ∑ e ∈ Finset.range E, 6 * eligibleSum e (10000 * (z:ℝ))
      + ∑ z ∈ Z₂, ∑ e ∈ Finset.range E, 6 * eligibleSum e (10000 * (z:ℝ)) < 1/100 := by
  have a1 := Finset.sum_le_sum (fun z hz => prefix_sum_bound z (h₁ z hz) E)
  have a2 := Finset.sum_le_sum (fun z hz => prefix_sum_bound z (h₂ z hz) E)
  rw [← Finset.mul_sum] at a1 a2
  have := short_clock_constant_lt Z₁ Z₂ h₁ h₂
  rw [mul_add] at this
  linarith

end WideShortClockCount
