import Collatz.Community.Ledger.TriplingPostCenterLeadingConstant

/-!
# Post-center merger: the convolution step of §1 (dominated convergence)

Companion to `TriplingPostCenterLeadingConstant` (findings n-f21ca99aa2 §1, Lean part
lean-2465716bcadf). The note decomposes the mismatch-time survival as the initial
first-passage survival plus the convolution of `p_j = Pr(j < τ, d_j = 0)` with the survival
of one positive excursion, and passes to partial sums by dominated convergence. This file
proves that deterministic step:

* `conv_partial`: `∑_{m<M} ∑_{j≤m} p_j g_{m-j} = ∑_{j<M} p_j G(M-j)`, `G(L) = ∑_{i<L} g_i`.
* `partial_sums_of_convolution`: if `s_m = f_m + ∑_{j≤m} p_j g_{m-j}`, `F(M)/√M → a`,
  `G(L)/√L → b`, `p ≥ 0` summable and `|G(L)| ≤ C√L`, then
  `(∑_{m<M} s_m)/√M → a + (∑ p) b` (Tannery / dominated convergence).
* `embedded_constant_of_reflection`: with the reflection asymptotics `F(M)/√M → 2·4·κ`
  (first passage from 4) and `G(L)/√L → 2κ` (one excursion from 1), `κ = √(2/π)`,
  `∑ p = E N` and `A = 4 + E N`, an antitone nonnegative survival satisfies
  `√m Pr(τ>m) → √(2/π) A`.

The remaining inputs are the classical simple-random-walk reflection asymptotics and the
decomposition itself (the strong Markov property of the note's walk); they are explicit
hypotheses.
-/

namespace CollatzConjecture.TriplingPostCenterConvolution

open Filter Topology Finset
open CollatzConjecture.TriplingPostCenterLeadingConstant

theorem conv_partial (p g : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ range M, ∑ j ∈ range (m + 1), p j * g (m - j) =
      ∑ j ∈ range M, p j * ∑ i ∈ range (M - j), g i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j => p j * ∑ i ∈ range (M + 1 - j), g i)]
    have h : ∀ j ∈ range M, p j * ∑ i ∈ range (M + 1 - j), g i =
        p j * ∑ i ∈ range (M - j), g i + p j * g (M - j) := by
      intro j hj
      rw [mem_range] at hj
      rw [show M + 1 - j = (M - j) + 1 by omega, sum_range_succ, mul_add]
    rw [sum_congr rfl h, sum_add_distrib, sum_range_succ (fun j => p j * g (M - j))]
    simp only [Nat.sub_self, Nat.add_sub_cancel_left, sum_range_one]
    ring

theorem tendsto_cast_sub_div (j : ℕ) :
    Tendsto (fun M : ℕ => ((M - j : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun M : ℕ => (1 : ℝ) - (j : ℝ) / (M : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (j + 1)] with M hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [Nat.cast_sub (by omega : j ≤ M)]
  field_simp

theorem partial_sums_of_convolution {f p g s : ℕ → ℝ} {a b : ℝ}
    (hs : ∀ m, s m = f m + ∑ j ∈ range (m + 1), p j * g (m - j))
    (hf : Tendsto (fun M : ℕ => (∑ j ∈ range M, f j) / √(M : ℝ)) atTop (𝓝 a))
    (hg : Tendsto (fun L : ℕ => (∑ i ∈ range L, g i) / √(L : ℝ)) atTop (𝓝 b))
    (hp0 : ∀ j, 0 ≤ p j) (hp : Summable p)
    {C : ℝ} (hC : ∀ L : ℕ, |∑ i ∈ range L, g i| ≤ C * √(L : ℝ)) :
    Tendsto (fun M : ℕ => (∑ m ∈ range M, s m) / √(M : ℝ)) atTop
      (𝓝 (a + (∑' j, p j) * b)) := by
  have hC0 : 0 ≤ C := by
    have h1 := hC 1
    simp only [Nat.cast_one, Real.sqrt_one, mul_one] at h1
    exact (abs_nonneg _).trans h1
  -- the convolution part, as a tsum
  let h : ℕ → ℕ → ℝ := fun M j =>
    if j < M then p j * ((∑ i ∈ range (M - j), g i) / √(M : ℝ)) else 0
  have hpt : ∀ j, Tendsto (fun M => h M j) atTop (𝓝 (p j * b)) := by
    intro j
    have hsub : Tendsto (fun M : ℕ => M - j) atTop atTop := tendsto_sub_atTop_nat j
    have h1 : Tendsto (fun M : ℕ => (∑ i ∈ range (M - j), g i) / √((M - j : ℕ) : ℝ) *
        √(((M - j : ℕ) : ℝ) / (M : ℝ))) atTop (𝓝 (b * √1)) :=
      (hg.comp hsub).mul ((Real.continuous_sqrt.tendsto 1).comp (tendsto_cast_sub_div j))
    rw [Real.sqrt_one, mul_one] at h1
    have h2 := h1.const_mul (p j)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with M hM
    have hlt : j < M := by omega
    have hx : (0 : ℝ) < ((M - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - j by omega)
    have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    simp only [h, if_pos hlt, Function.comp]
    congr 1
    rw [Real.sqrt_div hx.le]
    have hsx : 0 < √((M - j : ℕ) : ℝ) := Real.sqrt_pos.2 hx
    have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM
    field_simp
  have hbound : ∀ M j, ‖h M j‖ ≤ p j * C := by
    intro M j
    by_cases hj : j < M
    · simp only [h, if_pos hj, Real.norm_eq_abs, abs_mul, abs_div]
      rw [abs_of_nonneg (hp0 j)]
      apply mul_le_mul_of_nonneg_left _ (hp0 j)
      have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM
      rw [abs_of_pos hsM, div_le_iff₀ hsM]
      calc |∑ i ∈ range (M - j), g i| ≤ C * √((M - j : ℕ) : ℝ) := hC _
        _ ≤ C * √(M : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hC0
          exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le M j)
    · simp only [h, if_neg hj, norm_zero]
      exact mul_nonneg (hp0 j) hC0
  have htan : Tendsto (fun M => ∑' j, h M j) atTop (𝓝 (∑' j, p j * b)) :=
    tendsto_tsum_of_dominated_convergence (hp.mul_right C) hpt
      (Eventually.of_forall fun M j => hbound M j)
  rw [tsum_mul_right] at htan
  have hsum : ∀ M, (∑ m ∈ range M, s m) / √(M : ℝ) =
      (∑ j ∈ range M, f j) / √(M : ℝ) + ∑' j, h M j := by
    intro M
    have e1 : ∑' j, h M j = ∑ j ∈ range M, h M j := by
      apply tsum_eq_sum
      intro j hj
      simp only [mem_range] at hj
      simp only [h, if_neg hj]
    have e2 : ∑ j ∈ range M, h M j =
        (∑ j ∈ range M, p j * ∑ i ∈ range (M - j), g i) / √(M : ℝ) := by
      rw [sum_div]
      apply sum_congr rfl
      intro j hj
      simp only [mem_range] at hj
      simp only [h, if_pos hj]
      ring
    rw [e1, e2, ← conv_partial, ← add_div, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun m _ => hs m
  simp only [hsum]
  exact hf.add htan

/-- **§1 from the reflection asymptotics.** `κ = √(2/π)`; `f` is the first-passage survival
from 4, `g` the survival of one positive excursion from 1, `p_j = Pr(j < τ, d_j = 0)` with
`∑ p = E N`, and `A = 4 + E N`. -/
theorem embedded_constant_of_reflection {f p g s : ℕ → ℝ} {EN : ℝ}
    (hs : ∀ m, s m = f m + ∑ j ∈ range (m + 1), p j * g (m - j))
    (hmono : Antitone s) (hs0 : ∀ m, 0 ≤ s m)
    (hf : Tendsto (fun M : ℕ => (∑ j ∈ range M, f j) / √(M : ℝ)) atTop
      (𝓝 (2 * 4 * √(2 / Real.pi))))
    (hg : Tendsto (fun L : ℕ => (∑ i ∈ range L, g i) / √(L : ℝ)) atTop
      (𝓝 (2 * √(2 / Real.pi))))
    (hp0 : ∀ j, 0 ≤ p j) (hp : HasSum p EN)
    {C : ℝ} (hC : ∀ L : ℕ, |∑ i ∈ range L, g i| ≤ C * √(L : ℝ)) :
    Tendsto (fun m : ℕ => √(m : ℝ) * s m) atTop (𝓝 (√(2 / Real.pi) * (4 + EN))) := by
  have h := partial_sums_of_convolution hs hf hg hp0 hp.summable hC
  rw [hp.tsum_eq] at h
  have e : 2 * 4 * √(2 / Real.pi) + EN * (2 * √(2 / Real.pi)) =
      2 * (√(2 / Real.pi) * (4 + EN)) := by ring
  rw [e] at h
  exact tendsto_sqrt_mul_of_partial_sums hmono hs0 h

end CollatzConjecture.TriplingPostCenterConvolution
