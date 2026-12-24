import Mathlib
import Collatz.Community.Ledger.TwoLevelNoCycle

/-!
# Two-level cycles: `D_0 Λ ≤ (2/3)(log 2 + 1/K)` (part 29, §1, sharper `D_0` bound)

On the rank vector of a two-level cycle (`Y_{n+K} = 2 Y_n`, `Y_{r+S} = 3 Y_r + F_r`,
`F_r ∈ {1,2}`, `Y_r > 0`), the shifted products give `∏_r (3 Y_r + F_r) = 2^S ∏_r Y_r`
(`prod_id`), hence `Λ = S log 2 - K log 3 ≤ ∑_r F_r / (3 Y_r)` (`lam_le`). Convexity
(`D_0 ≤ D_j`) gives `Y_r ≥ (K + r) D_0`, and `∑_{r<K} 1/(K+r) ≤ log 2 + 1/K` (`harm_le`), so
`D_0 Λ ≤ (2/3)(log 2 + 1/K)` (`d0_lam`). This replaces the elementary `K D_0 ≤ Y_0`
(`TwoLevelNoCycle.d0_le`) together with `Y_0 < B ≈ 2K/(3Λ)`, which gives only `D_0 ≲ 0.667/Λ`;
here the constant is `(2/3) log 2 ≈ 0.462`.
-/

namespace CollatzConjecture.TwoLevelD0Harm

open Finset TwoLevelOneSign

theorem pos_all {K : ℕ} (hK : 0 < K) {Y : ℕ → ℤ} (hYd : ∀ n, Y (n + K) = 2 * Y n)
    (hpos : ∀ r < K, 0 < Y r) : ∀ m, 0 < Y m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < K
    · exact hpos m hm
    · have h1 : m = (m - K) + K := by omega
      rw [h1, hYd]
      have := ih (m - K) (by omega)
      linarith

theorem prod_shift {K : ℕ} {Y : ℕ → ℤ} (hYd : ∀ n, Y (n + K) = 2 * Y n)
    (hall : ∀ m, 0 < Y m) (a : ℕ) :
    ∏ m ∈ range K, Y (a + m) = 2 ^ a * ∏ m ∈ range K, Y m := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := prod_range_succ' (fun m => Y (a + m)) K
    have h2 := prod_range_succ (fun m => Y (a + m)) K
    have e : ∏ m ∈ range K, Y (a + (m + 1)) = ∏ m ∈ range K, Y (a + 1 + m) :=
      prod_congr rfl (fun m _ => by congr 1; omega)
    rw [e, add_zero] at h1
    have h3 : (∏ m ∈ range K, Y (a + 1 + m)) * Y a = (2 * ∏ m ∈ range K, Y (a + m)) * Y a := by
      rw [← h1, h2, hYd]; ring
    have h4 := mul_right_cancel₀ (hall a).ne' h3
    rw [h4, ih]; ring

theorem prod_id {K S : ℕ} {Y F : ℕ → ℤ} (hYd : ∀ n, Y (n + K) = 2 * Y n)
    (hall : ∀ m, 0 < Y m) (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) :
    ∏ r ∈ range K, (3 * Y r + F r) = 2 ^ S * ∏ r ∈ range K, Y r := by
  rw [← prod_shift hYd hall S]
  apply prod_congr rfl
  intro r hr
  rw [← hrec r (mem_range.1 hr), add_comm]

theorem lam_le {K S : ℕ} {Y F : ℕ → ℤ}
    (hid : ∏ r ∈ range K, (3 * Y r + F r) = 2 ^ S * ∏ r ∈ range K, Y r)
    (hpos : ∀ r < K, 0 < Y r) (hF0 : ∀ r < K, 0 ≤ F r) :
    (S : ℝ) * Real.log 2 - K * Real.log 3 ≤ ∑ r ∈ range K, (F r : ℝ) / (3 * Y r) := by
  have hidR : ∏ r ∈ range K, ((3 : ℝ) * Y r + F r) = 2 ^ S * ∏ r ∈ range K, (Y r : ℝ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) hid
  have hfac : ∀ r ∈ range K, ((3 : ℝ) * Y r + F r) = (3 * Y r) * (1 + (F r : ℝ) / (3 * Y r)) := by
    intro r hr
    have hy : (0 : ℝ) < Y r := by exact_mod_cast hpos r (mem_range.1 hr)
    have hne : (3 : ℝ) * Y r ≠ 0 := by positivity
    rw [mul_add, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ hne]
  rw [prod_congr rfl hfac, prod_mul_distrib, prod_mul_distrib, prod_const, card_range] at hidR
  have hP : 0 < ∏ r ∈ range K, (Y r : ℝ) :=
    prod_pos (fun r hr => by exact_mod_cast hpos r (mem_range.1 hr))
  set Q := ∏ r ∈ range K, (1 + (F r : ℝ) / (3 * Y r)) with hQdef
  have e : (2 : ℝ) ^ S = 3 ^ K * Q := by
    have : (2 : ℝ) ^ S * ∏ r ∈ range K, (Y r : ℝ) = (3 ^ K * Q) * ∏ r ∈ range K, (Y r : ℝ) := by
      rw [← hidR]; ring
    exact mul_right_cancel₀ hP.ne' this
  have ht : ∀ r ∈ range K, (0 : ℝ) < 1 + (F r : ℝ) / (3 * Y r) := by
    intro r hr
    have : (0 : ℝ) < Y r := by exact_mod_cast hpos r (mem_range.1 hr)
    have : (0 : ℝ) ≤ F r := by exact_mod_cast hF0 r (mem_range.1 hr)
    positivity
  have hQ : Real.log Q = ∑ r ∈ range K, Real.log (1 + (F r : ℝ) / (3 * Y r)) :=
    Real.log_prod (fun r hr => (ht r hr).ne')
  have hQpos : 0 < Q := prod_pos ht
  have hle : ∑ r ∈ range K, Real.log (1 + (F r : ℝ) / (3 * Y r)) ≤
      ∑ r ∈ range K, (F r : ℝ) / (3 * Y r) :=
    sum_le_sum (fun r hr => by linarith [Real.log_le_sub_one_of_pos (ht r hr)])
  have h3 := congrArg Real.log e
  rw [Real.log_mul (by positivity) hQpos.ne', Real.log_pow, Real.log_pow] at h3
  linarith

theorem harm_le {K : ℕ} (hK : 0 < K) :
    ∑ r ∈ range K, (1 : ℝ) / ((K : ℝ) + r) ≤ Real.log 2 + 1 / K := by
  obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K - 1, by omega⟩
  rw [sum_range_succ']
  set c : ℝ := ((M + 1 : ℕ) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hstep : ∀ r ∈ range M, (1 : ℝ) / (c + ((r + 1 : ℕ) : ℝ)) ≤
      Real.log (c + ((r + 1 : ℕ) : ℝ)) - Real.log (c + ((r : ℕ) : ℝ)) := by
    intro r _
    have hb : c + ((r + 1 : ℕ) : ℝ) = (c + (r : ℝ)) + 1 := by push_cast; ring
    rw [hb]
    have ha0 : 0 < c + (r : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos (show 0 < (c + r) / ((c + r) + 1) by positivity)
    rw [Real.log_div ha0.ne' (by positivity)] at h
    have : (c + r) / ((c + r) + 1) - 1 = -(1 / ((c + r) + 1)) := by field_simp; ring
    linarith
  have h1 := sum_le_sum hstep
  rw [sum_range_sub (fun r => Real.log (c + ((r : ℕ) : ℝ)))] at h1
  simp only [Nat.cast_zero, add_zero] at h1 ⊢
  have hM : c + (M : ℝ) ≤ 2 * c := by rw [hc]; push_cast; linarith
  have h4 := Real.log_le_log (by positivity) hM
  rw [Real.log_mul (by norm_num) hc0.ne'] at h4
  linarith

theorem d0_lam {K S : ℕ} (hK : 0 < K) {Y F : ℕ → ℤ} (hYd : ∀ n, Y (n + K) = 2 * Y n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hpos : ∀ r < K, 0 < Y r) (hmono : ∀ j < K, dif Y 0 ≤ dif Y j) (hD : 0 < dif Y 0) :
    (dif Y 0 : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) ≤ 2 / 3 * (Real.log 2 + 1 / K) := by
  have hall := pos_all hK hYd hpos
  have hl := lam_le (prod_id hYd hall hrec) hpos
    (fun r hr => by rcases hF r hr with h | h <;> rw [h] <;> norm_num)
  have hd0 := TwoLevelNoCycle.d0_le hYd hmono
  have hYr : ∀ r < K, ((K : ℤ) + r) * dif Y 0 ≤ Y r := by
    intro r hr
    have hs : ∑ j ∈ range r, dif Y j = Y r - Y 0 := by unfold dif; exact sum_range_sub Y r
    have h3 : ∑ j ∈ range r, dif Y 0 ≤ ∑ j ∈ range r, dif Y j :=
      sum_le_sum (fun j hj => hmono j (by have := mem_range.1 hj; omega))
    rw [sum_const, card_range, nsmul_eq_mul] at h3
    nlinarith
  have hDR : (0 : ℝ) < dif Y 0 := by exact_mod_cast hD
  have hterm : ∀ r ∈ range K, (F r : ℝ) / (3 * Y r) ≤
      2 / (3 * (dif Y 0 : ℝ)) * (1 / ((K : ℝ) + r)) := by
    intro r hr
    have hr' := mem_range.1 hr
    have hy : (0 : ℝ) < Y r := by exact_mod_cast hpos r hr'
    have hyr : ((K : ℝ) + r) * dif Y 0 ≤ Y r := by exact_mod_cast hYr r hr'
    have hf : (F r : ℝ) ≤ 2 := by rcases hF r hr' with h | h <;> rw [h] <;> norm_num
    have hf0 : (0 : ℝ) ≤ F r := by rcases hF r hr' with h | h <;> rw [h] <;> norm_num
    have hKr : (0 : ℝ) < (K : ℝ) + r := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul hf hyr (by positivity) (by norm_num : (0:ℝ) ≤ 2)]
  have hs := sum_le_sum hterm
  rw [← mul_sum] at hs
  have hh := harm_le hK
  have hlam := le_trans hl hs
  calc (dif Y 0 : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3)
      ≤ (dif Y 0 : ℝ) * (2 / (3 * (dif Y 0 : ℝ)) * ∑ r ∈ range K, (1 : ℝ) / ((K : ℝ) + r)) :=
        mul_le_mul_of_nonneg_left hlam hDR.le
    _ = 2 / 3 * ∑ r ∈ range K, (1 : ℝ) / ((K : ℝ) + r) := by
        have : (dif Y 0 : ℝ) * (2 / (3 * dif Y 0)) = 2 / 3 := by
          rw [mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]; ring
        rw [← mul_assoc, this]
    _ ≤ 2 / 3 * (Real.log 2 + 1 / K) := by linarith

end CollatzConjecture.TwoLevelD0Harm
