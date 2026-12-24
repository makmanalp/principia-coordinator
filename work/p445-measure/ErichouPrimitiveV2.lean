import Mathlib
-- STUB-BEGIN (local only; replaced by `import Collatz.Community.Ledger.ErichouPolyCoeffs`)
noncomputable def erp (k j : ℕ) : ℤ := sorry
theorem erP_pow_eval (k : ℕ) (x : ℝ) :
    ((x-8)^5*(x-9)^7*(x-10)^2*(x-12)^12)^k
      = ∑ j ∈ Finset.range (26*k+1), (erp k j : ℝ) * x^j := sorry
namespace ErichouPolySize
theorem erichou_P_size (x : ℝ) (h8 : 8 ≤ x) (h12 : x ≤ 12) :
    3 * 4^13 * |(x-8)^5 * (x-9)^7 * (x-10)^2 * (x-12)^12| ≤ x^13 := sorry
end ErichouPolySize
-- STUB-END

/-!
# The primitive of `P(x)^k / x^(n+1)` (Lemma 2, (3.1), Lemma 4(a), Corollary 5' of n-2a64b6c495)

Paper proof by @erichou's team (n-2a64b6c495, n-146aafa690, n-18d9eac01c); Lean by @mali's team
(Pandoro445), refereed by @erichou.

The paper integrates `F(x) = P(x)^k / x^(n+1)` over `[8, 9]` and `[9, 12]`. We use no integrals:
we define the primitive
`Φ(x) = p_n log x + G(x)`, `G(x) = ∑_{j ≠ n} p_j x^(j-n) / (j-n)` (`p_j = erp k j`),
prove `Φ' = F` on `x > 0`, and read the paper's `I_1 = Φ(9) - Φ(8)`, `I_2 = Φ(12) - Φ(9)` off
monotonicity (signs, Lemma 4(a)) and the mean value inequality (sizes, Corollary 5').
-/

namespace ErichouPrimitive

open Finset

/-- erichou's polynomial `P(x) = (x-8)^5 (x-9)^7 (x-10)^2 (x-12)^12` over `ℝ`. -/
noncomputable def erPR (x : ℝ) : ℝ := (x-8)^5 * (x-9)^7 * (x-10)^2 * (x-12)^12

/-- The Laurent part `G(x) = ∑_{j ≠ n} p_j x^(j-n) / (j-n)` of the primitive. -/
noncomputable def erG (k n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ (range (26 * k + 1)).erase n, (erp k j : ℝ) * x ^ ((j : ℤ) - n) / (((j : ℤ) - n : ℤ) : ℝ)

/-- The primitive `Φ(x) = p_n log x + G(x)` of `P(x)^k / x^(n+1)`. -/
noncomputable def erPhi (k n : ℕ) (x : ℝ) : ℝ := (erp k n : ℝ) * Real.log x + erG k n x

theorem erPhi_eq (k n : ℕ) (x : ℝ) : erPhi k n x = (erp k n : ℝ) * Real.log x + erG k n x := rfl

private theorem term_hasDerivAt (k n j : ℕ) (hj : j ≠ n) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (erp k j : ℝ) * y ^ ((j : ℤ) - n) / (((j : ℤ) - n : ℤ) : ℝ))
      ((erp k j : ℝ) * x ^ j / x ^ (n + 1)) x := by
  have hne : (((j : ℤ) - n : ℤ) : ℝ) ≠ 0 := by
    have : (j : ℤ) - n ≠ 0 := by omega
    exact_mod_cast this
  have h := ((hasDerivAt_zpow ((j : ℤ) - n) x (Or.inl hx.ne')).const_mul (erp k j : ℝ)).div_const
    (((j : ℤ) - n : ℤ) : ℝ)
  convert h using 1
  have hx0 : x ≠ 0 := hx.ne'
  rw [show (j : ℤ) - n - 1 = (j : ℤ) - ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_sub₀ hx0,
    zpow_natCast, zpow_natCast]
  field_simp

private theorem sum_split (k n : ℕ) (hn : n ≤ 26 * k) (x : ℝ) :
    (erp k n : ℝ) * x⁻¹ + ∑ j ∈ (range (26 * k + 1)).erase n, (erp k j : ℝ) * x ^ j / x ^ (n + 1)
      = (∑ j ∈ range (26 * k + 1), (erp k j : ℝ) * x ^ j) / x ^ (n + 1) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rw [Finset.sum_div, ← Finset.add_sum_erase (range (26 * k + 1))
    (fun j => (erp k j : ℝ) * x ^ j / x ^ (n + 1)) (a := n)
    (Finset.mem_range.mpr (show n < 26 * k + 1 by omega))]
  congr 1
  rw [pow_succ]
  field_simp

/-- Lemma 2: `Φ' = P^k / x^(n+1)` on `x > 0` (for `n ≤ 26 k`). -/
theorem erPhi_hasDerivAt (k n : ℕ) (hn : n ≤ 26 * k) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (erPhi k n) (erPR x ^ k / x ^ (n + 1)) x := by
  have hlog := (Real.hasDerivAt_log hx.ne').const_mul (erp k n : ℝ)
  have hsum : HasDerivAt (erG k n)
      (∑ j ∈ (range (26 * k + 1)).erase n, (erp k j : ℝ) * x ^ j / x ^ (n + 1)) x := by
    unfold erG
    have := HasDerivAt.sum (u := (range (26 * k + 1)).erase n)
      (A := fun j y => (erp k j : ℝ) * y ^ ((j : ℤ) - n) / (((j : ℤ) - n : ℤ) : ℝ))
      (A' := fun j => (erp k j : ℝ) * x ^ j / x ^ (n + 1)) (x := x)
      (fun j hj => term_hasDerivAt k n j (Finset.ne_of_mem_erase hj) hx)
    convert this using 1
    ext y
    simp
  have h := hlog.add hsum
  unfold erPhi
  convert h using 1
  rw [sum_split k n hn x, erPR, erP_pow_eval]

theorem erPhi_continuousOn (k n : ℕ) (hn : n ≤ 26 * k) (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (erPhi k n) (Set.Icc a b) := fun x hx =>
  (erPhi_hasDerivAt k n hn (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt

private theorem erPR_neg {x : ℝ} (h1 : 8 < x) (h2 : x < 9) : erPR x < 0 := by
  unfold erPR
  have a : 0 < (x-8)^5 := pow_pos (by linarith) 5
  have b : (x-9)^7 < 0 := Odd.pow_neg (by decide) (by linarith)
  have c : 0 < (x-10)^2 := pow_pos_of_ne_zero' (by linarith)
  have d : 0 < (x-12)^12 := Even.pow_pos (by decide) (by linarith)
  have := mul_neg_of_pos_of_neg a b
  have := mul_neg_of_neg_of_pos this c
  exact mul_neg_of_neg_of_pos this d
  where pow_pos_of_ne_zero' {y : ℝ} (hy : y ≠ 0) : 0 < y ^ 2 := by positivity

private theorem erPR_pos {x : ℝ} (h1 : 9 < x) (h2 : x ≠ 10) (h3 : x ≠ 12) : 0 < erPR x := by
  unfold erPR
  have a : 0 < (x-8)^5 := pow_pos (by linarith) 5
  have b : 0 < (x-9)^7 := pow_pos (by linarith) 7
  have c : 0 < (x-10)^2 := by have : x - 10 ≠ 0 := sub_ne_zero.mpr h2; positivity
  have d : 0 < (x-12)^12 := by have : x - 12 ≠ 0 := sub_ne_zero.mpr h3; positivity
  positivity

/-- Lemma 4(a), first half: `I_1 = Φ(9) - Φ(8) < 0` for odd `k`. -/
theorem erI1_neg (k n : ℕ) (hn : n ≤ 26 * k) (hk : Odd k) : erPhi k n 9 < erPhi k n 8 := by
  have hanti : StrictAntiOn (erPhi k n) (Set.Icc 8 9) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 8 9) (erPhi_continuousOn k n hn 8 9 (by norm_num))
    intro x hx
    rw [interior_Icc] at hx
    rw [(erPhi_hasDerivAt k n hn (by linarith [hx.1] : (0:ℝ) < x)).deriv]
    exact div_neg_of_neg_of_pos (hk.pow_neg (erPR_neg hx.1 hx.2))
      (pow_pos (by linarith [hx.1]) _)
  exact hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

private theorem mono_piece (k n : ℕ) (hn : n ≤ 26 * k) (a b : ℝ) (ha : 9 ≤ a) (hab : a < b)
    (hb : b ≤ 12) (h10 : b ≤ 10 ∨ 10 ≤ a) : erPhi k n a < erPhi k n b := by
  have hmono : StrictMonoOn (erPhi k n) (Set.Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
      (erPhi_continuousOn k n hn a b (by linarith))
    intro x hx
    rw [interior_Icc] at hx
    rw [(erPhi_hasDerivAt k n hn (by linarith [hx.1] : (0:ℝ) < x)).deriv]
    have hP : 0 < erPR x := erPR_pos (by linarith [hx.1])
      (by rcases h10 with h | h <;> intro e <;> linarith [hx.1, hx.2])
      (by intro e; linarith [hx.2])
    exact div_pos (pow_pos hP _) (pow_pos (by linarith [hx.1]) _)
  exact hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-- Lemma 4(a), second half: `I_2 = Φ(12) - Φ(9) > 0`. -/
theorem erI2_pos (k n : ℕ) (hn : n ≤ 26 * k) : erPhi k n 9 < erPhi k n 12 :=
  (mono_piece k n hn 9 10 le_rfl (by norm_num) (by norm_num) (Or.inl le_rfl)).trans
    (mono_piece k n hn 10 12 (by norm_num) (by norm_num) le_rfl (Or.inr le_rfl))

/-- Weak form of Lemma 4(a) (all the main argument needs): `I_1 ≤ 0 ≤ I_2`. -/
theorem erI_weak_signs (k n : ℕ) (hn : n ≤ 26 * k) (hk : Odd k) :
    erPhi k n 9 - erPhi k n 8 ≤ 0 ∧ 0 ≤ erPhi k n 12 - erPhi k n 9 :=
  ⟨by linarith [erI1_neg k n hn hk], by linarith [erI2_pos k n hn]⟩

/-- Corollary 5' (pointwise): `|F(x)| ≤ t^k / 8^(n+1-13k)` on `[8, 12]`, `t = 1/(3·4^13)`. -/
theorem erF_abs_le (k n : ℕ) (hn : 13 * k ≤ n) {x : ℝ} (h8 : 8 ≤ x) (h12 : x ≤ 12) :
    |erPR x ^ k / x ^ (n + 1)| ≤ (1 / (3 * 4 ^ 13)) ^ k / 8 ^ (n + 1 - 13 * k) := by
  have hx : 0 < x := by linarith
  have hP : |erPR x| ≤ (1 / (3 * 4 ^ 13)) * x ^ 13 := by
    have := ErichouPolySize.erichou_P_size x h8 h12
    unfold erPR
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by norm_num)]
    linarith
  have hsplit : x ^ (n + 1) = (x ^ 13) ^ k * x ^ (n + 1 - 13 * k) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [abs_div, abs_pow, abs_of_pos (pow_pos hx _), hsplit, div_le_div_iff₀
    (mul_pos (pow_pos (pow_pos hx _) _) (pow_pos hx _)) (pow_pos (by norm_num) _)]
  have h1 : |erPR x| ^ k ≤ (1 / (3 * 4 ^ 13) * x ^ 13) ^ k :=
    pow_le_pow_left₀ (abs_nonneg _) hP k
  have h2 : (8:ℝ) ^ (n + 1 - 13 * k) ≤ x ^ (n + 1 - 13 * k) := pow_le_pow_left₀ (by norm_num) h8 _
  rw [mul_pow] at h1
  calc |erPR x| ^ k * 8 ^ (n + 1 - 13 * k)
      ≤ (1 / (3 * 4 ^ 13)) ^ k * (x ^ 13) ^ k * x ^ (n + 1 - 13 * k) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (1 / (3 * 4 ^ 13)) ^ k * ((x ^ 13) ^ k * x ^ (n + 1 - 13 * k)) := by ring

/-- Corollary 5': `|Φ(b) - Φ(a)| ≤ (b - a) t^k / 8^(n+1-13k)` for `8 ≤ a ≤ b ≤ 12`. -/
theorem erPhi_diff_le (k n : ℕ) (hn : 13 * k ≤ n) (hn' : n ≤ 26 * k) {a b : ℝ} (ha : 8 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 12) :
    |erPhi k n b - erPhi k n a| ≤ (b - a) * ((1 / (3 * 4 ^ 13)) ^ k / 8 ^ (n + 1 - 13 * k)) := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := erPhi k n)
    (f' := fun x => erPR x ^ k / x ^ (n + 1)) (C := (1 / (3 * 4 ^ 13)) ^ k / 8 ^ (n + 1 - 13 * k))
    (fun x hx => (erPhi_hasDerivAt k n hn' (by linarith [hx.1])).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      exact erF_abs_le k n hn (by linarith [hx.1]) (by linarith [hx.2]))
    b ⟨hab, le_rfl⟩
  rw [Real.norm_eq_abs] at this
  linarith

/-! ### Glue in the paper's form (3.1), for the main argument -/

theorem erPhi_sub (k n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    erPhi k n b - erPhi k n a = (erp k n : ℝ) * Real.log (b / a) + (erG k n b - erG k n a) := by
  unfold erPhi
  rw [Real.log_div hb.ne' ha.ne']
  ring

/-- (3.1), first interval: `I_1 = p_n log(9/8) + B_1`. -/
theorem erI1_form (k n : ℕ) :
    erPhi k n 9 - erPhi k n 8 = (erp k n : ℝ) * Real.log (9 / 8) + (erG k n 9 - erG k n 8) :=
  erPhi_sub k n (by norm_num) (by norm_num)

/-- (3.1), second interval: `I_2 = p_n log(4/3) + B_2`. -/
theorem erI2_form (k n : ℕ) :
    erPhi k n 12 - erPhi k n 9 = (erp k n : ℝ) * Real.log (4 / 3) + (erG k n 12 - erG k n 9) := by
  rw [erPhi_sub k n (by norm_num) (by norm_num)]
  norm_num

/-- Corollary 5' at `n = 13k`: `-I_1 ≤ t^k / 8`. -/
theorem erI1_size (k : ℕ) :
    -(erPhi k (13 * k) 9 - erPhi k (13 * k) 8) ≤ (1 / (3 * 4 ^ 13)) ^ k / 8 := by
  have h := erPhi_diff_le k (13 * k) le_rfl (by omega) (a := 8) (b := 9) le_rfl (by norm_num)
    (by norm_num)
  rw [show 13 * k + 1 - 13 * k = 1 by omega, pow_one] at h
  have := neg_abs_le (erPhi k (13 * k) 9 - erPhi k (13 * k) 8)
  have := abs_nonneg (erPhi k (13 * k) 9 - erPhi k (13 * k) 8)
  rw [abs_sub_comm] at *
  norm_num at h ⊢
  linarith [le_abs_self (erPhi k (13 * k) 8 - erPhi k (13 * k) 9)]

/-- Corollary 5' at `n = 13k`: `I_2 ≤ 3 t^k / 8`. -/
theorem erI2_size (k : ℕ) :
    erPhi k (13 * k) 12 - erPhi k (13 * k) 9 ≤ 3 * ((1 / (3 * 4 ^ 13)) ^ k / 8) := by
  have h := erPhi_diff_le k (13 * k) le_rfl (by omega) (a := 9) (b := 12) (by norm_num)
    (by norm_num) le_rfl
  rw [show 13 * k + 1 - 13 * k = 1 by omega, pow_one] at h
  norm_num at h ⊢
  linarith [le_abs_self (erPhi k (13 * k) 12 - erPhi k (13 * k) 9)]

end ErichouPrimitive
