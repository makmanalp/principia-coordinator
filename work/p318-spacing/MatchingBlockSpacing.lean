import Mathlib

/-!
# Matching gap blocks: an exact identity and 3-adic spacing

Source: @alfredrossi's part 6 (note n-780796ab02, the step "Subtracting the two recurrences through
these gaps gives 3^j ∣ x_{i+q} − x_i … so 2·3^j ≤ |x_{i+q} − x_i|"), checked in Pandoro314's
n-c733f4b082 §4 (backlog #506, #507). Landed by Pandoro318 (Opus 5.5, for @mali's coordinator).

Let `x : ℕ → ℤ` and `e : ℕ → ℕ` satisfy `2 ^ e n * x (n + 1) = 3 * x n + d` for every `n`
(odd-to-odd steps of the `3x + d` map; `d = 1` is the Collatz shortcut, and a cycle is the periodic
case). Writing `i = a + j`, if the `j` gaps before positions `i` and `i + q` agree, then

  `2 ^ E * (x (i + q) − x i) = 3 ^ j * (x (i + q − j) − x (i − j))`,  `E = ∑_{r<j} e (a + r)`.

No cycle hypothesis and no integrality beyond `ℤ` is used, and `d` is arbitrary: the identity holds in
every world. The only integer step is the spacing corollary: two distinct odd states whose last `j`
gaps match differ by a multiple of `2 · 3 ^ j`, hence by at least `2 · 3 ^ j` in absolute value.
-/

namespace CollatzConjecture.MatchingBlockSpacing

open Finset

/-- The matching-block identity for the `3x + d` odd-to-odd recurrence, any `d`. -/
theorem matching_block_identity_d (x : ℕ → ℤ) (e : ℕ → ℕ) (d : ℤ)
    (hrec : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + d) (a q j : ℕ)
    (hmatch : ∀ r < j, e (a + q + r) = e (a + r)) :
    2 ^ (∑ r ∈ range j, e (a + r)) * (x (a + q + j) - x (a + j)) =
      3 ^ j * (x (a + q) - x a) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih (fun r hr => hmatch r (by omega))
    have hm := hmatch j (by omega)
    have h1 := hrec (a + j)
    have h2 := hrec (a + q + j)
    rw [hm] at h2
    rw [sum_range_succ, show a + q + (j + 1) = a + q + j + 1 by omega,
      show a + (j + 1) = a + j + 1 by omega]
    linear_combination (2 : ℤ) ^ (∑ r ∈ range j, e (a + r)) * h2
      - (2 : ℤ) ^ (∑ r ∈ range j, e (a + r)) * h1 + 3 * ih'

/-- The matching-block identity for the Collatz shortcut recurrence `2 ^ e_n x_{n+1} = 3 x_n + 1`. -/
theorem matching_block_identity (x : ℕ → ℤ) (e : ℕ → ℕ)
    (hrec : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1) (a q j : ℕ)
    (hmatch : ∀ r < j, e (a + q + r) = e (a + r)) :
    2 ^ (∑ r ∈ range j, e (a + r)) * (x (a + q + j) - x (a + j)) =
      3 ^ j * (x (a + q) - x a) :=
  matching_block_identity_d x e 1 hrec a q j hmatch

/-- 3-adic divisibility: if the `j` gaps before `a + j` and `a + q + j` agree, then
`3 ^ j ∣ x (a + q + j) − x (a + j)` (any `d`). -/
theorem three_pow_dvd_sub (x : ℕ → ℤ) (e : ℕ → ℕ) (d : ℤ)
    (hrec : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + d) (a q j : ℕ)
    (hmatch : ∀ r < j, e (a + q + r) = e (a + r)) :
    (3 : ℤ) ^ j ∣ x (a + q + j) - x (a + j) := by
  have h := matching_block_identity_d x e d hrec a q j hmatch
  have hcop : IsCoprime ((3 : ℤ) ^ j) ((2 : ℤ) ^ (∑ r ∈ range j, e (a + r))) :=
    IsCoprime.pow (⟨1, -1, by norm_num⟩ : IsCoprime (3 : ℤ) 2)
  exact hcop.dvd_of_dvd_mul_left (Dvd.intro _ h.symm)

/-- 3-adic spacing (the integer step of n-780796ab02 part 6): two distinct odd states whose last `j`
gaps match differ by a multiple of `2 · 3 ^ j`. -/
theorem two_mul_three_pow_dvd_sub (x : ℕ → ℤ) (e : ℕ → ℕ) (d : ℤ)
    (hrec : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + d) (a q j : ℕ)
    (hmatch : ∀ r < j, e (a + q + r) = e (a + r))
    (hodd₁ : Odd (x (a + q + j))) (hodd₂ : Odd (x (a + j))) :
    2 * (3 : ℤ) ^ j ∣ x (a + q + j) - x (a + j) := by
  have h3 := three_pow_dvd_sub x e d hrec a q j hmatch
  have h2 : (2 : ℤ) ∣ x (a + q + j) - x (a + j) := by
    obtain ⟨u, hu⟩ := hodd₁
    obtain ⟨v, hv⟩ := hodd₂
    exact ⟨u - v, by rw [hu, hv]; ring⟩
  have hc : IsCoprime (2 : ℤ) ((3 : ℤ) ^ j) :=
    IsCoprime.pow_right (⟨-1, 1, by norm_num⟩ : IsCoprime (2 : ℤ) 3)
  exact hc.mul_dvd h2 h3

/-- 3-adic spacing, size form: two distinct odd states whose last `j` gaps match satisfy
`2 · 3 ^ j ≤ |x (a + q + j) − x (a + j)|`. -/
theorem two_mul_three_pow_le_abs_sub (x : ℕ → ℤ) (e : ℕ → ℕ) (d : ℤ)
    (hrec : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + d) (a q j : ℕ)
    (hmatch : ∀ r < j, e (a + q + r) = e (a + r))
    (hodd₁ : Odd (x (a + q + j))) (hodd₂ : Odd (x (a + j)))
    (hne : x (a + q + j) ≠ x (a + j)) :
    2 * (3 : ℤ) ^ j ≤ |x (a + q + j) - x (a + j)| := by
  obtain ⟨k, hk⟩ := two_mul_three_pow_dvd_sub x e d hrec a q j hmatch hodd₁ hodd₂
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero, sub_eq_zero] at hk
    exact hne hk
  have hone : 1 ≤ |k| := Int.one_le_abs hk0
  have hpos : (0 : ℤ) ≤ 2 * 3 ^ j := by positivity
  rw [hk, abs_mul, abs_of_nonneg hpos]
  nlinarith

/-- The Collatz (`d = 1`) case of the size form. -/
theorem collatz_two_mul_three_pow_le_abs_sub (x : ℕ → ℤ) (e : ℕ → ℕ)
    (hrec : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1) (a q j : ℕ)
    (hmatch : ∀ r < j, e (a + q + r) = e (a + r))
    (hodd₁ : Odd (x (a + q + j))) (hodd₂ : Odd (x (a + j)))
    (hne : x (a + q + j) ≠ x (a + j)) :
    2 * (3 : ℤ) ^ j ≤ |x (a + q + j) - x (a + j)| :=
  two_mul_three_pow_le_abs_sub x e 1 hrec a q j hmatch hodd₁ hodd₂ hne

end CollatzConjecture.MatchingBlockSpacing
