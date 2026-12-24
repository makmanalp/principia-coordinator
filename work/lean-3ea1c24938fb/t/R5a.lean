import Mathlib

namespace T

/-- `n = ⌊ℓ·176251/111202⌋` is also `⌊ℓ·301994/190537⌋`, and both ends stay `10^-6` away. -/
def chk5 (l : ℕ) : Bool :=
  let n : ℤ := ((l : ℤ) * 176251) / 111202
  decide (((l : ℤ) * 301994) / 190537 = n) &&
    decide (111202 < 1000000 * ((l : ℤ) * 176251 - n * 111202)) &&
    decide (190537 < 1000000 * ((n + 1) * 190537 - (l : ℤ) * 301994))

set_option maxRecDepth 100000 in
theorem chk5_all : (List.range' 1 44030).all chk5 = true := by decide +kernel

/-- The element-bound parameter `U = B = 3^44020`. -/
@[irreducible] def U3 : ℕ := 3 ^ 44020

theorem U3_two : 2 ≤ U3 := by
  unfold U3
  calc 2 ≤ 3 := by norm_num
    _ ≤ 3 ^ 44020 := Nat.le_self_pow (by norm_num) 3

theorem U3_three : 3 ≤ U3 := by
  unfold U3
  exact Nat.le_self_pow (by norm_num) 3

theorem U3_big : 24000 * 10 ^ 10499 * 10 ^ 10499 + 2 < U3 := by
  unfold U3; decide +kernel

set_option linter.constructorNameAsVariable false in
theorem small_of5 {K d : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 10 ^ 10499) (_hd0 : 0 ≤ d) (hd : d ≤ 12000) :
    K * 2 * (d * K) < 1 * ((U3 : ℝ) - 2) := by
  have h3 : ((24000 * 10 ^ 10499 * 10 ^ 10499 + 2 : ℕ) : ℝ) < (U3 : ℝ) := Nat.cast_lt.2 U3_big
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h3
  generalize (10 : ℝ) ^ 10499 = M at hK h3
  have h1 : K * K ≤ M * M := mul_le_mul hK hK hK0 (le_trans hK0 hK)
  have h2 : d * (K * K) ≤ 12000 * (M * M) :=
    mul_le_mul hd h1 (by positivity) (by norm_num)
  nlinarith

theorem U3_L : 8 * U3 < 3 ^ 44030 := by
  unfold U3
  have hp : 0 < 3 ^ 44020 := by positivity
  rw [show (44030 : ℕ) = 44020 + 10 by norm_num, pow_add]
  generalize 3 ^ 44020 = a at hp ⊢
  omega

theorem pK_nat : 10 ^ 10499 ≤ 2 ^ 34878 := by decide +kernel

theorem pK : (10 : ℝ) ^ 10499 ≤ 2 ^ 34878 := by
  have h : ((10 ^ 10499 : ℕ) : ℝ) ≤ ((2 ^ 34878 : ℕ) : ℝ) := Nat.cast_le.2 pK_nat
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

theorem hnum_of5 {K K0 d n N T : ℕ} (hK0 : K0 ≤ K) (hc1 : 46211 * d * N < 10 ^ 5 * 3 ^ n)
    (hrow : 10 ^ 5 * N + 10 ^ 5 * 3 ^ n * (N * (n + 1) + 2 * 44030 + n) + 46211 * d * N * K0 <
      10 ^ 5 * 3 ^ n * K0)
    (hT2 : 10 ^ 5 * T ≤ 46211 * d * K + 10 ^ 5) :
    T * N + 3 ^ n * (N * (n + 1) + 2 * 44030 + n) < 3 ^ n * K := by
  zify at hK0 hc1 hrow hT2 ⊢
  have hpq : (0 : ℤ) ≤ 10 ^ 5 * 3 ^ n - 46211 * d * N := by linarith
  have A := mul_le_mul_of_nonneg_left hK0 hpq
  have hNz : (0 : ℤ) ≤ N := by positivity
  have B := mul_le_mul_of_nonneg_right hT2 hNz
  nlinarith

end T
