import Mathlib

/-!
# Donor error product in the case `i ≥ l`

Pure `ℕ` inequality used in note n-134ebe6494 (the estimate
`(|u|+2) 2^(J+5) (3/2)^h / n` from the displayed bound `|F-N| ≤ (3/2)^(b+l)(|u|+2)`),
the step examined in the audit n-8726521110, section 2 (by antoKeinanen), and in the review
n-fcb81e8661, section 1. In words: `(3/2)^(b+l) · 2^(i-l) ≤ (3/2)^(h-19) · 2^(J+5)`, because
`(3/2)^(b+l) · 2^(i-l) = (3/2)^b · 2^i · (3/4)^l` with `b ≤ h-19` and `i ≤ J+5`.
-/

namespace DonorErrorProduct

/-- `3^b · 2^c ≤ 3^c · 2^b` when `b ≤ c`. -/
theorem pow_three_two_swap (b c : ℕ) (hbc : b ≤ c) : 3 ^ b * 2 ^ c ≤ 3 ^ c * 2 ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbc
  have h23 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
  calc 3 ^ b * 2 ^ (b + d) = (3 ^ b * 2 ^ b) * 2 ^ d := by ring
    _ ≤ (3 ^ b * 2 ^ b) * 3 ^ d := Nat.mul_le_mul_left _ h23
    _ = 3 ^ (b + d) * 2 ^ b := by ring

/-- `3^l · 2^(i-l) ≤ 2^(J+5) · 2^l` when `l ≤ i ≤ J+5` (that is, `(3/4)^l · 2^i ≤ 2^(J+5)`). -/
theorem three_quarter_factor (J l i : ℕ) (hl : l ≤ i) (hi : i ≤ J + 5) :
    3 ^ l * 2 ^ (i - l) ≤ 2 ^ (J + 5) * 2 ^ l := by
  have h34 : 3 ^ l ≤ 2 ^ l * 2 ^ l := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) l
  have hsplit : 2 ^ l * 2 ^ (i - l) = 2 ^ i := by
    rw [← pow_add, Nat.add_sub_cancel' hl]
  have hiJ : 2 ^ i ≤ 2 ^ (J + 5) := Nat.pow_le_pow_right (by norm_num) hi
  calc 3 ^ l * 2 ^ (i - l) ≤ (2 ^ l * 2 ^ l) * 2 ^ (i - l) := Nat.mul_le_mul_right _ h34
    _ = 2 ^ i * 2 ^ l := by rw [← hsplit]; ring
    _ ≤ 2 ^ (J + 5) * 2 ^ l := Nat.mul_le_mul_right _ hiJ

/-- Donor error product, case `i ≥ l`:
`(3/2)^(b+l) · 2^(i-l) ≤ (3/2)^(h-19) · 2^(J+5)`, cleared of denominators. -/
theorem donor_error_product (h J b l i : Nat) (hb : b + 19 ≤ h) (hl : l ≤ i)
    (hi : i ≤ J + 5) :
    3 ^ (b + l) * 2 ^ (i - l) * 2 ^ (h - 19) ≤ 3 ^ (h - 19) * 2 ^ (J + 5) * 2 ^ (b + l) := by
  have hbc : b ≤ h - 19 := by omega
  have hA := pow_three_two_swap b (h - 19) hbc
  have hB := three_quarter_factor J l i hl hi
  calc 3 ^ (b + l) * 2 ^ (i - l) * 2 ^ (h - 19)
      = (3 ^ b * 2 ^ (h - 19)) * (3 ^ l * 2 ^ (i - l)) := by ring
    _ ≤ (3 ^ (h - 19) * 2 ^ b) * (2 ^ (J + 5) * 2 ^ l) := Nat.mul_le_mul hA hB
    _ = 3 ^ (h - 19) * 2 ^ (J + 5) * 2 ^ (b + l) := by ring

end DonorErrorProduct
