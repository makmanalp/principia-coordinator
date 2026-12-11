import Collatz.Ledger.MixedResiduesMore

/-!
# Cylinder tower meetings force equal clocks

If the two arms `r + 2^n k - 1` and `3 (r + 2^n k) - 1` of a cylinder tower meet
after `i` and `j` shortcut steps (both at most `n`) for every `k`, then `i = j`.
Proof: the affine law `shortcutIterate_add_pow` makes both sides affine in `k`,
with slopes `odd * 2^(n-i)` and `3 * odd * 2^(n-j)`; equal slopes force `i = j`
by comparing powers of two.
-/

namespace CollatzConjecture

open Function

namespace CylinderTowerEqualClocks

theorem slope_odd (k n : ℕ) : Odd (shortcutSlope k n) := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    show Odd ((if Even n then 1 else 3) * shortcutSlope k (shortcutStep n))
    refine Odd.mul ?_ (ih _)
    split_ifs
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- `A * 2^p = C * 2^q` with `A, C` odd forces `p = q`. -/
theorem pow_eq_of_odd_mul {A C p q : ℕ} (hA : Odd A) (hC : Odd C)
    (h : A * 2 ^ p = C * 2 ^ q) : p = q := by
  rcases lt_trichotomy p q with hpq | hpq | hpq
  · exfalso
    have h2 : A * 2 ^ p = (C * 2 ^ (q - p)) * 2 ^ p := by
      rw [h, mul_assoc, ← pow_add, Nat.sub_add_cancel hpq.le]
    have h3 : A = C * 2 ^ (q - p) := Nat.eq_of_mul_eq_mul_right (by positivity) h2
    have hE : Even (C * 2 ^ (q - p)) :=
      Even.mul_left ((Nat.even_pow' (by omega)).mpr even_two) C
    rw [← h3] at hE
    exact (Nat.not_even_iff_odd.mpr hA) hE
  · exact hpq
  · exfalso
    have h2 : C * 2 ^ q = (A * 2 ^ (p - q)) * 2 ^ q := by
      rw [← h, mul_assoc, ← pow_add, Nat.sub_add_cancel hpq.le]
    have h3 : C = A * 2 ^ (p - q) := Nat.eq_of_mul_eq_mul_right (by positivity) h2
    have hE : Even (A * 2 ^ (p - q)) :=
      Even.mul_left ((Nat.even_pow' (by omega)).mpr even_two) A
    rw [← h3] at hE
    exact (Nat.not_even_iff_odd.mpr hC) hE

theorem left_arm {r n i : ℕ} (hr : 0 < r) (hi : i ≤ n) (k : ℕ) :
    shortcutStep^[i] (r + 2 ^ n * k - 1) =
      shortcutStep^[i] (r - 1) + shortcutSlope i (r - 1) * 2 ^ (n - i) * k := by
  have e : r + 2 ^ n * k - 1 = (r - 1) + 2 ^ i * (2 ^ (n - i) * k) := by
    have h2 : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [h2]
    have : 2 ^ i * 2 ^ (n - i) * k = 2 ^ i * (2 ^ (n - i) * k) := by ring
    omega
  rw [e, shortcutIterate_add_pow, mul_assoc]

theorem right_arm {r n j : ℕ} (hr : 0 < r) (hj : j ≤ n) (k : ℕ) :
    shortcutStep^[j] (3 * (r + 2 ^ n * k) - 1) =
      shortcutStep^[j] (3 * r - 1) + (3 * shortcutSlope j (3 * r - 1)) * 2 ^ (n - j) * k := by
  have e : 3 * (r + 2 ^ n * k) - 1 = (3 * r - 1) + 2 ^ j * (3 * 2 ^ (n - j) * k) := by
    have h2 : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hj]
    rw [h2]
    have : 3 * (r + 2 ^ j * 2 ^ (n - j) * k) = 3 * r + 2 ^ j * (3 * 2 ^ (n - j) * k) := by ring
    omega
  rw [e, shortcutIterate_add_pow]
  ring

/-- **Cylinder tower meetings force equal clocks.** -/
theorem cylinderTower_meeting_equal_clocks (r n i j : ℕ) (hr : 0 < r) (hi : i ≤ n) (hj : j ≤ n)
    (h : ∀ k : ℕ, shortcutStep^[i] (r + 2 ^ n * k - 1) =
      shortcutStep^[j] (3 * (r + 2 ^ n * k) - 1)) : i = j := by
  have h0 := h 0
  have h1 := h 1
  rw [left_arm hr hi, right_arm hr hj] at h0 h1
  simp only [mul_zero, add_zero, mul_one] at h0 h1
  rw [h0] at h1
  have hs : shortcutSlope i (r - 1) * 2 ^ (n - i) =
      (3 * shortcutSlope j (3 * r - 1)) * 2 ^ (n - j) := Nat.add_left_cancel h1
  have hp := pow_eq_of_odd_mul (slope_odd i (r - 1))
    (Odd.mul ⟨1, rfl⟩ (slope_odd j (3 * r - 1))) hs
  omega

end CylinderTowerEqualClocks

end CollatzConjecture
