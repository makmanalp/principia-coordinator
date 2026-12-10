import Mathlib
import Collatz.Community.Ledger.Mersenne9013LetterSemantics

/-!
# Dyadic half of admission on the 9013 family

Task by @kapoiosallos; first draft and proof idea by @polarisli (n-ff9da47a80, whose landing
job failed on one tactic line). This file is a fresh proof of the same two statements.

From `endpoint_int`: `3^k c + p = 2^u X t`, and `16 ∣ X t`. Since `3^k mod 16 ∈ {1,3,9,11}`,
`c ≡ 10 mod 16` holds exactly when `p ≡ -10·3^k ≡ binary k mod 16`. The modulo-144 admission
adds exactly the modulo-9 condition.
-/

namespace CollatzConjecture.Mersenne9013Letters

open Mersenne9013Transfer

theorem pow3_mod16 (k : ℕ) :
    3 ^ k % 16 = 1 ∨ 3 ^ k % 16 = 3 ∨ 3 ^ k % 16 = 9 ∨ 3 ^ k % 16 = 11 := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h | h <;> simp [h]

theorem binary_eq (k : ℕ) :
    Mersenne9013Forest.binary k = (16 - (10 * (3 ^ k % 16)) % 16) % 16 := by
  unfold Mersenne9013Forest.binary
  omega

theorem sixteen_dvd_X (t : ℕ) : (16 : ℤ) ∣ (X t : ℤ) := by
  unfold Mersenne9013Transfer.X
  refine ⟨2 ^ (1238166 + 3188646 * t), ?_⟩
  push_cast
  rw [show (16 : ℤ) = 2 ^ 4 by norm_num, ← pow_add]
  congr 1
  omega

/-- Abstract core: from `3^K c = Y - P` with `16 ∣ Y`. -/
theorem core (K P : ℕ) (c Y : ℤ) (hY : (16 : ℤ) ∣ Y) (e : (3 : ℤ) ^ K * c = Y - P) :
    c % 16 = 10 ↔ P % 16 = Mersenne9013Forest.binary K := by
  have h0 : ((3 : ℤ) ^ K * c + P) % 16 = 0 := by
    apply Int.emod_eq_zero_of_dvd
    rw [show (3 : ℤ) ^ K * c + P = Y by rw [e]; ring]
    exact hY
  rw [Int.add_emod, Int.mul_emod] at h0
  have hA : (3 : ℤ) ^ K % 16 = ((3 ^ K % 16 : ℕ) : ℤ) := by norm_cast
  rcases pow3_mod16 K with h | h | h | h
  · have hb : Mersenne9013Forest.binary K = 6 := by simp [binary_eq, h]
    rw [h] at hA; rw [hA] at h0; rw [hb]; push_cast at h0; omega
  · have hb : Mersenne9013Forest.binary K = 2 := by simp [binary_eq, h]
    rw [h] at hA; rw [hA] at h0; rw [hb]; push_cast at h0; omega
  · have hb : Mersenne9013Forest.binary K = 6 := by simp [binary_eq, h]
    rw [h] at hA; rw [hA] at h0; rw [hb]; push_cast at h0; omega
  · have hb : Mersenne9013Forest.binary K = 2 := by simp [binary_eq, h]
    rw [h] at hA; rw [hA] at h0; rw [hb]; push_cast at h0; omega

/-- **Dyadic admission.** For every word, root and parameter, an integral endpoint `c`
satisfies `c ≡ 10 mod 16` iff the end vertex has `p ≡ binary k mod 16`. -/
theorem dyadic_iff (w : List Letter) (v0 : Vtx) (t : ℕ) (c : ℤ)
    (h : endpoint w (v0.eval (X t : ℚ)) = c) :
    c % 16 = 10 ↔ (run w v0).p % 16 = Mersenne9013Forest.binary (run w v0).k := by
  have h' : endpoint w (v0.eval ((X t : ℤ) : ℚ)) = c := by
    rw [Int.cast_natCast]; exact h
  have e := endpoint_int h'
  exact core (run w v0).k (run w v0).p c _
    (dvd_mul_of_dvd_right (sixteen_dvd_X t) _) e

/-- **Admission modulo 144** = ternary admission (`c ≡ 1 mod 9`) plus the dyadic condition. -/
theorem admitted144_iff (w : List Letter) (v0 : Vtx) (t : ℕ) (c : ℤ)
    (h : endpoint w (v0.eval (X t : ℚ)) = c) :
    c % 144 = 10 ↔
      (c ≡ 1 [ZMOD 9] ∧ (run w v0).p % 16 = Mersenne9013Forest.binary (run w v0).k) := by
  rw [← dyadic_iff w v0 t c h, Int.ModEq]
  omega

end CollatzConjecture.Mersenne9013Letters
