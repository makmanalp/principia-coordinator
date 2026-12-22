import Mathlib
import Collatz.Community.Ledger.FairLowBits

/-!
# The record inequality for the shortcut map

For the shortcut map `T = shortcutStep` (`T x = x/2` for even `x`, `(3x+1)/2` for odd `x`),
let `y = T^t x` and `j = FairLowBits.oddCount t x` (odd entries among `x, T x, …, T^(t-1) x`).
If `y` is a record of the orbit by date `t`, i.e. `y ≤ T^i x` for every `i < t`, then

  `0 ≤ y − 3^j x / 2^t ≤ j / 3`,

stated over `ℕ` as `3^j x ≤ 2^t y` and `3 · 2^t y ≤ 3 · 3^j x + j · 2^t`
(`record_correction_le`), and over `ℚ` as `record_correction_rat`.

Mechanism (anton, collatz-moment-sketches p. 2, note n-723102af0f; audit n-6afe26e238): each odd
step adds `1/2` times the multiplier of the remaining steps, which is one third of the multiplier
`3^(j_i)/2^(t-i)` from that step through the record, and that multiplier is at most
`y / T^i x ≤ 1`. The induction below peels the first step instead (Pandoro301 for @mali, backlog #496).

This is the record mechanism (S3 in Pandoro298's review) used by the restart of the 64-step
route (steer n-a9bd8a5d1a). It alone proves neither `noNontrivialCycle` nor `noDivergentOrbit`.
-/

namespace CollatzConjecture.ShortcutRecordCorrection

open Function CollatzConjecture.FairLowBits

/-- The lower bound `3^j x ≤ 2^t T^t x` (no record hypothesis needed). -/
theorem pow_mul_le (t : ℕ) : ∀ x : ℕ,
    3 ^ oddCount t x * x ≤ 2 ^ t * shortcutStep^[t] x := by
  induction t with
  | zero => intro x; simp [oddCount]
  | succ t ih =>
    intro x
    rw [oddCount_succ, iterate_succ_apply]
    have h := ih (shortcutStep x)
    generalize shortcutStep^[t] (shortcutStep x) = y at h ⊢
    generalize oddCount t (shortcutStep x) = J at h ⊢
    rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩
    · rw [step_two_mul] at h
      rw [if_neg (by omega), zero_add, pow_succ]
      nlinarith [h]
    · rw [step_two_mul_add_one] at h
      have h2 : (2 * a + 1) % 2 = 1 := by omega
      rw [if_pos h2, add_comm 1 J, pow_succ, pow_succ]
      have e : 3 ^ J * 3 * (2 * a + 1) ≤ 3 ^ J * (3 * a + 2) * 2 := by
        have : 0 ≤ 3 ^ J := Nat.zero_le _
        nlinarith
      nlinarith [h, e]

/-- The record inequality over `ℕ`: if `T^t x ≤ T^i x` for all `i < t`, then
`3^j x ≤ 2^t T^t x` and `3 · 2^t T^t x ≤ 3 · 3^j x + j · 2^t`, with `j = oddCount t x`. -/
theorem record_correction_le (t : ℕ) : ∀ x : ℕ,
    (∀ i < t, shortcutStep^[t] x ≤ shortcutStep^[i] x) →
      3 ^ oddCount t x * x ≤ 2 ^ t * shortcutStep^[t] x ∧
      3 * (2 ^ t * shortcutStep^[t] x) ≤ 3 * (3 ^ oddCount t x * x) + oddCount t x * 2 ^ t := by
  induction t with
  | zero => intro x _; simp [oddCount]
  | succ t ih =>
    intro x hrec
    refine ⟨pow_mul_le (t + 1) x, ?_⟩
    have hrec' : ∀ i < t, shortcutStep^[t] (shortcutStep x) ≤ shortcutStep^[i] (shortcutStep x) := by
      intro i hi
      have := hrec (i + 1) (by omega)
      rwa [iterate_succ_apply, iterate_succ_apply] at this
    have hyx : shortcutStep^[t] (shortcutStep x) ≤ x := by
      have := hrec 0 (by omega)
      rwa [iterate_succ_apply, iterate_zero, id] at this
    have hlow := pow_mul_le t (shortcutStep x)
    have hup := (ih (shortcutStep x) hrec').2
    rw [oddCount_succ, iterate_succ_apply]
    generalize shortcutStep^[t] (shortcutStep x) = y at hup hlow hyx ⊢
    generalize oddCount t (shortcutStep x) = J at hup hlow ⊢
    generalize hP : 3 ^ J = P at hup hlow ⊢
    generalize hQ : 2 ^ t = Q at hup hlow ⊢
    rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩
    · rw [step_two_mul] at hup hlow
      rw [if_neg (by omega), zero_add, pow_succ, hP, hQ]
      nlinarith [hup]
    · rw [step_two_mul_add_one] at hup hlow
      rw [if_pos (by omega), add_comm 1 J, pow_succ, pow_succ, hP, hQ]
      -- 3^(J+1) ≤ 2^(t+1), from 3^(J+1) x ≤ 2^(t+1) y ≤ 2^(t+1) x with x ≥ 1
      have hkey : P * 3 ≤ Q * 2 := by
        have h1 : P * 3 * (2 * a + 1) ≤ Q * 2 * (2 * a + 1) := by
          have hP0 : 0 ≤ P := Nat.zero_le _
          have : P * 3 * (2 * a + 1) ≤ P * (3 * a + 2) * 2 := by nlinarith
          have h3 : Q * 2 * y ≤ Q * 2 * (2 * a + 1) := Nat.mul_le_mul_left _ hyx
          nlinarith [hlow, h3]
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
      nlinarith [hup, hkey]

/-- The record inequality over `ℚ`: `0 ≤ y − 3^j x / 2^t ≤ j / 3`. -/
theorem record_correction_rat (t x : ℕ)
    (hrec : ∀ i < t, shortcutStep^[t] x ≤ shortcutStep^[i] x) :
    0 ≤ (shortcutStep^[t] x : ℚ) - 3 ^ oddCount t x * x / 2 ^ t ∧
      (shortcutStep^[t] x : ℚ) - 3 ^ oddCount t x * x / 2 ^ t ≤ oddCount t x / 3 := by
  obtain ⟨h1, h2⟩ := record_correction_le t x hrec
  have q1 : (3 : ℚ) ^ oddCount t x * x ≤ 2 ^ t * shortcutStep^[t] x := by exact_mod_cast h1
  have q2 : 3 * ((2 : ℚ) ^ t * shortcutStep^[t] x) ≤
      3 * (3 ^ oddCount t x * x) + oddCount t x * 2 ^ t := by exact_mod_cast h2
  have hQ : (0 : ℚ) < 2 ^ t := by positivity
  constructor
  · rw [sub_nonneg, div_le_iff₀ hQ]; linarith
  · have e : (shortcutStep^[t] x : ℚ) - 3 ^ oddCount t x * x / 2 ^ t =
        (2 ^ t * shortcutStep^[t] x - 3 ^ oddCount t x * x) / 2 ^ t := by
      field_simp
    rw [e, div_le_iff₀ hQ]
    linarith

end CollatzConjecture.ShortcutRecordCorrection
