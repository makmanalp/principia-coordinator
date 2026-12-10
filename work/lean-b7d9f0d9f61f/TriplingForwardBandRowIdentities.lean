import Collatz.Ledger.MixedResiduesMore

/-!
# Row identities behind the forward-band test (S-rows 0 and 17311)

Bookkeeping identities for `TriplingForwardBandResidual.bandPair` (notes n-578a61d82c,
n-239e4e1996, derived by @mali's thinking worker from part think-f036cb573481).

* (a) `rowZero_four_steps`: `shortcutStep^[4] (10+144*k) = shortcutStep (1+18*k)`, where
  `1+18*k = ((10+144*k)-2)/8` (`rowZero_quotient`, and `rowZero_four_steps'` in that form).
* (b) `two_steps_of_mod144`: `B % 144 = 10 → shortcutStep^[2] (4*B-1) = 9*B-1`.
* (c) `le_iterate_nine_of_nonfalling` and `not_paid_in_window`: if `x = 4*B-1` does not fall
  below itself within its fuel window `i ≤ Nat.size x`, then `9*B-1` stays at least `4*B-1`
  for `i + 2 ≤ Nat.size x`, so `196609 * shortcutStep^[i] (9*B-1) ≤ B` fails there.

No known chain to noDivergentOrbit or noNontrivialCycle on its own.
-/

namespace CollatzConjecture.TriplingForwardBandRowIdentities

open Function

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

theorem rowZero_quotient (k : ℕ) : ((10 + 144 * k) - 2) / 8 = 1 + 18 * k := by
  omega

/-- (a) Row 0: four shortcut steps from `10+144k` equal one step from `1+18k`. -/
theorem rowZero_four_steps (k : ℕ) :
    shortcutStep^[4] (10 + 144 * k) = shortcutStep (1 + 18 * k) := by
  have h1 : shortcutStep (10 + 144 * k) = 5 + 72 * k := by
    rw [step_even (by omega)]; omega
  have h2 : shortcutStep (5 + 72 * k) = 8 + 108 * k := by
    rw [step_odd (by omega)]; omega
  have h3 : shortcutStep (8 + 108 * k) = 4 + 54 * k := by
    rw [step_even (by omega)]; omega
  have h4 : shortcutStep (4 + 54 * k) = 2 + 27 * k := by
    rw [step_even (by omega)]; omega
  have h5 : shortcutStep (1 + 18 * k) = 2 + 27 * k := by
    rw [step_odd (by omega)]; omega
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (10 + 144 * k)))) = _
  rw [h1, h2, h3, h4, h5]

/-- (a), with the quotient written as `((10+144k)-2)/8`. -/
theorem rowZero_four_steps' (k : ℕ) :
    shortcutStep^[4] (10 + 144 * k) = shortcutStep (((10 + 144 * k) - 2) / 8) := by
  rw [rowZero_quotient, rowZero_four_steps]

/-- (b) For `B ≡ 10 (mod 144)`, two shortcut steps take `4B-1` to `9B-1`. -/
theorem two_steps_of_mod144 (B : ℕ) (hB : B % 144 = 10) :
    shortcutStep^[2] (4 * B - 1) = 9 * B - 1 := by
  have h1 : shortcutStep (4 * B - 1) = 6 * B - 1 := by
    rw [step_odd (by omega)]; omega
  have h2 : shortcutStep (6 * B - 1) = 9 * B - 1 := by
    rw [step_odd (by omega)]; omega
  show shortcutStep (shortcutStep (4 * B - 1)) = _
  rw [h1, h2]

/-- (c) If `x = 4B-1` stays at least `x` for all `i ≤ Nat.size x`, then `9B-1` stays at least
`4B-1` for every `i` with `i + 2 ≤ Nat.size x`. -/
theorem le_iterate_nine_of_nonfalling (B : ℕ) (hB : B % 144 = 10)
    (hx : ∀ i ≤ Nat.size (4 * B - 1), 4 * B - 1 ≤ shortcutStep^[i] (4 * B - 1)) :
    ∀ i, i + 2 ≤ Nat.size (4 * B - 1) → 4 * B - 1 ≤ shortcutStep^[i] (9 * B - 1) := by
  intro i hi
  have h := hx (i + 2) hi
  rwa [iterate_add_apply, two_steps_of_mod144 B hB] at h

/-- (c), the payment form: no `i` with `i + 2 ≤ Nat.size (4B-1)` has
`196609 * shortcutStep^[i] (9B-1) ≤ B`. -/
theorem not_paid_in_window (B : ℕ) (hB : B % 144 = 10)
    (hx : ∀ i ≤ Nat.size (4 * B - 1), 4 * B - 1 ≤ shortcutStep^[i] (4 * B - 1)) :
    ∀ i, i + 2 ≤ Nat.size (4 * B - 1) → ¬ 196609 * shortcutStep^[i] (9 * B - 1) ≤ B := by
  intro i hi hpay
  have h := le_iterate_nine_of_nonfalling B hB hx i hi
  omega

end CollatzConjecture.TriplingForwardBandRowIdentities
