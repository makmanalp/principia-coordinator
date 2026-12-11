import Collatz.Ledger.MixedResiduesMore

/-!
# Integer blocks along shortcut Collatz words

The actual shortcut parity word transports the quotient by its dyadic
denominator to the quotient by its ternary numerator.
-/

namespace CollatzConjecture

open Function

private theorem shortcutStep_lt_scaled_iff (n u : ℕ) :
    shortcutStep n < (if Even n then 1 else 3) * u ↔ n < 2 * u := by
  by_cases he : Even n
  · simp only [shortcutStep, ite_eq_left he, one_mul]
    omega
  · simp only [shortcutStep, ite_eq_right he]
    rw [Nat.even_iff] at he
    omega

theorem shortcutSlope_pos (k n : ℕ) : 0 < shortcutSlope k n := by
  induction k generalizing n with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    rw [shortcutSlope]
    exact Nat.mul_pos (by split_ifs <;> decide) (ih (shortcutStep n))

/-- Whole initial dyadic blocks correspond exactly to whole final ternary blocks. -/
theorem shortcutIterate_lt_slope_mul_iff (k n u : ℕ) :
    shortcutStep^[k] n < shortcutSlope k n * u ↔ n < 2 ^ k * u := by
  induction k generalizing n u with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    let c : ℕ := if Even n then 1 else 3
    rw [iterate_succ_apply, shortcutSlope]
    change shortcutStep^[k] (shortcutStep n) < (c * shortcutSlope k (shortcutStep n)) * u ↔
      n < 2 ^ (k + 1) * u
    rw [show (c * shortcutSlope k (shortcutStep n)) * u =
      shortcutSlope k (shortcutStep n) * (c * u) by ring, ih]
    rw [show 2 ^ k * (c * u) = c * (2 ^ k * u) by ring]
    rw [show c = (if Even n then 1 else 3) from rfl, shortcutStep_lt_scaled_iff]
    rw [pow_succ, show 2 ^ k * 2 * u = 2 * (2 ^ k * u) by ring]

theorem shortcutIterate_div_slope (k n : ℕ) :
    shortcutStep^[k] n / shortcutSlope k n = n / 2 ^ k := by
  have hlt (u : ℕ) :
      shortcutStep^[k] n / shortcutSlope k n < u ↔ n / 2 ^ k < u := by
    rw [Nat.div_lt_iff_lt_mul (shortcutSlope_pos k n),
      Nat.div_lt_iff_lt_mul (by positivity : 0 < (2 : ℕ) ^ k)]
    simpa only [Nat.mul_comm] using shortcutIterate_lt_slope_mul_iff k n u
  apply Nat.le_antisymm
  · by_contra h
    have hne : n / 2 ^ k < shortcutStep^[k] n / shortcutSlope k n := by omega
    exact (Nat.lt_irrefl _) ((hlt _).mpr hne)
  · by_contra h
    have hne : shortcutStep^[k] n / shortcutSlope k n < n / 2 ^ k := by omega
    exact (Nat.lt_irrefl _) ((hlt _).mp hne)

theorem shortcutSlope_add_pow (k n u : ℕ) :
    shortcutSlope k (n + 2 ^ k * u) = shortcutSlope k n := by
  have h := shortcutIterate_add_pow k (n + 2 ^ k * u) 1
  rw [show n + 2 ^ k * u + 2 ^ k * 1 = n + 2 ^ k * (u + 1) by ring,
    shortcutIterate_add_pow k n (u + 1), shortcutIterate_add_pow k n u,
    Nat.mul_add, Nat.mul_one, Nat.mul_one] at h
  omega

/-- Subtracting whole terminal blocks pulls back to subtracting whole initial blocks. -/
theorem shortcutIterate_sub_pow_block (k n u : ℕ)
    (h : shortcutSlope k n * u ≤ shortcutStep^[k] n) :
    shortcutSlope k (n - 2 ^ k * u) = shortcutSlope k n ∧
      shortcutStep^[k] (n - 2 ^ k * u) = shortcutStep^[k] n - shortcutSlope k n * u := by
  have hle : 2 ^ k * u ≤ n := by
    exact Nat.le_of_not_gt fun hn => (Nat.not_lt_of_ge h)
      ((shortcutIterate_lt_slope_mul_iff k n u).mpr hn)
  let r := n - 2 ^ k * u
  have hrep : r + 2 ^ k * u = n := Nat.sub_add_cancel hle
  have hslope : shortcutSlope k r = shortcutSlope k n := by
    calc
      _ = shortcutSlope k (r + 2 ^ k * u) := (shortcutSlope_add_pow k r u).symm
      _ = _ := congrArg (shortcutSlope k) hrep
  have hT := shortcutIterate_add_pow k r u
  rw [hrep, hslope] at hT
  refine ⟨hslope, ?_⟩
  change shortcutStep^[k] r = shortcutStep^[k] n - shortcutSlope k n * u
  omega

/-- A visitor of prescribed length and slope is determined by a bounded residue. -/
theorem exists_shortcutPreimage_lt_iff (k y n a : ℕ) :
    (∃ z, 0 < z ∧ z < n ∧ shortcutStep^[k] z = y ∧ shortcutSlope k z = a) ↔
      ∃ r, r < 2 ^ k ∧ shortcutStep^[k] r = y % a ∧ shortcutSlope k r = a ∧
        0 < r + 2 ^ k * (y / a) ∧ r + 2 ^ k * (y / a) < n := by
  constructor
  · rintro ⟨z, hz, hzn, hy, hs⟩
    let r := z % 2 ^ k
    have hq : y / a = z / 2 ^ k := by
      simpa only [hy, hs] using shortcutIterate_div_slope k z
    have hrep : r + 2 ^ k * (y / a) = z := by
      rw [hq]
      exact Nat.mod_add_div z (2 ^ k)
    have hsr : shortcutSlope k r = a := by
      calc
        _ = shortcutSlope k (r + 2 ^ k * (y / a)) := (shortcutSlope_add_pow k r _).symm
        _ = _ := by rw [hrep, hs]
    have hT := shortcutIterate_add_pow k r (y / a)
    rw [hrep, hy, hsr] at hT
    have hrem : shortcutStep^[k] r = y % a :=
      Nat.add_right_cancel (hT.symm.trans (Nat.mod_add_div y a).symm)
    exact ⟨r, Nat.mod_lt z (by positivity), hrem, hsr,
      by simpa only [hrep] using hz, by simpa only [hrep] using hzn⟩
  · rintro ⟨r, _, hrem, hs, hr, hrn⟩
    refine ⟨r + 2 ^ k * (y / a), hr, hrn, ?_, ?_⟩
    · rw [shortcutIterate_add_pow, hrem, hs, Nat.mod_add_div]
    · rw [shortcutSlope_add_pow, hs]

end CollatzConjecture
