import Mathlib
import Collatz.Ledger.ShortcutDualFlux
import Collatz.Community.Ledger.PilotHeightFourWallet

namespace CollatzConjecture.Row224LowerOrbit

theorem step_even' (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  have he : Even n := Nat.even_iff.mpr h
  show (if Even n then n / 2 else (3 * n + 1) / 2) = n / 2
  rw [ite_cond_eq_true _ _ (eq_true he)]

theorem step_odd' (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have ho : ¬ Even n := by rw [Nat.even_iff]; omega
  show (if Even n then n / 2 else (3 * n + 1) / 2) = (3 * n + 1) / 2
  rw [ite_cond_eq_false _ _ (eq_false ho)]

theorem halve_run (k : ℕ) : ∀ m : ℕ, shortcutStep^[k] (2 ^ k * m) = m := by
  induction k with
  | zero => intro m; rw [pow_zero, one_mul]; rfl
  | succ k ih =>
    intro m
    have e : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
    rw [Function.iterate_succ_apply, e, step_even' (2 * (2 ^ k * m)) (Nat.mul_mod_right 2 _),
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    exact ih m

theorem three_steps (B N : ℕ) (h : 3 * B + 4 = 8 * N) : shortcutStep^[3] B = N := by
  have s1 : shortcutStep B = B / 2 := step_even' B (by omega)
  have s2 : shortcutStep (B / 2) = B / 2 / 2 := step_even' _ (by omega)
  have s3 : shortcutStep (B / 2 / 2) = (3 * (B / 2 / 2) + 1) / 2 := step_odd' _ (by omega)
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
    Function.iterate_zero_apply, s1, s2, s3]
  omega

theorem lower_orbit (B u j : ℕ) (h : 3 * B + 4 = 2 ^ 103 * u) (hj3 : 3 ≤ j) (hj : j ≤ 103) :
    shortcutStep^[j] B = 2 ^ (103 - j) * u := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by clear h; omega⟩
  have hi : i ≤ 100 := by clear h; omega
  have e : 103 - (i + 3) = 100 - i := by clear h; omega
  have p : (2 : ℕ) ^ 103 = 8 * 2 ^ 100 := by
    rw [show (103 : ℕ) = 3 + 100 from rfl, pow_add]; rfl
  have hN : 3 * B + 4 = 8 * (2 ^ 100 * u) := by rw [h, p, mul_assoc]
  have split : 2 ^ 100 * u = 2 ^ i * (2 ^ (100 - i) * u) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
  rw [Function.iterate_add_apply, three_steps B _ hN, split, halve_run, e]

end CollatzConjecture.Row224LowerOrbit

namespace CollatzConjecture.ThreeLow224FirstLower
open Function EvenCoverActualParent SeparateWalletCriterion
open Row224LowerOrbit (step_even')

set_option maxRecDepth 2048 in
private theorem gap : 3 * cost + 324000 ≤ 81000 * 2 ^ 103 := by decide +kernel

set_option maxRecDepth 2048 in
private theorem prior : 81000 * 2 ^ 103 < 3 * (2 * cost) := by decide +kernel

private theorem early_cost : 324000 < cost := by decide +kernel

private theorem clock_bounds (j : ℕ) (hj : j < 103) : 1 ≤ 103 - j ∧ j ≤ 103 := by
  omega

private theorem align128 {B : ℕ} (h : 2 ^ 103 ∣ 3 * B + 4) : B % 128 = 84 := by
  have d : (128 : ℕ) ∣ 2 ^ 103 := Nat.pow_dvd_pow 2 (by decide : 7 ≤ 103)
  obtain ⟨v, hv⟩ := d.trans h
  clear h
  omega

private theorem wallet_price (B : ℕ) (row : B % 288 = 244) (align : B % 128 = 84) :
    W B = 81000 * B := by
  have shape : B = 244 + 288 * (B / 288) := by omega
  have phase : (B / 288) % 4 = 3 := by omega
  have height : (56 + 72 * (B / 288)) % 32 = 16 := by omega
  have p := PilotHeightFourWallet.price phase height
  rwa [← shape] at p

private theorem paid_bound (B u C E : ℕ) (identity : 3 * B + 4 = E * u)
    (positive : 0 < u) (bound : 3 * C + 324000 ≤ 81000 * E) :
    C * u ≤ 81000 * B := by
  have scaled : 3 * (C * u) + 324000 * u ≤ 81000 * (3 * B + 4) := calc
    _ = (3 * C + 324000) * u := by rw [Nat.add_mul, Nat.mul_assoc]
    _ ≤ (81000 * E) * u := Nat.mul_le_mul_right u bound
    _ = _ := by rw [Nat.mul_assoc, ← identity]
  clear identity bound
  omega

private theorem unpaid_bound (B u C E : ℕ) (identity : 3 * B + 4 = E * u)
    (positive : 0 < u) (bound : 81000 * E < 3 * (2 * C)) :
    81000 * B < C * (2 * u) := by
  have scaled : 81000 * (3 * B + 4) < 3 * (C * (2 * u)) := calc
    _ = (81000 * E) * u := by rw [Nat.mul_assoc, ← identity]
    _ < (3 * (2 * C)) * u := Nat.mul_lt_mul_of_pos_right bound positive
    _ = _ := by rw [Nat.mul_comm 2 C, Nat.mul_assoc, Nat.mul_assoc]
  clear identity bound
  omega

private theorem early_size (B j : ℕ) (align : B % 128 = 84) (early : j < 3) :
    B / 4 ≤ shortcutStep^[j] B := by
  have s1 : shortcutStep B = B / 2 := step_even' B (by omega)
  have s2 : shortcutStep (B / 2) = B / 2 / 2 := step_even' _ (by omega)
  interval_cases j
  · rw [Function.iterate_zero_apply]
    omega
  · rw [Function.iterate_one, s1]
    omega
  · rw [Function.iterate_succ_apply, Function.iterate_one, s1, s2]
    omega

private theorem early_unpaid (B j C : ℕ) (align : B % 128 = 84) (early : j < 3)
    (tariff : 324000 < C) : 81000 * B < C * shortcutStep^[j] B := by
  have positive : 0 < B / 4 := by omega
  have exact_size : 4 * (B / 4) = B := by omega
  calc
    81000 * B = 81000 * (4 * (B / 4)) := congrArg (fun n => 81000 * n) exact_size.symm
    _ = 324000 * (B / 4) := (Nat.mul_assoc 81000 4 (B / 4)).symm
    _ < C * (B / 4) := Nat.mul_lt_mul_of_pos_right tariff positive
    _ ≤ C * shortcutStep^[j] B := Nat.mul_le_mul_left _ (early_size B j align early)

theorem first_lower (B : ℕ) (row : B % 288 = 244) (h : 2 ^ 103 ∣ 3 * B + 4) :
    affordable B (shortcutStep^[103] B) = true ∧
      ∀ j < 103, affordable B (shortcutStep^[j] B) = false := by
  have align := align128 h
  have fee := wallet_price B row align
  obtain ⟨u, hu⟩ := h
  have positive : 0 < u := Nat.pos_of_ne_zero (fun zero => by
    rw [zero, Nat.mul_zero] at hu
    omega)
  have visit : shortcutStep^[103] B = u := by
    rw [Row224LowerOrbit.lower_orbit B u 103 hu (by decide) (by decide),
      Nat.sub_self, pow_zero, one_mul]
  constructor
  · rw [visit]
    have payment : cost * u ≤ W B := by
      rw [fee]
      exact paid_bound B u cost (2 ^ 103) hu positive gap
    exact decide_eq_true ⟨positive, payment⟩
  · intro j hj
    apply decide_eq_false
    rintro ⟨_, bad⟩
    change cost * shortcutStep^[j] B ≤ W B at bad
    rw [fee] at bad
    by_cases h3 : 3 ≤ j
    · have bounds := clock_bounds j hj
      have power : 2 ≤ (2 : ℕ) ^ (103 - j) :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) bounds.1
      rw [Row224LowerOrbit.lower_orbit B u j hu h3 bounds.2] at bad
      have limit := Nat.mul_le_mul_left cost (Nat.mul_le_mul_right u power)
      exact Nat.not_lt_of_ge (limit.trans bad) (unpaid_bound B u cost (2 ^ 103) hu positive prior)
    · exact Nat.not_lt_of_ge bad (early_unpaid B j cost align (Nat.lt_of_not_ge h3) early_cost)

private theorem lower_arm_of_receipt (B : ℕ)
    (h : affordable B (shortcutStep^[103] B) = true) : arm B B = true := by
  have receipt : 0 < shortcutStep^[103] B ∧ cost * shortcutStep^[103] B ≤ W B :=
    of_decide_eq_true h
  exact (arm_iff _ _).mpr ⟨103, (by decide : 103 ≤ 768).trans (le_max_left _ _), receipt⟩

theorem lower_arm (B : ℕ) (row : B % 288 = 244) (h : 2 ^ 103 ∣ 3 * B + 4) :
    arm B B = true :=
  lower_arm_of_receipt B (first_lower B row h).1

end CollatzConjecture.ThreeLow224FirstLower

#print axioms CollatzConjecture.Row224LowerOrbit.lower_orbit
#print axioms CollatzConjecture.ThreeLow224FirstLower.first_lower
#print axioms CollatzConjecture.ThreeLow224FirstLower.lower_arm
