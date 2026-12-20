import Mathlib
import Collatz.Community.Ledger.StandaloneShortcut

/-!
# Order inequality at an orbit minimum

`T` is the shortcut map (`T n = n/2` for even `n`, `(3n+1)/2` for odd `n`), `iter` its iterate and
`oddCount j y` the number of odd values among `y, T y, …, T^(j-1) y` (all from
`Collatz.Community.Ledger.StandaloneShortcut`).

If `y ≥ 1` and `T^i y ≥ y` for every `i ≤ j`, then `2^j * y^q ≤ (3y+1)^q` with `q = oddCount j y`.

Proof: the invariant `2^k * y^q_k * T^k y ≤ y * (3y+1)^q_k` holds for every `k ≤ j` (an even step
halves, an odd step multiplies by `(3z+1)/2 ≤ z(3y+1)/(2y)` since `z ≥ y`); then cancel
`T^j y ≥ y`. Part lean-80b02576fa01, from n-e549202e42.
-/

namespace OrbitMinOrder

open CollatzConjecture.Standalone

/-- The invariant: `2^k * y^q * T^k y ≤ y * (3y+1)^q`, `q` the odd count of the first `k` terms,
as long as the orbit stays at or above `y`. -/
theorem invariant (y k : ℕ) (hmin : ∀ i ≤ k, y ≤ iter i y) :
    2 ^ k * y ^ (oddCount k y) * iter k y ≤ y * (3 * y + 1) ^ (oddCount k y) := by
  induction k with
  | zero => simp [iter_zero, oddCount_zero]
  | succ k ih =>
    have ih' := ih (fun i hi => hmin i (by omega))
    have hx : y ≤ iter k y := hmin k (by omega)
    rw [oddCount_succ', iter_succ]
    generalize iter k y = x at ih' hx ⊢
    generalize oddCount k y = q at ih' ⊢
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [if_neg (show ¬ (x % 2 = 1) by omega), Nat.add_zero, T_even h]
      have h2 : 2 * (x / 2) ≤ x := Nat.mul_div_le x 2
      calc 2 ^ (k + 1) * y ^ q * (x / 2) = 2 ^ k * y ^ q * (2 * (x / 2)) := by ring
        _ ≤ 2 ^ k * y ^ q * x := Nat.mul_le_mul_left _ h2
        _ ≤ _ := ih'
    · rw [if_pos h, T_odd h]
      obtain ⟨w, hw⟩ : ∃ w, (3 * x + 1) / 2 = w := ⟨_, rfl⟩
      have h2 : 2 * w = 3 * x + 1 := by omega
      rw [hw]
      have hxy : (3 * x + 1) * y ≤ x * (3 * y + 1) := by nlinarith
      calc 2 ^ (k + 1) * y ^ (q + 1) * w = (2 ^ k * y ^ q) * ((2 * w) * y) := by ring
        _ = (2 ^ k * y ^ q) * ((3 * x + 1) * y) := by rw [h2]
        _ ≤ (2 ^ k * y ^ q) * (x * (3 * y + 1)) := Nat.mul_le_mul_left _ hxy
        _ = (2 ^ k * y ^ q * x) * (3 * y + 1) := by ring
        _ ≤ (y * (3 * y + 1) ^ q) * (3 * y + 1) := Nat.mul_le_mul_right _ ih'
        _ = y * (3 * y + 1) ^ (q + 1) := by ring

/-- **Order inequality at an orbit minimum.** If `y ≥ 1` and `T^i y ≥ y` for every `i ≤ j`, and
`q` is the number of `i < j` with `T^i y` odd, then `2^j * y^q ≤ (3y+1)^q`. -/
theorem order_ineq (y j : ℕ) (hy : 1 ≤ y) (hmin : ∀ i ≤ j, y ≤ iter i y) :
    2 ^ j * y ^ (oddCount j y) ≤ (3 * y + 1) ^ (oddCount j y) := by
  have h := invariant y j hmin
  have hj : y ≤ iter j y := hmin j le_rfl
  have key : (2 ^ j * y ^ (oddCount j y)) * y ≤ (3 * y + 1) ^ (oddCount j y) * y := by
    calc (2 ^ j * y ^ (oddCount j y)) * y ≤ 2 ^ j * y ^ (oddCount j y) * iter j y :=
          Nat.mul_le_mul_left _ hj
      _ ≤ y * (3 * y + 1) ^ (oddCount j y) := h
      _ = (3 * y + 1) ^ (oddCount j y) * y := by ring
  exact Nat.le_of_mul_le_mul_right key hy

end OrbitMinOrder

#print axioms OrbitMinOrder.order_ineq
