import Mathlib
import Collatz.Community.Ledger.TriplingProfile214TowerSlice
import Collatz.Community.Ledger.OneFamilyBoundedRank

/-!
# Constant-clock `Step` on the class `t ≡ 0 mod 2^78`, `t ≡ tau mod 3^42`

Findings note n-49cfcd315e (Fable 5.2 thinking track, via @mali), part lean-560464a6a103.

Parents `B = 10 + 144 k` of profile (2;1,4), `t = 17 + 243 k` (so `27 B + 2 = 16 t`).
Constants: `z0 = 79714593013759`, `v0 = 185926797938312016626`,
`tau = 85697294222141515709`, price `K = 196609`.

* `word47_add`: `T^[47] (z0 + 2^47 s) = v0 + 3^43 s` (affine word, 43 odd steps of 47).
* On the class `2^78 ∣ t`, `t % 3^42 = tau`:
  - parent arm (clock 81, `TriplingProfile214TowerSlice.parent_exit` with `n = 37`, `e = 1`):
    `T^[81] B = 1 + 2·3^37·(t / 2^78)` and `K · T^[81] B ≤ B`;
  - child arm (clock 3 forward, 47 backward): with `s = (6t - 1 - v0)/3^43`,
    `Y = z0 + 2^47 s`: `0 < Y`, `T^[47] Y = T^[3] (9B - 1) = 6t - 1`, `K · Y ≤ B`;
  - hence `OneFamilyBoundedRank.Step P k` for every shortcut-invariant `P`.
* `every_height`: for every `L ≥ 78` the class contains a `t` of exact 2-adic height `L`.

Key identity: `6·tau - 1 = v0 + 3^43`, so `s = 2·(t / 3^42) + 1`.
Only `Step` on this class is proved; `Step` on the other parents and `BoundedFamilyCover`
remain open.
-/

namespace CollatzConjecture.ConstantClockStep78

open Function

set_option maxRecDepth 100000 in
/-- The 47-step word from `z0`. -/
theorem word47 : shortcutStep^[47] 79714593013759 = 185926797938312016626 := by
  decide +kernel

/-- Its slope: 43 odd steps. -/
theorem slope47 : shortcutSlope 47 79714593013759 = 3 ^ 43 := by
  rfl

/-- The affine word: `T^[47] (z0 + 2^47 s) = v0 + 3^43 s` for all `s`. -/
theorem word47_add (s : ℕ) :
    shortcutStep^[47] (79714593013759 + 2 ^ 47 * s) = 185926797938312016626 + 3 ^ 43 * s := by
  rw [shortcutIterate_add_pow, word47, slope47]

/-- The numeric facts of the note. -/
theorem numeric_facts :
    (6 * 85697294222141515709 - 1) % 3 ^ 43 = 185926797938312016626 % 3 ^ 43 ∧
    6 * 85697294222141515709 - 1 = 185926797938312016626 + 3 ^ 43 ∧
    81 * 196609 * 2 ^ 47 ≤ 8 * 3 ^ 43 ∧
    81 * 196609 * 79714593013759 ≤ 810 + 8 * (185926797938312016626 - 101) ∧
    27 * 196609 * (1 + 2 * 3 ^ 37) + 2 ≤ 2 ^ 82 ∧
    ∀ k : ℕ, 6 * (17 + 243 * k) - 102 = 1458 * k := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun k => by omega⟩

/-- Parent arm: clock 81 (`parent_exit` with `n = 37`, `e = 1`). -/
theorem parent_clock (k : ℕ) (h2 : 2 ^ 78 ∣ 17 + 243 * k) :
    shortcutStep^[81] (10 + 144 * k) = 1 + 2 * 3 ^ 37 * ((17 + 243 * k) / 2 ^ 78) := by
  obtain ⟨w, hw⟩ := h2
  have hdiv : (17 + 243 * k) / 2 ^ 78 = w := by
    rw [hw]; exact Nat.mul_div_cancel_left w (by positivity)
  rw [hdiv]
  have e := TriplingProfile214TowerSlice.parent_exit 37 1 w k
    (by rw [show 3 + 2 * 37 + 1 = 78 by norm_num, ← hw]; ring)
  rw [show (81 : ℕ) = 7 + 2 * 37 by norm_num, e]
  ring

/-- The parent exit is below `B / 196609`. -/
theorem parent_small (k : ℕ) (h2 : 2 ^ 78 ∣ 17 + 243 * k) :
    196609 * shortcutStep^[81] (10 + 144 * k) ≤ 10 + 144 * k := by
  rw [parent_clock k h2]
  obtain ⟨w, hw⟩ := h2
  have hdiv : (17 + 243 * k) / 2 ^ 78 = w := by
    rw [hw]; exact Nat.mul_div_cancel_left w (by positivity)
  rw [hdiv]
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, mul_zero] at hw; omega
    · exact h0
  norm_num at hw ⊢
  omega

/-- The child multiplier `s = (6t - 1 - v0) / 3^43`. -/
def sval (k : ℕ) : ℕ := (6 * (17 + 243 * k) - 1 - 185926797938312016626) / 3 ^ 43

/-- The child witness `Y = z0 + 2^47 s`. -/
def Yval (k : ℕ) : ℕ := 79714593013759 + 2 ^ 47 * sval k

private theorem quot_of_mod (k : ℕ) (h3 : (17 + 243 * k) % 3 ^ 42 = 85697294222141515709) :
    ∃ q, 3 ^ 42 * q + 85697294222141515709 = 17 + 243 * k ∧ sval k = 2 * q + 1 := by
  refine ⟨(17 + 243 * k) / 3 ^ 42, ?_, ?_⟩
  · rw [← h3]; exact Nat.div_add_mod _ _
  · have hq : 3 ^ 42 * ((17 + 243 * k) / 3 ^ 42) + 85697294222141515709 = 17 + 243 * k := by
      rw [← h3]; exact Nat.div_add_mod _ _
    generalize (17 + 243 * k) / 3 ^ 42 = q at hq ⊢
    have h6 : 6 * (17 + 243 * k) - 1 - 185926797938312016626 = 3 ^ 43 * (2 * q + 1) := by
      norm_num at hq ⊢
      omega
    unfold sval
    rw [h6]
    exact Nat.mul_div_cancel_left _ (by positivity)

theorem child_pos (k : ℕ) : 0 < Yval k := by
  unfold Yval; positivity

/-- Backward arm: `T^[47] Y = 6t - 1`. -/
theorem child_word (k : ℕ) (h3 : (17 + 243 * k) % 3 ^ 42 = 85697294222141515709) :
    shortcutStep^[47] (Yval k) = 6 * (17 + 243 * k) - 1 := by
  obtain ⟨q, hq, hs⟩ := quot_of_mod k h3
  unfold Yval
  rw [word47_add, hs, ← hq]
  have h6 : 6 * (3 ^ 42 * q + 85697294222141515709) =
      185926797938312016626 + 3 ^ 43 * (2 * q + 1) + 1 := by ring
  rw [h6, Nat.add_sub_cancel]

/-- Forward arm: `T^[3] (9B - 1) = 6t - 1`. -/
theorem child_three (k : ℕ) :
    shortcutStep^[3] (9 * (10 + 144 * k) - 1) = 6 * (17 + 243 * k) - 1 := by
  rw [show 9 * (10 + 144 * k) - 1 = 89 + 1296 * k by omega,
    TriplingProfile214TowerSlice.child_three]
  omega

/-- The child witness is below `B / 196609`. -/
theorem child_small (k : ℕ) (h3 : (17 + 243 * k) % 3 ^ 42 = 85697294222141515709) :
    196609 * Yval k ≤ 10 + 144 * k := by
  obtain ⟨q, hq, hs⟩ := quot_of_mod k h3
  unfold Yval
  rw [hs]
  norm_num at hq ⊢
  omega

/-- **Step on the class**, at the identity rank and price 196609, with constant clocks. -/
theorem step_of_class {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (h2 : 2 ^ 78 ∣ 17 + 243 * k) (h3 : (17 + 243 * k) % 3 ^ 42 = 85697294222141515709) :
    OneFamilyBoundedRank.Step P k := by
  intro _ hlab
  show P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)
  have hA : P (10 + 144 * k) ↔ P 1 :=
    (TrivialCycleLadder.label_iterate hp 81 _).trans
      (hlab _ (by rw [parent_clock k h2]; positivity) (parent_small k h2))
  have e1 := TrivialCycleLadder.label_iterate hp 3 (9 * (10 + 144 * k) - 1)
  rw [child_three k] at e1
  have e2 := TrivialCycleLadder.label_iterate hp 47 (Yval k)
  rw [child_word k h3] at e2
  have hB : P (9 * (10 + 144 * k) - 1) ↔ P 1 :=
    e1.trans (e2.symm.trans (hlab _ (child_pos k) (child_small k h3)))
  exact hA.trans hB.symm

/-- Every 2-adic height `L ≥ 78` occurs in the class. -/
theorem every_height (L : ℕ) (hL : 78 ≤ L) :
    ∃ k, 2 ^ L ∣ 17 + 243 * k ∧ ¬ 2 ^ (L + 1) ∣ 17 + 243 * k ∧
      2 ^ 78 ∣ 17 + 243 * k ∧ (17 + 243 * k) % 3 ^ 42 = 85697294222141515709 := by
  have hM : (3 : ℕ) ^ 42 = 109418989131512359209 := by norm_num
  rw [hM]
  have hone : (109418989131512359210 : ℕ) ≡ 1 [MOD 109418989131512359209] := by
    unfold Nat.ModEq; norm_num
  have key : 2 ^ L * (85697294222141515709 * 54709494565756179605 ^ L) =
      85697294222141515709 * 109418989131512359210 ^ L := by
    rw [show (109418989131512359210 : ℕ) = 2 * 54709494565756179605 by norm_num, mul_pow]
    ring
  have hw0 : 2 ^ L * ((85697294222141515709 * 54709494565756179605 ^ L) % 109418989131512359209)
      ≡ 85697294222141515709 [MOD 109418989131512359209] := by
    refine (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)).trans ?_
    rw [key]
    have := Nat.ModEq.mul_left 85697294222141515709 (Nat.ModEq.pow L hone)
    rwa [one_pow, mul_one] at this
  generalize (85697294222141515709 * 54709494565756179605 ^ L) % 109418989131512359209 = w0 at hw0
  obtain ⟨w, hwodd, hwmod⟩ : ∃ w, w % 2 = 1 ∧
      2 ^ L * w ≡ 85697294222141515709 [MOD 109418989131512359209] := by
    rcases Nat.mod_two_eq_zero_or_one w0 with he | ho
    · refine ⟨w0 + 109418989131512359209, by omega, ?_⟩
      unfold Nat.ModEq at hw0 ⊢
      rw [Nat.mul_add, Nat.add_mul_mod_self_right]
      exact hw0
    · exact ⟨w0, ho, hw0⟩
  have hmod : (2 ^ L * w) % 109418989131512359209 = 85697294222141515709 := by
    unfold Nat.ModEq at hwmod; exact hwmod.trans (by norm_num)
  generalize ht : 2 ^ L * w = t at hmod
  have h243 : t % 243 = 17 := by
    have := Nat.mod_mod_of_dvd t (show 243 ∣ 109418989131512359209 by norm_num)
    rw [hmod] at this
    omega
  refine ⟨(t - 17) / 243, ?_, ?_, ?_, ?_⟩
  · rw [show 17 + 243 * ((t - 17) / 243) = t by omega, ← ht]; exact dvd_mul_right _ _
  · rw [show 17 + 243 * ((t - 17) / 243) = t by omega, ← ht, pow_succ]
    intro hd
    have h2w : 2 ∣ w := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
    omega
  · rw [show 17 + 243 * ((t - 17) / 243) = t by omega, ← ht]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hL) _
  · rw [show 17 + 243 * ((t - 17) / 243) = t by omega]; exact hmod

end CollatzConjecture.ConstantClockStep78
