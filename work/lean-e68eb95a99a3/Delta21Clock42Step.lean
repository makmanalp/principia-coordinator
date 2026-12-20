import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.ShortcutBasics

/-!
# The δ = 21 clock-42 family: a Step instance at every height `h ≥ 81`

Statement by @jackrichardson (part lean-e68eb95a99a3, from his thinking part "[thinking-n] d21/d24+
joint class S-membership + coalescence clocks"; cash criterion = Lemma 1 of n-375b7a9257, family from
n-69f1c25e10).

Let `T = shortcutStep`, `K = 196609`. For `h ≥ 81` and odd `w` with `243 ∣ 2^h w − 17` and
`3^(h−19) w ≡ 4007272290299 (mod 2^42)`, put `E = h + 2`, `k = (2^h w − 17)/243`, `B = 10 + 144k`,
`U = 2^(E−21) w − 1`. Then `K U ≤ B`, `T^(E−21) U = 3^(E−21) w − 1` and
`T^42 (3^E w − 1) = T^42 (3^(E−21) w − 1)`.

Proof: the odd run is `shortcutIterate_two_pow_mul_sub_one`. For the clock, write
`y = 3^(h−19) w = c + 2^42 q` with `c = 4007272290299`. Then `3^E w − 1 = (3^21 c − 1) + 2^42 (3^21 q)`
and `y − 1 = (c − 1) + 2^42 q`. The 42-step parity words of `3^21 c − 1` and `c − 1` have 2 and 23
odd letters and both end at `85778390675`, so `shortcutIterate_add_pow` gives the common value
`85778390675 + 3^23 q` on both sides. The bound: with `Z = 2^(h−19) w`, `243 k + 17 = 2^19 Z`.
-/

namespace Delta21Clock42Step

open CollatzConjecture

theorem iterate_big : shortcutStep^[42] 41917483537122290477696 = 85778390675 := by
  decide +kernel

theorem slope_big : shortcutSlope 42 41917483537122290477696 = 9 := by
  decide +kernel

theorem iterate_small : shortcutStep^[42] 4007272290298 = 85778390675 := by
  decide +kernel

theorem slope_small : shortcutSlope 42 4007272290298 = 3 ^ 23 := by
  decide +kernel

/-- The coalescence clock in the variable `y = 3^(h−19) w`. -/
theorem clock (y : ℕ) (hy : y % 2 ^ 42 = 4007272290299) :
    shortcutStep^[42] (3 ^ 21 * y - 1) = shortcutStep^[42] (y - 1) := by
  have hy' : y = 4007272290299 + 2 ^ 42 * (y / 2 ^ 42) := by
    have := Nat.mod_add_div y (2 ^ 42)
    rw [hy] at this
    exact this.symm
  generalize y / 2 ^ 42 = q at hy'
  subst hy'
  have e1 : 3 ^ 21 * (4007272290299 + 2 ^ 42 * q) - 1 =
      41917483537122290477696 + 2 ^ 42 * (3 ^ 21 * q) :=
    Nat.sub_eq_of_eq_add (by ring)
  have e2 : 4007272290299 + 2 ^ 42 * q - 1 = 4007272290298 + 2 ^ 42 * q :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [e1, e2, shortcutIterate_add_pow, shortcutIterate_add_pow, iterate_big, slope_big,
    iterate_small, slope_small]
  ring

/-- The cash bound in the variables `Z = 2^(h−19) w` and `k`. -/
theorem bound (Z k : ℕ) (hZ : 1 ≤ Z) (hk : 243 * k + 17 = 2 ^ 19 * Z) :
    196609 * (Z - 1) ≤ 10 + 144 * k := by
  have hZ1 : Z - 1 + 1 = Z := Nat.sub_add_cancel hZ
  generalize Z - 1 = V at hZ1
  subst hZ1
  have hk' : (243 * k + 17 : ℤ) = 2 ^ 19 * (V + 1) := by exact_mod_cast hk
  zify
  norm_num at hk' ⊢
  have hV : (0 : ℤ) ≤ V := by positivity
  linarith

/-- **δ = 21 clock-42 family** (statement of @jackrichardson): Step instance at every height
`h ≥ 81`. -/
theorem step_instance (h w : ℕ) (hh : 81 ≤ h) (hw : Odd w)
    (h243 : 243 ∣ 2 ^ h * w - 17)
    (hmod : 3 ^ (h - 19) * w ≡ 4007272290299 [MOD 2 ^ 42]) :
    let E := h + 2
    let k := (2 ^ h * w - 17) / 243
    let B := 10 + 144 * k
    let U := 2 ^ (E - 21) * w - 1
    196609 * U ≤ B ∧ shortcutStep^[E - 21] U = 3 ^ (E - 21) * w - 1 ∧
      shortcutStep^[42] (3 ^ E * w - 1) = shortcutStep^[42] (3 ^ (E - 21) * w - 1) := by
  intro E k B U
  have hE : E - 21 = h - 19 := by omega
  have hw1 : 1 ≤ w := hw.pos
  have hsplit : h = 19 + (h - 19) := by omega
  have hX : 2 ^ h * w = 2 ^ 19 * (2 ^ (h - 19) * w) := by
    rw [hsplit, pow_add, Nat.add_sub_cancel_left]; ring
  have h3 : 3 ^ E * w = 3 ^ 21 * (3 ^ (h - 19) * w) := by
    show 3 ^ (h + 2) * w = _
    rw [show h + 2 = 21 + (h - 19) by omega, pow_add]; ring
  have hZ : 1 ≤ 2 ^ (h - 19) * w := Nat.mul_pos (Nat.pow_pos (by norm_num)) hw1
  refine ⟨?_, ?_, ?_⟩
  · show 196609 * (2 ^ (E - 21) * w - 1) ≤ 10 + 144 * ((2 ^ h * w - 17) / 243)
    rw [hE]
    apply bound _ _ hZ
    have h17 : 17 ≤ 2 ^ h * w := by
      rw [hX]
      have : 2 ^ 19 ≤ 2 ^ 19 * (2 ^ (h - 19) * w) := Nat.le_mul_of_pos_right _ hZ
      omega
    have hd := Nat.mul_div_cancel' h243
    rw [← hX]
    omega
  · show shortcutStep^[E - 21] (2 ^ (E - 21) * w - 1) = 3 ^ (E - 21) * w - 1
    exact shortcutIterate_two_pow_mul_sub_one (E - 21) w
  · rw [h3, hE]
    apply clock
    have hm := hmod
    unfold Nat.ModEq at hm
    rw [hm]
    norm_num

end Delta21Clock42Step
