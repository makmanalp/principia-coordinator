import Collatz.Ledger.MixedResiduesMore

/-!
# Family A: a cashed ancestor of the (2;1,4) upper arm at every height `h ≥ 81`

Statement by @jackrichardson (part lean-6fae10be4f80, from his thinking part "Non-sibling anchors
meeting the slope condition for deep (2;1,4) cells"); it feeds the cash criterion, Lemma 1 of
n-375b7a9257.

Let `T = shortcutStep`, `K = 196609`. For `h ≥ 81` and odd `w` with `243 ∣ 2^h w − 17` and
`2^(h+2) w ≡ 68 + 243·59803331251148087 (mod 3^42)`, put `k = (2^h w − 17)/243`, `B = 10 + 144k` and
`a = (2^(h+48) w − 109401406963712)/3^42 − 1`. Then `3^42` divides the numerator, `a > 0`,
`T^46 a = 2^(h+2) w − 1 = T^2 (9B − 1)` and `K a ≤ B`.

Proof: with `X = 2^h w` and `q = 4X / 3^42` one has `4X = 3^42 q + R` (`R` the fixed residue), hence
`a = 9345848836095 + 2^46 q`. The parity word of `9345848836095` (39 odd letters, then `EOEEOOE`) has
42 odd steps, so `shortcutIterate_add_pow` gives `T^46 a = T^46 9345848836095 + 3^42 q = 4X − 1`.
-/

namespace FamilyACashedAncestor

open CollatzConjecture

/-- The fixed residue of the ancestor modulo `2^46`: 46 shortcut steps, slope `3^42`. -/
theorem iterate_base : shortcutStep^[46] 9345848836095 = 14532209494028985208 := by
  decide +kernel

/-- The slope of that residue: 42 odd letters among the 46. -/
theorem slope_base : shortcutSlope 46 9345848836095 = 3 ^ 42 := by
  decide +kernel

/-- Two shortcut steps from `9B − 1 = 89 + 1296k`. -/
theorem two_steps (k : ℕ) : shortcutStep^[2] (89 + 1296 * k) = 67 + 972 * k := by
  have h1 : shortcutStep (89 + 1296 * k) = 134 + 1944 * k := by
    have hne : ¬ Even (89 + 1296 * k) := by rw [Nat.even_iff]; omega
    unfold shortcutStep
    rw [if_neg hne]
    omega
  have h2 : shortcutStep (134 + 1944 * k) = 67 + 972 * k := by
    have he : Even (134 + 1944 * k) := by rw [Nat.even_iff]; omega
    unfold shortcutStep
    rw [if_pos he]
    omega
  show shortcutStep (shortcutStep (89 + 1296 * k)) = _
  rw [h1, h2]

/-- The same statement in the variable `X = 2^h w`. -/
theorem core (X : ℕ) (hX : 2 ^ 81 ≤ X) (h243 : 243 ∣ X - 17)
    (hmod : 4 * X ≡ 68 + 243 * 59803331251148087 [MOD 3 ^ 42]) :
    3 ^ 42 ∣ 2 ^ 48 * X - 109401406963712 ∧
      0 < (2 ^ 48 * X - 109401406963712) / 3 ^ 42 - 1 ∧
      shortcutStep^[46] ((2 ^ 48 * X - 109401406963712) / 3 ^ 42 - 1) = 4 * X - 1 ∧
      4 * X - 1 = shortcutStep^[2] (9 * (10 + 144 * ((X - 17) / 243)) - 1) ∧
      196609 * ((2 ^ 48 * X - 109401406963712) / 3 ^ 42 - 1) ≤
        10 + 144 * ((X - 17) / 243) := by
  have hR : 4 * X % 3 ^ 42 = 14532209494028985209 := by
    have h := hmod
    unfold Nat.ModEq at h
    rw [h]
    norm_num
  set q := 4 * X / 3 ^ 42 with hqdef
  have hq : 4 * X = 3 ^ 42 * q + 14532209494028985209 := by
    rw [← hR, hqdef]
    exact (Nat.div_add_mod _ _).symm
  have hnum : 2 ^ 48 * X = 3 ^ 42 * (2 ^ 46 * q + 9345848836096) + 109401406963712 := by
    calc 2 ^ 48 * X = 2 ^ 46 * (4 * X) := by ring
      _ = 2 ^ 46 * (3 ^ 42 * q + 14532209494028985209) := by rw [hq]
      _ = 3 ^ 42 * (2 ^ 46 * q + 9345848836096) + 109401406963712 := by ring
  have hsub : 2 ^ 48 * X - 109401406963712 = 3 ^ 42 * (2 ^ 46 * q + 9345848836096) :=
    Nat.sub_eq_of_eq_add hnum
  have hdiv : (2 ^ 48 * X - 109401406963712) / 3 ^ 42 = 2 ^ 46 * q + 9345848836096 := by
    rw [hsub]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have ha : (2 ^ 48 * X - 109401406963712) / 3 ^ 42 - 1 = 9345848836095 + 2 ^ 46 * q := by
    rw [hdiv]
    omega
  -- the `k` side
  have hk : X - 17 = 243 * ((X - 17) / 243) := (Nat.mul_div_cancel' h243).symm
  set k := (X - 17) / 243 with hkdef
  have hX17 : 17 ≤ X := le_trans (by norm_num) hX
  have hXk : X = 243 * k + 17 := by omega
  refine ⟨⟨2 ^ 46 * q + 9345848836096, hsub⟩, ?_, ?_, ?_, ?_⟩
  · rw [ha]
    positivity
  · rw [ha, shortcutIterate_add_pow, iterate_base, slope_base, hq]
    generalize 3 ^ 42 * q = Q
    omega
  · rw [show 9 * (10 + 144 * k) - 1 = 89 + 1296 * k by omega, two_steps]
    omega
  · rw [ha]
    have hXk' : (X : ℤ) = 243 * k + 17 := by exact_mod_cast hXk
    have hq' : (4 * X : ℤ) = 3 ^ 42 * q + 14532209494028985209 := by exact_mod_cast hq
    have hX' : (2 ^ 81 : ℤ) ≤ X := by exact_mod_cast hX
    have hq0 : (0 : ℤ) ≤ q := by positivity
    zify
    norm_num at hq' hX' ⊢
    linarith

/-- **Family A** (statement of @jackrichardson): the cashed ancestor `a` of the upper arm. -/
theorem family_A_cashed_ancestor (h w : ℕ) (hh : 81 ≤ h) (hw : Odd w)
    (h243 : 243 ∣ 2 ^ h * w - 17)
    (hmod : 2 ^ (h + 2) * w ≡ 68 + 243 * 59803331251148087 [MOD 3 ^ 42]) :
    let k := (2 ^ h * w - 17) / 243
    let B := 10 + 144 * k
    let a := (2 ^ (h + 48) * w - 109401406963712) / 3 ^ 42 - 1
    3 ^ 42 ∣ 2 ^ (h + 48) * w - 109401406963712 ∧ 0 < a ∧
      shortcutStep^[46] a = 2 ^ (h + 2) * w - 1 ∧
      2 ^ (h + 2) * w - 1 = shortcutStep^[2] (9 * B - 1) ∧
      196609 * a ≤ B := by
  intro k B a
  have e2 : 2 ^ (h + 2) * w = 4 * (2 ^ h * w) := by rw [pow_add]; ring
  have e48 : 2 ^ (h + 48) * w = 2 ^ 48 * (2 ^ h * w) := by rw [pow_add]; ring
  have hw1 : 1 ≤ w := hw.pos
  have hX : 2 ^ 81 ≤ 2 ^ h * w :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hh) (Nat.le_mul_of_pos_right _ hw1)
  rw [e2] at hmod
  have hc := core (2 ^ h * w) hX h243 hmod
  show 3 ^ 42 ∣ 2 ^ (h + 48) * w - 109401406963712 ∧
      0 < (2 ^ (h + 48) * w - 109401406963712) / 3 ^ 42 - 1 ∧
      shortcutStep^[46] ((2 ^ (h + 48) * w - 109401406963712) / 3 ^ 42 - 1) =
        2 ^ (h + 2) * w - 1 ∧
      2 ^ (h + 2) * w - 1 = shortcutStep^[2] (9 * (10 + 144 * ((2 ^ h * w - 17) / 243)) - 1) ∧
      196609 * ((2 ^ (h + 48) * w - 109401406963712) / 3 ^ 42 - 1) ≤
        10 + 144 * ((2 ^ h * w - 17) / 243)
  rw [e2, e48]
  exact hc

end FamilyACashedAncestor
