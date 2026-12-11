import Mathlib
import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.SteepRowSmallerReturn

/-!
# Finite Residual4 in the ternary cylinder `3^41 ∣ 32B − 5`

Part lean-af9762a53d3a (task by @DreamingOfClouds, findings n-8e53c4c3a2 §2).
Cylinder `C = {B : B % 144 = 10, 3^41 ∣ 32B − 5} = {b0 + 16·3^41·t}` with
`b0 = 374987994002787147706` (`cylinder`). Witnesses for `TriplingShortAncestorResidual.search_iff`:

* lower: `yL = (2^39 B − 150094721196345041)/3^36`, `T^39 yL = B`, `0 < yL`, `196609 yL ≤ B`;
* upper: `yU = (2^47 (9B−1) − 328257024569141721979)/3^43`, `T^47 yU = 9B − 1`, `0 < yU`,
  `196609 yU ≤ B`.

Hence `fullPair (B/144) = true`, `test4 (B/144) = true` and `¬ Residual4 B` (`not_residual4`, with
the stated hypothesis `2^46 ≤ B`); since `b0 > 2^46` that hypothesis is automatic
(`not_residual4_cylinder`), so `C ∩ Residual4 = ∅` (`cylinder_residual4_empty`).
The affine 39/47-step runs use `SteepRowSmallerReturn.chain`.

Lean by Pandoro5 (Opus 5.5, for @mali).
-/

namespace CollatzConjecture.TernaryCylinder41Residual4
open SteepRowSmallerReturn (chain)

set_option maxRecDepth 100000

theorem lowerRun (t : ℕ) :
    shortcutStep^[39] (1373479001653247 + 2137450604396544 * t) =
      374987994002787147706 + 583567942034732582448 * t := chain 39 _ _ rfl t

theorem upperRun (t : ℕ) :
    shortcutStep^[47] (1446957302153215 + 2251799813685248 * t) =
      3374891946025084329353 + 5252111478312593242032 * t := chain 47 _ _ rfl t

private theorem mod512 {q s P : ℕ} (hP : (331 * P) % 512 = 1) (hs : 512 * q + 315 = P * s) :
    s % 512 = 329 := by
  have h1 : (331 * P * s) % 512 = s % 512 := by
    rw [Nat.mul_mod, hP, one_mul, Nat.mod_mod]
  have h2 : 331 * P * s = 331 * (512 * q + 315) := by rw [mul_assoc, ← hs]
  rw [← h1, h2]
  clear h1 h2 hs hP
  omega

private theorem mod_split {s : ℕ} (h : s % 512 = 329) : s = 329 + 512 * (s / 512) := by
  omega

private theorem e32 {B q : ℕ} (hq : B = 16 * q + 10) : 32 * B - 5 = 512 * q + 315 := by
  omega

private theorem q_solve {q a c t : ℕ} (h : 512 * q + 315 = (512 * a + 315) + 512 * c * t) :
    q = a + c * t :=
  Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 512) (by linarith)

/-- The cylinder is one residue class modulo `16·3^41`. -/
theorem cylinder {B : ℕ} (h144 : B % 144 = 10) (hd : 3^41 ∣ 32 * B - 5) :
    ∃ t, B = 374987994002787147706 + 583567942034732582448 * t := by
  obtain ⟨q, hq⟩ : ∃ q, B = 16 * q + 10 := ⟨B / 16, by clear hd; omega⟩
  rw [e32 hq] at hd
  obtain ⟨s, hs⟩ := hd
  have hm := mod512 (by norm_num) hs
  refine ⟨s / 512, ?_⟩
  have hs2 := mod_split hm
  generalize s / 512 = t at hs2
  subst hs2
  have h3 : 512 * q + 315 = (512 * 23436749625174196731 + 315) + 512 * 36472996377170786403 * t := by
    rw [hs]; ring
  rw [hq, q_solve h3]
  ring

private theorem div_form {a c d y : ℕ} (hd : 0 < d) (e : d * y + c = a) : y = (a - c) / d := by
  rw [← e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hd]

theorem lower_witness {B : ℕ} (h144 : B % 144 = 10) (hd : 3^41 ∣ 32 * B - 5) :
    ∃ y, y = (2^39 * B - 150094721196345041) / 3^36 ∧
      3^36 * y + 150094721196345041 = 2^39 * B ∧
      shortcutStep^[39] y = B ∧ 0 < y ∧ 196609 * y ≤ B := by
  obtain ⟨t, rfl⟩ := cylinder h144 hd
  clear h144 hd
  have e : 3^36 * (1373479001653247 + 2137450604396544 * t) + 150094721196345041 =
      2^39 * (374987994002787147706 + 583567942034732582448 * t) := by ring
  refine ⟨_, div_form (by positivity) e, e, lowerRun t, by omega, by omega⟩

theorem upper_witness {B : ℕ} (h144 : B % 144 = 10) (hd : 3^41 ∣ 32 * B - 5) :
    ∃ y, y = (2^47 * (9 * B - 1) - 328257024569141721979) / 3^43 ∧
      3^43 * y + 328257024569141721979 = 2^47 * (9 * B - 1) ∧
      shortcutStep^[47] y = 9 * B - 1 ∧ 0 < y ∧ 196609 * y ≤ B := by
  obtain ⟨t, rfl⟩ := cylinder h144 hd
  clear h144 hd
  have e9 : 9 * (374987994002787147706 + 583567942034732582448 * t) - 1 =
      3374891946025084329353 + 5252111478312593242032 * t := by omega
  rw [e9]
  have e : 3^43 * (1446957302153215 + 2251799813685248 * t) + 328257024569141721979 =
      2^47 * (3374891946025084329353 + 5252111478312593242032 * t) := by ring
  refine ⟨_, div_form (by positivity) e, e, upperRun t, by omega, by omega⟩

theorem cylinder_large {B : ℕ} (h144 : B % 144 = 10) (hd : 3^41 ∣ 32 * B - 5) :
    2^46 ≤ B := by
  obtain ⟨t, rfl⟩ := cylinder h144 hd
  exact le_trans (by norm_num) (Nat.le_add_right _ _)

theorem fullPair_true {B : ℕ} (h144 : B % 144 = 10) (hd : 3^41 ∣ 32 * B - 5)
    (hB : 2^46 ≤ B) : TriplingFullHorizonResidual.fullPair (B / 144) = true := by
  obtain ⟨yL, -, -, hL, pL, cL⟩ := lower_witness h144 hd
  obtain ⟨yU, -, -, hU, pU, cU⟩ := upper_witness h144 hd
  clear hd
  obtain ⟨k, hk⟩ : ∃ k, B / 144 = k := ⟨_, rfl⟩
  have eB : 10 + 144 * k = B := by clear hB; omega
  have hlog : 46 ≤ B.log2 := (Nat.le_log2 (by clear hB; omega)).mpr hB
  clear hB
  have key : TriplingFullHorizonResidual.fullPair k =
      (TriplingShortAncestorResidual.search (10 + 144 * k) ((10 + 144 * k).log2 + 1) (10 + 144 * k) &&
        TriplingShortAncestorResidual.search (10 + 144 * k) ((10 + 144 * k).log2 + 1)
          (9 * (10 + 144 * k) - 1)) := rfl
  rw [hk, key, eB, Bool.and_eq_true]
  exact ⟨(TriplingShortAncestorResidual.search_iff ..).mpr ⟨yL, 39, pL, cL, by omega, hL⟩,
    (TriplingShortAncestorResidual.search_iff ..).mpr ⟨yU, 47, pU, cU, by omega, hU⟩⟩

theorem test4_true {B : ℕ} (h144 : B % 144 = 10) (hd : 3^41 ∣ 32 * B - 5)
    (hB : 2^46 ≤ B) : TriplingFullHorizonResidual.test4 (B / 144) = true := by
  have key : TriplingFullHorizonResidual.test4 (B / 144) =
      (TriplingSymmetricResidual.test (B / 144) || TriplingFullHorizonResidual.fullPair (B / 144)) :=
    rfl
  rw [key, fullPair_true h144 hd hB, Bool.or_true]

/-- The part's target statement. -/
theorem not_residual4 {B : ℕ} (h144 : B % 144 = 10) (hd : 3^41 ∣ 32 * B - 5)
    (hB : 2^46 ≤ B) : ¬ TriplingFullHorizonResidual.Residual4 B := by
  intro h
  have h' : TriplingFullHorizonResidual.test4 (B / 144) = false := h
  rw [test4_true h144 hd hB] at h'
  exact absurd h' (by decide)

/-- The size hypothesis is automatic on the cylinder. -/
theorem not_residual4_cylinder {B : ℕ} (h144 : B % 144 = 10) (hd : 3^41 ∣ 32 * B - 5) :
    ¬ TriplingFullHorizonResidual.Residual4 B :=
  not_residual4 h144 hd (cylinder_large h144 hd)

theorem cylinder_residual4_empty :
    {B : ℕ | B % 144 = 10 ∧ 3^41 ∣ 32 * B - 5 ∧ TriplingFullHorizonResidual.Residual4 B} = ∅ := by
  ext B
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2, h3⟩
  exact not_residual4_cylinder h1 h2 h3

end CollatzConjecture.TernaryCylinder41Residual4
