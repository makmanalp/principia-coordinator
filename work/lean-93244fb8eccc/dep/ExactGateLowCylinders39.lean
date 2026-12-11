import Collatz.Community.Ledger.ExactGateLowCylinders
import Collatz.Ledger.ShortcutDualFlux

/-!
# Row 303: the whole cylinder `B ≡ -D303 (mod 2^39)` is paid by two smaller row-303 helpers

Formalizes Theorem 2 of `@mali`'s findings note `n-e9b961ae90` (certificate
`cert_303_39.txt`, part `lean-2a96b4716a86`) at the exact common rank
`W = EvenCoverActualParent.W` of `ExactEvenGateCriterion`.

For every `z : ℕ` put
* `B  = 2^39*9*z + 4257269697115` (so `B % 2^39 = 2^39 - D303 % 2^39`, `B % 1152 = 91`),
* `n1 = (3^15*B + 51701239)/2^24 = 2^15*3^17*z + 3641078886859` (`n1 % 1152 = 1099`),
* `n2 = (3^17*B + 1354503599)/2^27 = 2^12*3^19*z + 4096213747723` (`n2 % 1152 = 523`).

All three lie on row 303 with exact price `W x = 81000*x`, and `n1, n2 < B`.  The affine
identities `T^[9] (9*n1-1) = T^[33] (9*B-1)`, `T^[9] n2 = T^[12] n1` and
`T^[12] (9*n2-1) = T^[39] B` (with `T = shortcutStep`) give, from `inv` and
`TriplingAgreementBelowWith W P B`, the chain
`P B ↔ P (9*n2-1) ↔ P n2 ↔ P n1 ↔ P (9*n1-1) ↔ P (9*B-1)`.

The corollary `criterion_without_39` removes the 39-bit cylinder `2^39 ∣ 91+144*i+D303` from
the row-303 clause of `ExactEvenGateCriterion.Remaining`; it contains the 347-, 440-, 468- and
483-bit row-303 cylinders.

The positive-offset forward engine (`PForm`, `prun`) mirrors the `Form` engine of
`ExactGateLowCylinders440` (@deusalter); the price lemma generalizes `price303` of
`ExactGateLowCylinders` (@kelvinleung).
-/

namespace CollatzConjecture.ExactGateLowCylinders39

open Function TriplingNineStackedThree ExactGateLowCylindersOrbit
open EvenCoverActualParent (W)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

/-! ## Exact row-303 price at the three residues `91, 1099, 523 (mod 1152)` -/

private theorem no303_high' {b : ℕ} (h : b % 1152 = 91 ∨ b % 1152 = 1099 ∨ b % 1152 = 523) :
    ¬ 2 ^ 23 ∣ 3 * b - 1 := by
  intro bad
  obtain ⟨m, hm⟩ := (by norm_num : (64 : ℕ) ∣ 2 ^ 23).trans bad
  clear bad
  omega

theorem price303' {b : ℕ} (row : b % 1152 = 91 ∨ b % 1152 = 1099 ∨ b % 1152 = 523) :
    W b = 81000 * b := by
  have form : b = 91 + 144 * (b / 144) := by omega
  have blk : b % 144 = 91 := by omega
  have high := no303_high' row
  have old : ThreeExtendedSkipRank.W b = 81 * b := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨ne,_,_⟩|⟨_,bad⟩|⟨ne,_⟩)
      · exact off (Or.inr (Or.inl blk))
      · omega
      · exact high bad
      · omega), ite_eq_right (by rintro ⟨bad,_,_⟩; omega)]
    conv_lhs => rw [form, residueRank_303, ite_eq_right (by omega)]
    rw [← form]
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩; omega)]
  split <;> rw [old] <;> ring

/-! ## Positive-offset affine forms `2^i * 3^c * z + e` and forward shortcut steps -/

/-- The affine expression `2^i * 3^c * z + e`. -/
structure PForm where
  i : ℕ
  c : ℕ
  e : ℕ
  deriving DecidableEq

def PForm.eval (f : PForm) (z : ℕ) : ℕ := 2 ^ f.i * 3 ^ f.c * z + f.e

def pstep (f : PForm) : Option PForm :=
  if 1 ≤ f.i then
    if f.e % 2 = 0 then some ⟨f.i - 1, f.c, f.e / 2⟩
    else some ⟨f.i - 1, f.c + 1, (3 * f.e + 1) / 2⟩
  else none

def prun : ℕ → PForm → Option PForm
  | 0, f => some f
  | k + 1, f => match pstep f with
    | some g => prun k g
    | none => none

private def U (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private theorem shortcutStep_eq_U (n : ℕ) : shortcutStep n = U n := by
  unfold U
  split_ifs with h
  · exact shortcutStep_eq_iff_dual_parents.mpr (Or.inl (by omega))
  · exact shortcutStep_eq_iff_dual_parents.mpr (Or.inr ⟨by omega, by omega⟩)

private theorem pstep_sound {f g : PForm} (hs : pstep f = some g) (z : ℕ) :
    shortcutStep (f.eval z) = g.eval z := by
  unfold pstep at hs
  split_ifs at hs with hi he
  · simp only [Option.some.injEq] at hs
    subst hs
    have hpow : 2 ^ f.i = 2 * 2 ^ (f.i - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hi]
    unfold PForm.eval
    dsimp only
    rw [hpow]
    have hM : 2 * 2 ^ (f.i - 1) * 3 ^ f.c * z = 2 * (2 ^ (f.i - 1) * 3 ^ f.c * z) := by ring
    rw [hM]
    generalize 2 ^ (f.i - 1) * 3 ^ f.c * z = M
    rw [shortcutStep_eq_U]; unfold U; split_ifs <;> omega
  · simp only [Option.some.injEq] at hs
    subst hs
    have hpow2 : 2 ^ f.i = 2 * 2 ^ (f.i - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hi]
    have hpow3 : 3 ^ (f.c + 1) = 3 * 3 ^ f.c := by rw [pow_succ]; ring
    unfold PForm.eval
    dsimp only
    rw [hpow2, hpow3]
    have h1 : 2 * 2 ^ (f.i - 1) * 3 ^ f.c * z = 2 * (2 ^ (f.i - 1) * 3 ^ f.c * z) := by ring
    have h2 : 2 ^ (f.i - 1) * (3 * 3 ^ f.c) * z = 3 * (2 ^ (f.i - 1) * 3 ^ f.c * z) := by ring
    rw [h1, h2]
    generalize 2 ^ (f.i - 1) * 3 ^ f.c * z = M
    rw [shortcutStep_eq_U]; unfold U; split_ifs <;> omega

private theorem prun_sound :
    ∀ k (f g : PForm), prun k f = some g → ∀ z, shortcutStep^[k] (f.eval z) = g.eval z
  | 0, f, g, h => by
    simp only [prun, Option.some.injEq] at h; subst h
    exact fun _ => rfl
  | k + 1, f, g, h => by
    unfold prun at h
    cases hs : pstep f with
    | none => rw [hs] at h; contradiction
    | some f1 =>
      rw [hs] at h
      intro z
      rw [Function.iterate_succ_apply, pstep_sound hs z, prun_sound k f1 g h z]

private theorem label_iterate {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ k x, P x ↔ P (shortcutStep^[k] x)
  | 0, _ => Iff.rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (label_iterate inv k _)

/-! ## The cylinder and its two helpers -/

/-- The 39-bit row-303 cylinder `B = 2^39*9*z + 4257269697115`. -/
def cylB (z : ℕ) : ℕ := 2 ^ 39 * 9 * z + 4257269697115

/-- First helper `n1 = (3^15*B + 51701239)/2^24`. -/
def help1 (z : ℕ) : ℕ := 2 ^ 15 * 3 ^ 17 * z + 3641078886859

/-- Second helper `n2 = (3^17*B + 1354503599)/2^27`. -/
def help2 (z : ℕ) : ℕ := 2 ^ 12 * 3 ^ 19 * z + 4096213747723

private theorem aff_mod {K c m z : ℕ} (hK : K % m = 0) : (K * z + c) % m = c % m := by
  rw [Nat.add_mod, Nat.mul_mod, hK]; simp

theorem help1_exact (z : ℕ) : 3 ^ 15 * cylB z + 51701239 = 2 ^ 24 * help1 z := by
  unfold cylB help1; ring

theorem help2_exact (z : ℕ) : 3 ^ 17 * cylB z + 1354503599 = 2 ^ 27 * help2 z := by
  unfold cylB help2; ring

theorem help1_div (z : ℕ) : (3 ^ 15 * cylB z + 51701239) / 2 ^ 24 = help1 z := by
  rw [help1_exact]; exact Nat.mul_div_cancel_left _ (by norm_num)

theorem help2_div (z : ℕ) : (3 ^ 17 * cylB z + 1354503599) / 2 ^ 27 = help2 z := by
  rw [help2_exact]; exact Nat.mul_div_cancel_left _ (by norm_num)

theorem cylB_mod1152 (z : ℕ) : cylB z % 1152 = 91 :=
  (aff_mod (by norm_num)).trans (by norm_num)

theorem cylB_mod2pow (z : ℕ) : cylB z % 2 ^ 39 = 408978999899 :=
  (aff_mod (by norm_num)).trans (by norm_num)

theorem help1_mod1152 (z : ℕ) : help1 z % 1152 = 1099 :=
  (aff_mod (by norm_num)).trans (by norm_num)

theorem help2_mod1152 (z : ℕ) : help2 z % 1152 = 523 :=
  (aff_mod (by norm_num)).trans (by norm_num)

theorem help1_mod9 (z : ℕ) : help1 z % 9 = 1 := by
  have := help1_mod1152 z; omega

theorem help2_mod9 (z : ℕ) : help2 z % 9 = 1 := by
  have := help2_mod1152 z; omega

theorem priceB (z : ℕ) : W (cylB z) = 81000 * cylB z :=
  price303' (Or.inl (cylB_mod1152 z))

theorem price1 (z : ℕ) : W (help1 z) = 81000 * help1 z :=
  price303' (Or.inr (Or.inl (help1_mod1152 z)))

theorem price2 (z : ℕ) : W (help2 z) = 81000 * help2 z :=
  price303' (Or.inr (Or.inr (help2_mod1152 z)))

theorem help1_lt (z : ℕ) : help1 z < cylB z :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right z (by norm_num)) (by norm_num)

theorem help2_lt (z : ℕ) : help2 z < cylB z :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right z (by norm_num)) (by norm_num)

theorem W_help1_lt (z : ℕ) : W (help1 z) < W (cylB z) := by
  rw [price1, priceB]; exact Nat.mul_lt_mul_of_pos_left (help1_lt z) (by norm_num)

theorem W_help2_lt (z : ℕ) : W (help2 z) < W (cylB z) := by
  rw [price2, priceB]; exact Nat.mul_lt_mul_of_pos_left (help2_lt z) (by norm_num)

private theorem help1_pos (z : ℕ) : 0 < help1 z :=
  Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left _ _)

private theorem help2_pos (z : ℕ) : 0 < help2 z :=
  Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left _ _)

/-! ## The three affine orbit identities -/

private theorem runB :
    prun 39 ⟨39, 2, 4257269697115⟩ = some ⟨0, 26, 2187114127508⟩ := by decide +kernel
private theorem runN2 :
    prun 12 ⟨12, 21, 36865923729506⟩ = some ⟨0, 26, 2187114127508⟩ := by decide +kernel
private theorem runNB :
    prun 33 ⟨39, 4, 38315427274034⟩ = some ⟨6, 22, 1728090174818⟩ := by decide +kernel
private theorem runN1 :
    prun 9 ⟨15, 19, 32769709981730⟩ = some ⟨6, 22, 1728090174818⟩ := by decide +kernel
private theorem run1 :
    prun 12 ⟨15, 17, 3641078886859⟩ = some ⟨3, 23, 648033815558⟩ := by decide +kernel
private theorem run2 :
    prun 9 ⟨12, 19, 4096213747723⟩ = some ⟨3, 23, 648033815558⟩ := by decide +kernel

private theorem evB (z : ℕ) : (⟨39, 2, 4257269697115⟩ : PForm).eval z = cylB z := by
  unfold PForm.eval cylB; ring

private theorem evNB (z : ℕ) :
    (⟨39, 4, 38315427274034⟩ : PForm).eval z = 9 * cylB z - 1 := by
  have h : 9 * cylB z = 2 ^ 39 * 3 ^ 4 * z + 38315427274034 + 1 := by unfold cylB; ring
  unfold PForm.eval; dsimp only; omega

private theorem ev1 (z : ℕ) : (⟨15, 17, 3641078886859⟩ : PForm).eval z = help1 z := rfl

private theorem evN1 (z : ℕ) :
    (⟨15, 19, 32769709981730⟩ : PForm).eval z = 9 * help1 z - 1 := by
  have h : 9 * help1 z = 2 ^ 15 * 3 ^ 19 * z + 32769709981730 + 1 := by unfold help1; ring
  unfold PForm.eval; dsimp only; omega

private theorem ev2 (z : ℕ) : (⟨12, 19, 4096213747723⟩ : PForm).eval z = help2 z := rfl

private theorem evN2 (z : ℕ) :
    (⟨12, 21, 36865923729506⟩ : PForm).eval z = 9 * help2 z - 1 := by
  have h : 9 * help2 z = 2 ^ 12 * 3 ^ 21 * z + 36865923729506 + 1 := by unfold help2; ring
  unfold PForm.eval; dsimp only; omega

theorem orbit_upper (z : ℕ) :
    shortcutStep^[9] (9 * help1 z - 1) = shortcutStep^[33] (9 * cylB z - 1) := by
  rw [← evN1, ← evNB, prun_sound 9 _ _ runN1 z, prun_sound 33 _ _ runNB z]

theorem orbit_helpers (z : ℕ) : shortcutStep^[9] (help2 z) = shortcutStep^[12] (help1 z) := by
  rw [← ev2, ← ev1, prun_sound 9 _ _ run2 z, prun_sound 12 _ _ run1 z]

theorem orbit_lower (z : ℕ) :
    shortcutStep^[12] (9 * help2 z - 1) = shortcutStep^[39] (cylB z) := by
  rw [← evN2, ← evB, prun_sound 12 _ _ runN2 z, prun_sound 39 _ _ runB z]

/-! ## Payment of the whole 39-bit cylinder -/

/-- Row 303 at depth 39: for every `z`, `B = 2^39*9*z + 4257269697115` satisfies
`P B ↔ P (9*B - 1)` from `inv` and `TriplingAgreementBelowWith W P B`. -/
theorem row303_39_paid (z : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith W P (cylB z)) :
    P (cylB z) ↔ P (9 * cylB z - 1) := by
  have q1 : P (help1 z) ↔ P (9 * help1 z - 1) :=
    below (help1 z) (help1_pos z) (help1_mod9 z) (W_help1_lt z)
  have q2 : P (help2 z) ↔ P (9 * help2 z - 1) :=
    below (help2 z) (help2_pos z) (help2_mod9 z) (W_help2_lt z)
  have a1 : P (cylB z) ↔ P (9 * help2 z - 1) := by
    refine (label_iterate inv 39 _).trans ?_
    rw [← orbit_lower]; exact (label_iterate inv 12 _).symm
  have a2 : P (help2 z) ↔ P (help1 z) := by
    refine (label_iterate inv 9 _).trans ?_
    rw [orbit_helpers]; exact (label_iterate inv 12 _).symm
  have a3 : P (9 * help1 z - 1) ↔ P (9 * cylB z - 1) := by
    refine (label_iterate inv 9 _).trans ?_
    rw [orbit_upper]; exact (label_iterate inv 33 _).symm
  exact a1.trans (q2.symm.trans (a2.trans (q1.trans a3)))

/-! ## Strictly smaller exact global criterion -/

private theorem D303_mod39 : D303 % 549755813888 = 140776813989 := by decide +kernel

private theorem low39 {b : ℕ} (h : (b + D303) % 549755813888 = 0) :
    b % 549755813888 = 408978999899 := by
  rw [Nat.add_mod, D303_mod39] at h
  have hx : b % 549755813888 < 549755813888 := Nat.mod_lt _ (by norm_num)
  generalize b % 549755813888 = x at h hx ⊢
  omega

private theorem crt39 {r : ℕ} (h2 : r % 549755813888 = 408978999899) (h9 : r % 9 = 1)
    (hlt : r < 549755813888 * 9) : r = 4257269697115 := by
  have e := Nat.div_add_mod r 549755813888
  rw [h2] at e
  have ha : r / 549755813888 < 9 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; exact hlt
  generalize r / 549755813888 = a at e ha
  subst e
  interval_cases a <;> revert h9 <;> decide

/-- Any row-303 vertex `b = 91 + 144*i` with `2^39 ∣ b + D303` is a member `cylB z`. -/
theorem eq_cylB_of_dvd {i : ℕ} (hdvd : 2 ^ 39 ∣ 91 + 144 * i + D303) :
    91 + 144 * i = cylB ((91 + 144 * i) / (2 ^ 39 * 9)) := by
  generalize hb : 91 + 144 * i = b at hdvd ⊢
  have hm9 : b % 9 = 1 := by clear hdvd; omega
  clear hb
  have h2pow : (2 : ℕ) ^ 39 = 549755813888 := by norm_num
  unfold cylB
  rw [h2pow] at hdvd ⊢
  have hm2 := low39 (Nat.mod_eq_zero_of_dvd hdvd)
  have hr : b % (549755813888 * 9) = 4257269697115 :=
    crt39 (by rw [Nat.mod_mod_of_dvd b (Dvd.intro 9 rfl)]; exact hm2)
      (by rw [Nat.mod_mod_of_dvd b (Dvd.intro_left 549755813888 rfl)]; exact hm9)
      (Nat.mod_lt _ (by norm_num))
  have := Nat.div_add_mod b (549755813888 * 9)
  rw [hr] at this
  exact this.symm

/-- `ExactEvenGateCriterion.Remaining` with the 39-bit row-303 cylinder removed. -/
def RemainingWithout39 (P : ℕ → Prop) : Prop :=
  (∀ k, ¬ 2 ^ 19 ∣ 56 + 72 * k → ¬ ExactEvenGateCriterion.accepts (244 + 288 * k) →
    TriplingAgreementBelowWith W P (244 + 288 * k) →
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
  (∀ i, ¬ 2 ^ 23 ∣ 272 + 432 * i → ¬ ExactEvenGateCriterion.accepts (91 + 144 * i) →
    ¬ 2 ^ 39 ∣ (91 + 144 * i + D303) →
    TriplingAgreementBelowWith W P (91 + 144 * i) →
    (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
  (∀ h, ¬ ((2 ^ 22 ∣ 46 + 162 * h) ∨ (2 ^ 61 ∣ 56 + 216 * h) ∨
      (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19)) →
    ¬ ExactEvenGateCriterion.accepts (82 + 288 * h) →
    TriplingAgreementBelowWith W P (82 + 288 * h) →
    (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))

/-- Global residue agreement at `W` reduces exactly to `RemainingWithout39`. -/
theorem criterion_without_39 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔ RemainingWithout39 P := by
  rw [ExactEvenGateCriterion.criterion inv]
  constructor
  · rintro ⟨h224, h303, h314⟩
    exact ⟨h224, fun i h1 h2 _ => h303 i h1 h2, h314⟩
  · rintro ⟨h224, h303, h314⟩
    refine ⟨h224, fun i h1 h2 below => ?_, h314⟩
    by_cases hdvd : 2 ^ 39 ∣ (91 + 144 * i + D303)
    · have hB := eq_cylB_of_dvd hdvd
      rw [hB] at below ⊢
      exact row303_39_paid _ inv below
    · exact h303 i h1 h2 hdvd below

end CollatzConjecture.ExactGateLowCylinders39

#print axioms CollatzConjecture.ExactGateLowCylinders39.row303_39_paid
#print axioms CollatzConjecture.ExactGateLowCylinders39.criterion_without_39
