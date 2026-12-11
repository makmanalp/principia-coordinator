import Collatz.Community.Ledger.ExactGateLowCylinders
import Collatz.Ledger.ShortcutDualFlux

/-! # Paying the 440-bit cylinders on rows 303 and 314 via the five-descent word

Formalizes Theorem B (`a = 440`, and all sub-cylinders `a ≥ 440` including `441..467`) from
`@mali`'s findings note `n-52e730dfe8` (part `lean-966dfbc22295`), at the exact common rank
`W = EvenCoverActualParent.W` of `ExactEvenGateCriterion`.

## Reusable engine
We model affine forms `2^i * 3^c * z - d` (`Form`) together with the four exact label-preserving
moves (`Move`):
* `F k`: `k` forward shortcut steps `T`, preserving `d < 2^i * 3^c`.
* `E`: one backward even step `(i+1, c, 2d)`.
* `O`: one backward odd step `(i+1, c-1, (2d+1)/3)` when `1 ≤ c` and `d % 3 = 1`.
* `N`: ninefold descent `(i, c-2, (d-1)/9)` when `4 ≤ c`, `d % 81 = 73`, `0 < (d-1)/9`, and
  `multiplier * (2^i * 3^(c-2)) + tariff * D ≤ tariff * 2^a`, using `TriplingAgreementBelowWith W P B`
  and `EvenCoverActualParent.cap`.

## Main results
* `row303_440_paid`: for `z ≥ 1` with `z % 9 = 7` and `B = 2^440 * z - D303`, we have
  `B % 1152 = 91`, `W B = 81000 * B`, and `P B ↔ P (9 * B - 1)` from `inv` and
  `TriplingAgreementBelowWith W P B`.
* `row314_440_paid`: for `z ≥ 1` with `z % 9 = 7` and `B = 2^440 * z - D314`, we have
  `B % 1152 = 82`, `W B = 243000 * B`, and `P B ↔ P (9 * B - 1)` from `inv` and
  `TriplingAgreementBelowWith W P B`.
* `row303_ge440_paid`, `row314_ge440_paid`: immediate sub-cylinder consequences for every depth
  `a ≥ 440` (including `441..467` and `468+`).
* `criterion_without_440`: replaces `ExactEvenGateCriterion.Remaining` with the strictly smaller
  obligation `RemainingWithout440`, excluding `2^440 ∣ (91 + 144*i + D303)` on row 303 and
  `2^440 ∣ (82 + 288*h + D314)` on row 314.
-/

namespace CollatzConjecture.ExactGateLowCylinders440

open Function TriplingNineStackedThree ExactGateLowCylindersOrbit
open EvenCoverActualParent (W multiplier wallet cap)
open ExactEvenGatePrice (rate last)
open private price303 price314 from Collatz.Community.Ledger.ExactGateLowCylinders

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

/-- Exact continuous wallet fee `rate * 196609 = CommonRankParentTail.budget / 152`. -/
def fee : ℕ := rate * 196609

/-- The 440-bit cylinder on row 303. -/
def cyl303 (z : ℕ) : ℕ := input D303 440 z

/-- The 440-bit cylinder on row 314. -/
def cyl314 (z : ℕ) : ℕ := input D314 440 z

/-! ## Affine form engine -/

/-- Represents the affine expression `2^i * 3^c * z - d`. -/
structure Form where
  i : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr

def Form.eval (f : Form) (z : ℕ) : ℕ := 2 ^ f.i * 3 ^ f.c * z - f.d

def Form.valid (f : Form) : Prop := f.d < 2 ^ f.i * 3 ^ f.c

inductive Move where
  | F (k : ℕ)
  | E
  | O
  | N
  deriving DecidableEq, Repr

def stepF1 (f : Form) : Option Form :=
  if 1 ≤ f.i then
    if f.d % 2 = 0 then some ⟨f.i - 1, f.c, f.d / 2⟩
    else some ⟨f.i - 1, f.c + 1, (3 * f.d - 1) / 2⟩
  else none

def runF : ℕ → Form → Option Form
  | 0, f => some f
  | k + 1, f => match stepF1 f with
    | some f' => runF k f'
    | none => none

def execMove (capVal penVal : ℕ) (m : Move) (f : Form) : Option Form :=
  match m with
  | .F k => runF k f
  | .E => some ⟨f.i + 1, f.c, 2 * f.d⟩
  | .O =>
    if 1 ≤ f.c ∧ f.d % 3 = 1 then some ⟨f.i + 1, f.c - 1, (2 * f.d + 1) / 3⟩
    else none
  | .N =>
    let d' := (f.d - 1) / 9
    if 4 ≤ f.c ∧ f.d % 81 = 73 ∧ 0 < d' ∧
        multiplier * (2 ^ f.i * 3 ^ (f.c - 2)) + penVal ≤ capVal then
      some ⟨f.i, f.c - 2, d'⟩
    else none

def execWord (capVal penVal : ℕ) : List Move → Form → Option Form
  | [], f => some f
  | m :: ms, f => match execMove capVal penVal m f with
    | some f' => execWord capVal penVal ms f'
    | none => none

/-! ## Local shortcut helper and soundness of each move -/

private def U (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private theorem shortcutStep_eq_U (n : ℕ) : shortcutStep n = U n := by
  unfold U
  split_ifs with h
  · exact shortcutStep_eq_iff_dual_parents.mpr (Or.inl (by omega))
  · exact shortcutStep_eq_iff_dual_parents.mpr (Or.inr ⟨by omega, by omega⟩)

private theorem form_lt_mul {f : Form} (hv : f.valid) {z : ℕ} (hz : 1 ≤ z) :
    f.d < 2 ^ f.i * 3 ^ f.c * z :=
  lt_of_lt_of_le hv (Nat.le_mul_of_pos_right _ (by omega))

private theorem form_pos {f : Form} (hv : f.valid) {z : ℕ} (hz : 1 ≤ z) : 0 < f.eval z := by
  have h := form_lt_mul hv hz
  unfold Form.eval; omega

private theorem stepF1_sound {f f' : Form} (hv : f.valid) (hs : stepF1 f = some f') :
    f'.valid ∧ ∀ z, 1 ≤ z → shortcutStep (f.eval z) = f'.eval z := by
  unfold stepF1 at hs
  split_ifs at hs with hi heven
  · simp only [Option.some.injEq] at hs
    subst hs
    have hpow : 2 ^ f.i = 2 * 2 ^ (f.i - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hi]
    refine ⟨?_, fun z hz => ?_⟩
    · unfold Form.valid at hv ⊢
      dsimp only
      rw [hpow, mul_assoc] at hv
      omega
    · unfold Form.eval
      dsimp only
      have hlt := form_lt_mul hv hz
      rw [hpow] at hlt ⊢
      have hM : 2 * 2 ^ (f.i - 1) * 3 ^ f.c * z = 2 * (2 ^ (f.i - 1) * 3 ^ f.c * z) := by ring
      rw [hM] at hlt ⊢
      generalize 2 ^ (f.i - 1) * 3 ^ f.c * z = M at hlt ⊢
      rw [shortcutStep_eq_U]; unfold U; split_ifs <;> omega
  · simp only [Option.some.injEq] at hs
    subst hs
    have hpow2 : 2 ^ f.i = 2 * 2 ^ (f.i - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hi]
    have hpow3 : 3 ^ (f.c + 1) = 3 * 3 ^ f.c := by rw [pow_succ]; ring
    refine ⟨?_, fun z hz => ?_⟩
    · unfold Form.valid at hv ⊢
      dsimp only
      rw [hpow2] at hv
      rw [hpow3]
      have h1 : 2 * 2 ^ (f.i - 1) * 3 ^ f.c = 2 * (2 ^ (f.i - 1) * 3 ^ f.c) := by ring
      have h2 : 2 ^ (f.i - 1) * (3 * 3 ^ f.c) = 3 * (2 ^ (f.i - 1) * 3 ^ f.c) := by ring
      rw [h1] at hv; rw [h2]
      generalize 2 ^ (f.i - 1) * 3 ^ f.c = M at hv ⊢
      omega
    · unfold Form.eval
      dsimp only
      have hlt := form_lt_mul hv hz
      rw [hpow2] at hlt ⊢
      rw [hpow3]
      have h1 : 2 * 2 ^ (f.i - 1) * 3 ^ f.c * z = 2 * (2 ^ (f.i - 1) * 3 ^ f.c * z) := by ring
      have h2 : 2 ^ (f.i - 1) * (3 * 3 ^ f.c) * z = 3 * (2 ^ (f.i - 1) * 3 ^ f.c * z) := by ring
      rw [h1] at hlt ⊢; rw [h2]
      generalize 2 ^ (f.i - 1) * 3 ^ f.c * z = M at hlt ⊢
      rw [shortcutStep_eq_U]; unfold U; split_ifs <;> omega

private theorem runF_sound :
    ∀ k (f f' : Form), f.valid → runF k f = some f' →
      f'.valid ∧ ∀ z, 1 ≤ z → shortcutStep^[k] (f.eval z) = f'.eval z
  | 0, f, f', hv, h => by
    simp only [runF, Option.some.injEq] at h; subst h
    exact ⟨hv, fun _ _ => rfl⟩
  | k + 1, f, f', hv, h => by
    unfold runF at h
    cases hs : stepF1 f with
    | none => rw [hs] at h; contradiction
    | some f1 =>
      rw [hs] at h
      obtain ⟨hv1, hstep1⟩ := stepF1_sound hv hs
      obtain ⟨hv', hrest⟩ := runF_sound k f1 f' hv1 h
      refine ⟨hv', fun z hz => ?_⟩
      rw [Function.iterate_succ_apply, hstep1 z hz, hrest z hz]

private theorem label_iterate {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ k x, P x ↔ P (shortcutStep^[k] x)
  | 0, _ => Iff.rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (label_iterate inv k _)

private theorem coeff_price_lt {C A tariff D a z d : ℕ}
    (hC : 0 < C) (hz : 1 ≤ z) (hd : 0 < d) (hdlt : d < A * z)
    (hbound : C * A + tariff * D ≤ tariff * 2 ^ a) :
    C * (A * z - d) < tariff * (2 ^ a * z - D) := by
  have h1 : C * (A * z - d) < C * (A * z) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hC
  have h2 : C * (A * z) + tariff * D ≤ tariff * (2 ^ a * z) := by
    have hDz : tariff * D ≤ tariff * D * z := Nat.le_mul_of_pos_right _ (by omega)
    have hmul : (C * A + tariff * D) * z ≤ (tariff * 2 ^ a) * z :=
      Nat.mul_le_mul_right z hbound
    calc
      C * (A * z) + tariff * D ≤ C * A * z + tariff * D * z := by
        rw [Nat.mul_assoc]; exact Nat.add_le_add_left hDz _
      _ = (C * A + tariff * D) * z := by ring
      _ ≤ (tariff * 2 ^ a) * z := hmul
      _ = tariff * (2 ^ a * z) := by ring
  have h3 : tariff * (2 ^ a * z - D) = tariff * (2 ^ a * z) - tariff * D :=
    Nat.mul_sub tariff (2 ^ a * z) D
  rw [h3]
  omega

private theorem coeff_price_le {C A tariff D a z d : ℕ}
    (hz : 1 ≤ z) (hbound : C * A + tariff * D ≤ tariff * 2 ^ a) :
    C * (A * z - d) ≤ tariff * (2 ^ a * z - D) := by
  have h1 : C * (A * z - d) ≤ C * (A * z) := Nat.mul_le_mul_left C (Nat.sub_le _ _)
  have h2 : C * (A * z) + tariff * D ≤ tariff * (2 ^ a * z) := by
    have hDz : tariff * D ≤ tariff * D * z := Nat.le_mul_of_pos_right _ (by omega)
    have hmul : (C * A + tariff * D) * z ≤ (tariff * 2 ^ a) * z :=
      Nat.mul_le_mul_right z hbound
    calc
      C * (A * z) + tariff * D ≤ C * A * z + tariff * D * z := by
        rw [Nat.mul_assoc]; exact Nat.add_le_add_left hDz _
      _ = (C * A + tariff * D) * z := by ring
      _ ≤ (tariff * 2 ^ a) * z := hmul
      _ = tariff * (2 ^ a * z) := by ring
  have h3 : tariff * (2 ^ a * z - D) = tariff * (2 ^ a * z) - tariff * D :=
    Nat.mul_sub tariff (2 ^ a * z) D
  rw [h3]
  omega

private theorem execMove_sound {tariff D a z : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (hz : 1 ≤ z)
    (hW : W (input D a z) = tariff * input D a z)
    (below : TriplingAgreementBelowWith W P (input D a z))
    {m : Move} {f f' : Form} (hv : f.valid)
    (hm : execMove (tariff * 2 ^ a) (tariff * D) m f = some f') :
    f'.valid ∧ (P (f.eval z) ↔ P (f'.eval z)) := by
  cases m with
  | F k =>
    obtain ⟨hv', hiter⟩ := runF_sound k f f' hv hm
    exact ⟨hv', by rw [← hiter z hz]; exact label_iterate inv k (f.eval z)⟩
  | E =>
    simp only [execMove, Option.some.injEq] at hm
    subst hm
    have hpow2 : 2 ^ (f.i + 1) = 2 * 2 ^ f.i := by rw [pow_succ]; ring
    have hv' : (⟨f.i + 1, f.c, 2 * f.d⟩ : Form).valid := by
      unfold Form.valid at hv ⊢
      dsimp only
      rw [hpow2, mul_assoc]; omega
    have hstep : shortcutStep ((⟨f.i + 1, f.c, 2 * f.d⟩ : Form).eval z) = f.eval z := by
      unfold Form.eval
      dsimp only
      have hlt := form_lt_mul hv hz
      rw [hpow2]
      have hM : 2 * 2 ^ f.i * 3 ^ f.c * z = 2 * (2 ^ f.i * 3 ^ f.c * z) := by ring
      rw [hM]
      generalize 2 ^ f.i * 3 ^ f.c * z = M at hlt ⊢
      rw [shortcutStep_eq_U]; unfold U; split_ifs <;> omega
    exact ⟨hv', by rw [← hstep]; exact (inv _).symm⟩
  | O =>
    unfold execMove at hm
    split_ifs at hm with hcond
    · simp only [Option.some.injEq] at hm
      subst hm
      obtain ⟨hc1, hd3⟩ := hcond
      have hpow2 : 2 ^ (f.i + 1) = 2 * 2 ^ f.i := by rw [pow_succ]; ring
      have hpow3 : 3 ^ f.c = 3 * 3 ^ (f.c - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hc1]
      have hv' : (⟨f.i + 1, f.c - 1, (2 * f.d + 1) / 3⟩ : Form).valid := by
        unfold Form.valid at hv ⊢
        dsimp only
        rw [hpow3] at hv
        rw [hpow2]
        have h1 : 2 ^ f.i * (3 * 3 ^ (f.c - 1)) = 3 * (2 ^ f.i * 3 ^ (f.c - 1)) := by ring
        have h2 : 2 * 2 ^ f.i * 3 ^ (f.c - 1) = 2 * (2 ^ f.i * 3 ^ (f.c - 1)) := by ring
        rw [h1] at hv; rw [h2]
        generalize 2 ^ f.i * 3 ^ (f.c - 1) = M at hv ⊢
        omega
      have hstep : shortcutStep ((⟨f.i + 1, f.c - 1, (2 * f.d + 1) / 3⟩ : Form).eval z) = f.eval z := by
        unfold Form.eval
        dsimp only
        have hlt := form_lt_mul hv hz
        rw [hpow3] at hlt ⊢
        rw [hpow2]
        have h1 : 2 ^ f.i * (3 * 3 ^ (f.c - 1)) * z = 3 * (2 ^ f.i * 3 ^ (f.c - 1) * z) := by ring
        have h2 : 2 * 2 ^ f.i * 3 ^ (f.c - 1) * z = 2 * (2 ^ f.i * 3 ^ (f.c - 1) * z) := by ring
        rw [h1] at hlt ⊢; rw [h2]
        generalize 2 ^ f.i * 3 ^ (f.c - 1) * z = M at hlt ⊢
        rw [shortcutStep_eq_U]; unfold U; split_ifs <;> omega
      exact ⟨hv', by rw [← hstep]; exact (inv _).symm⟩
  | N =>
    unfold execMove at hm
    dsimp only at hm
    split_ifs at hm with hcond
    simp only [Option.some.injEq] at hm
    subst hm
    obtain ⟨hc4, hd81, hdpos, hbound⟩ := hcond
    have hpow3 : 3 ^ f.c = 9 * 3 ^ (f.c - 2) := by
      calc 3 ^ f.c = 3 ^ ((f.c - 2) + 2) := by rw [Nat.sub_add_cancel (by omega)]
        _ = 9 * 3 ^ (f.c - 2) := by rw [pow_add]; ring
    have hpow3' : 3 ^ (f.c - 2) = 9 * 3 ^ (f.c - 4) := by
      calc 3 ^ (f.c - 2) = 3 ^ ((f.c - 4) + 2) := by congr 1; omega
        _ = 9 * 3 ^ (f.c - 4) := by rw [pow_add]; ring
    let f' : Form := ⟨f.i, f.c - 2, (f.d - 1) / 9⟩
    have hv' : f'.valid := by
      unfold Form.valid at hv ⊢
      dsimp only [f']
      rw [hpow3] at hv
      have h1 : 2 ^ f.i * (9 * 3 ^ (f.c - 2)) = 9 * (2 ^ f.i * 3 ^ (f.c - 2)) := by ring
      rw [h1] at hv
      omega
    have hpos : 0 < f'.eval z := form_pos hv' hz
    have hmod9 : f'.eval z % 9 = 1 := by
      have hlt : (f.d - 1) / 9 < 2 ^ f.i * 3 ^ (f.c - 2) * z := form_lt_mul hv' hz
      change (2 ^ f.i * 3 ^ (f.c - 2) * z - (f.d - 1) / 9) % 9 = 1
      rw [hpow3'] at hlt ⊢
      have h1 : 2 ^ f.i * (9 * 3 ^ (f.c - 4)) * z = 9 * (2 ^ f.i * 3 ^ (f.c - 4) * z) := by ring
      rw [h1] at hlt ⊢
      generalize 2 ^ f.i * 3 ^ (f.c - 4) * z = M at hlt ⊢
      omega
    have hnine : 9 * f'.eval z - 1 = f.eval z := by
      have hlt : (f.d - 1) / 9 < 2 ^ f.i * 3 ^ (f.c - 2) * z := form_lt_mul hv' hz
      change 9 * (2 ^ f.i * 3 ^ (f.c - 2) * z - (f.d - 1) / 9) - 1 = 2 ^ f.i * 3 ^ f.c * z - f.d
      rw [hpow3]
      have h1 : 2 ^ f.i * (9 * 3 ^ (f.c - 2)) * z = 9 * (2 ^ f.i * 3 ^ (f.c - 2) * z) := by ring
      rw [h1, Nat.mul_sub]
      generalize 2 ^ f.i * 3 ^ (f.c - 2) * z = M at hlt ⊢
      omega
    have hWlt : W (f'.eval z) < W (input D a z) := by
      have hmulpos : 0 < multiplier := by decide
      have hlt_cap := coeff_price_lt hmulpos hz hdpos (form_lt_mul hv' hz) hbound
      calc
        W (f'.eval z) ≤ multiplier * f'.eval z := cap _
        _ < tariff * (2 ^ a * z - D) := hlt_cap
        _ = W (input D a z) := hW.symm
    have hQ := below (f'.eval z) hpos hmod9 hWlt
    rw [hnine] at hQ
    exact ⟨hv', hQ.symm⟩

private theorem execWord_sound {tariff D a z : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (hz : 1 ≤ z)
    (hW : W (input D a z) = tariff * input D a z)
    (below : TriplingAgreementBelowWith W P (input D a z)) :
    ∀ (ms : List Move) (f f' : Form), f.valid →
      execWord (tariff * 2 ^ a) (tariff * D) ms f = some f' →
      f'.valid ∧ (P (f.eval z) ↔ P (f'.eval z))
  | [], f, f', hv, h => by
    simp only [execWord, Option.some.injEq] at h; subst h
    exact ⟨hv, Iff.rfl⟩
  | m :: ms, f, f', hv, h => by
    unfold execWord at h
    cases hm : execMove (tariff * 2 ^ a) (tariff * D) m f with
    | none => rw [hm] at h; contradiction
    | some f1 =>
      rw [hm] at h
      obtain ⟨hv1, hiff1⟩ := execMove_sound inv hz hW below hv hm
      obtain ⟨hv', hiff2⟩ := execWord_sound inv hz hW below ms f1 f' hv1 h
      exact ⟨hv', hiff1.trans hiff2⟩

private theorem wallet_of_fee {B x : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P B)
    (pos : 0 < x) (cash : fee * x ≤ W B) : P x ↔ P 1 := by
  apply wallet inv below pos
  rw [ExactEvenGatePrice.exact pos]
  have hrate : 0 < rate := by decide
  calc
    rate * last x < rate * (196609 * x) :=
      Nat.mul_lt_mul_of_pos_left (ExactEvenGatePrice.maximum pos).1 hrate
    _ = fee * x := (Nat.mul_assoc rate 196609 x).symm
    _ ≤ W B := cash

/-! ## The five-descent word and concrete 440-bit certificates -/

/-- The 440-bit five-descent word from `@mali` note `n-52e730dfe8`. -/
def word440 : List Move :=
  [ .F 440, .E, .E, .O, .N,
    .F 2, .N,
    .E, .O, .E, .E, .E, .E, .E, .O, .E, .O, .N,
    .F 11, .O, .E, .E, .E, .E, .E, .O, .O, .O, .E, .O, .E, .O, .E, .E, .N,
    .F 7, .E, .E, .O, .O, .O, .E, .E, .N,
    .F 5, .O, .O ]

private theorem row303_easy_run :
    runF 347 ⟨440, 0, D303⟩ = some ⟨93, 160, 44⟩ := by decide +kernel

private theorem row303_hard_run :
    execWord (81000 * 2 ^ 440) (81000 * D303) word440 ⟨440, 2, 9 * D303 + 1⟩ =
      some ⟨12, 211, 41⟩ := by decide +kernel

private theorem row314_easy_run :
    runF 347 ⟨440, 2, 9 * D314 + 1⟩ = some ⟨93, 161, 44⟩ := by decide +kernel

private theorem row314_hard_run :
    execWord (243000 * 2 ^ 440) (243000 * D314) word440 ⟨440, 0, D314⟩ =
      some ⟨12, 212, 41⟩ := by decide +kernel

private theorem D303_small : D303 < 2 ^ 440 := by decide +kernel
private theorem D303_9_small : 9 * D303 + 1 < 2 ^ 440 * 3 ^ 2 := by decide +kernel
private theorem D314_small : D314 < 2 ^ 440 := by decide +kernel
private theorem D314_9_small : 9 * D314 + 1 < 2 ^ 440 * 3 ^ 2 := by decide +kernel

private theorem fee_303_easy : fee * (2 ^ 93 * 3 ^ 160) + 81000 * D303 ≤ 81000 * 2 ^ 440 := by
  decide +kernel

private theorem fee_303_hard : fee * (2 ^ 12 * 3 ^ 211) + 81000 * D303 ≤ 81000 * 2 ^ 440 := by
  decide +kernel

private theorem fee_314_easy : fee * (2 ^ 93 * 3 ^ 161) + 243000 * D314 ≤ 243000 * 2 ^ 440 := by
  decide +kernel

private theorem fee_314_hard : fee * (2 ^ 12 * 3 ^ 212) + 243000 * D314 ≤ 243000 * 2 ^ 440 := by
  decide +kernel

/-! ## Residue and rank lemmas at depth 440 -/

private theorem phase440 {d z b : ℕ} (res : z % 9 = 7) (small : d ≤ 2 ^ 440 * 7)
    (head : (2 ^ 440 * 7 - d) % 1152 = b) : input d 440 z % 1152 = b := by
  have f : z = 7 + 9 * (z / 9) := by omega
  have e : input d 440 z = (2 ^ 440 * 7 - d) + (2 ^ 440 * 9) * (z / 9) := by
    unfold input
    conv_lhs => rw [f, Nat.mul_add, ← Nat.mul_assoc]
    omega
  rw [e, Nat.add_mod, Nat.mul_mod, head,
    show (2 : ℕ) ^ 440 * 9 % 1152 = 0 by decide +kernel]
  have hb : b < 1152 := head ▸ Nat.mod_lt _ (by decide)
  simp [Nat.mod_eq_of_lt hb]

theorem row303_mod1152 {z : ℕ} (r : z % 9 = 7) : cyl303 z % 1152 = 91 :=
  phase440 r (by decide +kernel) (by decide +kernel)

theorem row314_mod1152 {z : ℕ} (r : z % 9 = 7) : cyl314 z % 1152 = 82 :=
  phase440 r (by decide +kernel) (by decide +kernel)

theorem row303_price {z : ℕ} (r : z % 9 = 7) : W (cyl303 z) = 81000 * cyl303 z :=
  price303 (row303_mod1152 r)

theorem row314_price {z : ℕ} (r : z % 9 = 7) : W (cyl314 z) = 243000 * cyl314 z :=
  price314 (row314_mod1152 r)

/-! ## Main 440-bit payment theorems -/

/-- Row 303 at depth 440: for every `z ≥ 1` with `z % 9 = 7`, `B = 2^440 * z - D303` satisfies
`P B ↔ P (9 * B - 1)` from `inv` and `TriplingAgreementBelowWith W P B`. -/
theorem row303_440_paid {z : ℕ} (hz : 1 ≤ z) (r : z % 9 = 7) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (cyl303 z)) :
    P (cyl303 z) ↔ P (9 * cyl303 z - 1) := by
  have hD : D303 ≤ 2 ^ 440 * z :=
    (Nat.le_of_lt D303_small).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hW : W (cyl303 z) = 81000 * cyl303 z := row303_price r
  -- Lower arm (easy): 347 forward steps
  have hv_lo0 : (⟨440, 0, D303⟩ : Form).valid := by
    unfold Form.valid; simpa using D303_small
  obtain ⟨hv_lo1, hlo_iter⟩ := runF_sound 347 _ _ hv_lo0 row303_easy_run
  have hlo_eval : (⟨440, 0, D303⟩ : Form).eval z = cyl303 z := by
    unfold Form.eval cyl303 input; simp
  have hlo_pay : fee * (⟨93, 160, 44⟩ : Form).eval z ≤ W (cyl303 z) := by
    rw [hW]; unfold Form.eval cyl303 input
    exact coeff_price_le hz fee_303_easy
  have hlo_1 : P (cyl303 z) ↔ P 1 := by
    rw [← hlo_eval]
    exact (label_iterate inv 347 _).trans
      (by rw [hlo_iter z hz]; exact wallet_of_fee inv below (form_pos hv_lo1 hz) hlo_pay)
  -- Upper arm (hard): five-descent word
  have hv_hi0 : (⟨440, 2, 9 * D303 + 1⟩ : Form).valid := D303_9_small
  obtain ⟨hv_hi1, hhi_word⟩ := execWord_sound inv hz hW below word440 _ _ hv_hi0 row303_hard_run
  have hhi_eval : (⟨440, 2, 9 * D303 + 1⟩ : Form).eval z = 9 * cyl303 z - 1 := by
    unfold Form.eval cyl303 input; dsimp only
    have hmul : 2 ^ 440 * 3 ^ 2 * z = 9 * (2 ^ 440 * z) := by ring
    rw [hmul, Nat.mul_sub]
    generalize 2 ^ 440 * z = M at hD ⊢
    omega
  have hhi_pay : fee * (⟨12, 211, 41⟩ : Form).eval z ≤ W (cyl303 z) := by
    rw [hW]; unfold Form.eval cyl303 input
    exact coeff_price_le hz fee_303_hard
  have hhi_1 : P (9 * cyl303 z - 1) ↔ P 1 := by
    rw [← hhi_eval]
    exact hhi_word.trans (wallet_of_fee inv below (form_pos hv_hi1 hz) hhi_pay)
  exact hlo_1.trans hhi_1.symm

/-- Row 314 at depth 440: for every `z ≥ 1` with `z % 9 = 7`, `B = 2^440 * z - D314` satisfies
`P B ↔ P (9 * B - 1)` from `inv` and `TriplingAgreementBelowWith W P B`. -/
theorem row314_440_paid {z : ℕ} (hz : 1 ≤ z) (r : z % 9 = 7) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (cyl314 z)) :
    P (cyl314 z) ↔ P (9 * cyl314 z - 1) := by
  have hD : D314 ≤ 2 ^ 440 * z :=
    (Nat.le_of_lt D314_small).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hW : W (cyl314 z) = 243000 * cyl314 z := row314_price r
  -- Upper arm (easy): 347 forward steps
  have hv_hi0 : (⟨440, 2, 9 * D314 + 1⟩ : Form).valid := D314_9_small
  obtain ⟨hv_hi1, hhi_iter⟩ := runF_sound 347 _ _ hv_hi0 row314_easy_run
  have hhi_eval : (⟨440, 2, 9 * D314 + 1⟩ : Form).eval z = 9 * cyl314 z - 1 := by
    unfold Form.eval cyl314 input; dsimp only
    have hmul : 2 ^ 440 * 3 ^ 2 * z = 9 * (2 ^ 440 * z) := by ring
    rw [hmul, Nat.mul_sub]
    generalize 2 ^ 440 * z = M at hD ⊢
    omega
  have hhi_pay : fee * (⟨93, 161, 44⟩ : Form).eval z ≤ W (cyl314 z) := by
    rw [hW]; unfold Form.eval cyl314 input
    exact coeff_price_le hz fee_314_easy
  have hhi_1 : P (9 * cyl314 z - 1) ↔ P 1 := by
    rw [← hhi_eval]
    exact (label_iterate inv 347 _).trans
      (by rw [hhi_iter z hz]; exact wallet_of_fee inv below (form_pos hv_hi1 hz) hhi_pay)
  -- Lower arm (hard): five-descent word
  have hv_lo0 : (⟨440, 0, D314⟩ : Form).valid := by
    unfold Form.valid; simpa using D314_small
  obtain ⟨hv_lo1, hlo_word⟩ := execWord_sound inv hz hW below word440 _ _ hv_lo0 row314_hard_run
  have hlo_eval : (⟨440, 0, D314⟩ : Form).eval z = cyl314 z := by
    unfold Form.eval cyl314 input; simp
  have hlo_pay : fee * (⟨12, 212, 41⟩ : Form).eval z ≤ W (cyl314 z) := by
    rw [hW]; unfold Form.eval cyl314 input
    exact coeff_price_le hz fee_314_hard
  have hlo_1 : P (cyl314 z) ↔ P 1 := by
    rw [← hlo_eval]
    exact hlo_word.trans (wallet_of_fee inv below (form_pos hv_lo1 hz) hlo_pay)
  exact hlo_1.trans hhi_1.symm

/-! ## Sub-cylinders for all depths `a ≥ 440` (including `441..467` and `468+`) -/

theorem row303_ge440_paid {a z : ℕ} (ha : 440 ≤ a) (hz : 1 ≤ z)
    (r : (2 ^ (a - 440) * z) % 9 = 7) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (input D303 a z)) :
    P (input D303 a z) ↔ P (9 * input D303 a z - 1) := by
  have heq : input D303 a z = cyl303 (2 ^ (a - 440) * z) := by
    unfold cyl303; unfold input
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le ha]
  rw [heq] at below ⊢
  exact row303_440_paid (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) r inv below

theorem row314_ge440_paid {a z : ℕ} (ha : 440 ≤ a) (hz : 1 ≤ z)
    (r : (2 ^ (a - 440) * z) % 9 = 7) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (input D314 a z)) :
    P (input D314 a z) ↔ P (9 * input D314 a z - 1) := by
  have heq : input D314 a z = cyl314 (2 ^ (a - 440) * z) := by
    unfold cyl314; unfold input
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le ha]
  rw [heq] at below ⊢
  exact row314_440_paid (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) r inv below

/-! ## Strictly smaller exact global criterion -/

private theorem z_mod9_of_row303 {z : ℕ} (hz : 1 ≤ z) (h91 : cyl303 z % 144 = 91) :
    z % 9 = 7 := by
  have hD : D303 ≤ 2 ^ 440 * z :=
    (Nat.le_of_lt D303_small).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hmod9 : (2 ^ 440 * z) % 9 = (cyl303 z + D303) % 9 := by
    unfold cyl303 input; rw [Nat.sub_add_cancel hD]
  have h1 : cyl303 z % 9 = 1 := by omega
  have h2 : D303 % 9 = 0 := by decide
  have h3 : (2 ^ 440) % 9 = 4 := by decide +kernel
  rw [Nat.mul_mod, h3, Nat.add_mod, h1, h2] at hmod9
  omega

private theorem z_mod9_of_row314 {z : ℕ} (hz : 1 ≤ z) (h82 : cyl314 z % 288 = 82) :
    z % 9 = 7 := by
  have hD : D314 ≤ 2 ^ 440 * z :=
    (Nat.le_of_lt D314_small).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hmod9 : (2 ^ 440 * z) % 9 = (cyl314 z + D314) % 9 := by
    unfold cyl314 input; rw [Nat.sub_add_cancel hD]
  have h1 : cyl314 z % 9 = 1 := by omega
  have h2 : D314 % 9 = 0 := by decide
  have h3 : (2 ^ 440) % 9 = 4 := by decide +kernel
  rw [Nat.mul_mod, h3, Nat.add_mod, h1, h2] at hmod9
  omega

/-- `ExactEvenGateCriterion.Remaining` with both 440-bit cylinders removed. -/
def RemainingWithout440 (P : ℕ → Prop) : Prop :=
  (∀ k, ¬ 2 ^ 19 ∣ 56 + 72 * k → ¬ ExactEvenGateCriterion.accepts (244 + 288 * k) →
    TriplingAgreementBelowWith W P (244 + 288 * k) →
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
  (∀ i, ¬ 2 ^ 23 ∣ 272 + 432 * i → ¬ ExactEvenGateCriterion.accepts (91 + 144 * i) →
    ¬ 2 ^ 440 ∣ (91 + 144 * i + D303) →
    TriplingAgreementBelowWith W P (91 + 144 * i) →
    (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
  (∀ h, ¬ ((2 ^ 22 ∣ 46 + 162 * h) ∨ (2 ^ 61 ∣ 56 + 216 * h) ∨
      (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19)) →
    ¬ ExactEvenGateCriterion.accepts (82 + 288 * h) →
    ¬ 2 ^ 440 ∣ (82 + 288 * h + D314) →
    TriplingAgreementBelowWith W P (82 + 288 * h) →
    (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))

/-- Global residue agreement at `W` reduces strictly to `RemainingWithout440`. -/
theorem criterion_without_440 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔ RemainingWithout440 P := by
  rw [ExactEvenGateCriterion.criterion inv]
  constructor
  · rintro ⟨h224, h303, h314⟩
    exact ⟨h224, fun i h1 h2 _ => h303 i h1 h2, fun h h1 h2 _ => h314 h h1 h2⟩
  · rintro ⟨h224, h303, h314⟩
    refine ⟨h224, fun i h1 h2 below => ?_, fun h h1 h2 below => ?_⟩
    · by_cases hdvd : 2 ^ 440 ∣ (91 + 144 * i + D303)
      · obtain ⟨z, hzEq⟩ := hdvd
        have hz : 1 ≤ z := by
          by_contra h0
          have hz0 : z = 0 := by omega
          rw [hz0, Nat.mul_zero] at hzEq
          have hposD : 0 < D303 := by decide
          omega
        have hB : 91 + 144 * i = cyl303 z := by
          unfold cyl303 input; rw [← hzEq, Nat.add_sub_cancel]
        have hr : z % 9 = 7 := z_mod9_of_row303 hz (by rw [← hB]; omega)
        rw [hB] at below ⊢
        exact row303_440_paid hz hr inv below
      · exact h303 i h1 h2 hdvd below
    · by_cases hdvd : 2 ^ 440 ∣ (82 + 288 * h + D314)
      · obtain ⟨z, hzEq⟩ := hdvd
        have hz : 1 ≤ z := by
          by_contra h0
          have hz0 : z = 0 := by omega
          rw [hz0, Nat.mul_zero] at hzEq
          have hposD : 0 < D314 := by decide
          omega
        have hB : 82 + 288 * h = cyl314 z := by
          unfold cyl314 input; rw [← hzEq, Nat.add_sub_cancel]
        have hr : z % 9 = 7 := z_mod9_of_row314 hz (by rw [← hB]; omega)
        rw [hB] at below ⊢
        exact row314_440_paid hz hr inv below
      · exact h314 h h1 h2 hdvd below

#print axioms row303_mod1152
#print axioms row314_mod1152
#print axioms row303_price
#print axioms row314_price
#print axioms row303_440_paid
#print axioms row314_440_paid
#print axioms row303_ge440_paid
#print axioms row314_ge440_paid
#print axioms criterion_without_440

end CollatzConjecture.ExactGateLowCylinders440
