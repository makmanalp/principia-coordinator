import Collatz.Community.Ledger.ExactGateLowCylindersOrbit
import Collatz.Community.Ledger.ExactEvenGateCriterion
import Collatz.Ledger.ShortcutDualFlux

/-!
# Row 314: the cylinder `B ≡ -D314 (mod 2^55)` is paid by an eight-helper meet word

Formalizes Theorem 3 (depth 55) of `@mali`'s findings note `n-e9b961ae90` (word found by the
Fable 5.2 worker Dimwit2; part `lean-8bf8eb79a0b6`), at the exact rank
`W = EvenCoverActualParent.W` of `ExactEvenGateCriterion`.

## Reusable meet-word engine (positive offsets)
`Form` is `2^i * 3^c * z + e` (all `z ≥ 0`). Moves, each a label equivalence for every `z`:
* `F k`: `k` forward shortcut steps (needs `i ≥ 1` at each step);
* `E`: `x ↦ 2x`; `O`: `x ↦ (2x-1)/3` (needs `c ≥ 1`, `e % 3 = 2`);
* `N`: `x = 9n-1 ↦ n`, site `n`; `U`: `x ↦ 9x-1`, site `x`.
A site form is accepted (`siteOK`) when `siteK` certifies its exact Bottom price
`W n = siteK f * n` (rows 224 / 303 / 314, decided by `n mod 3456` and a 2-adic height bound
read off `e`), and `siteK f * n < tariff * B` holds coefficientwise. Then
`TriplingAgreementBelowWith W P B` pays the site. Two arms that end at the same form give
`P B ↔ P (9B-1)`; the whole check is one kernel evaluation.

## Main results
* `price224`, `price303`, `price314`: exact Bottom prices of `W` at low heights.
* `pay`: for every `z`, `B = 2^55*9*z + 124906673013060178` satisfies `P B ↔ P (9B-1)`
  from `inv` and `TriplingAgreementBelowWith W P B` (`W B = 243000*B`).
* `criterion_without_55`: `ExactEvenGateCriterion.Remaining` with `2^55 ∣ 82+288h+D314`
  removed from the row-314 clause.
-/

namespace CollatzConjecture.ExactGateMeetWord314

open Function TriplingNineStackedThree
open EvenCoverActualParent (W)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

/-! ## Exact Bottom prices -/

theorem price303 {b : ℕ} (blk : b%144=91) (high : ¬2^23 ∣ 3*b-1) :
    W b=(if (b/144)%8=5 then 122000 else 81000)*b := by
  have form : b=91+144*(b/144) := by omega
  have old : ThreeExtendedSkipRank.W b=(if (b/144)%8=5 then 122 else 81)*b := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨ne,_,_⟩|⟨_,bad⟩|⟨ne,_⟩)
      · exact off (Or.inr (Or.inl blk))
      · omega
      · exact high bad
      · omega),ite_eq_right (by rintro ⟨bad,_,_⟩;omega)]
    conv_lhs => rw [form,residueRank_303]
    rw [←form]
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩;omega)]
  split <;> rw [old] <;> split_ifs <;> ring

theorem price224 {b : ℕ} (blk : b%288=244) (high : ¬2^21 ∣ b-20) :
    W b=(if (b/288)%12=9 then 128000 else 81000)*b := by
  have form : b=244+288*(b/288) := by omega
  have four : b-20=4*(56+72*(b/288)) := by omega
  have low : ¬2^19 ∣ 56+72*(b/288) := by
    intro bad
    apply high
    rw [four, show (2:ℕ)^21=4*2^19 by norm_num]
    exact Nat.mul_dvd_mul_left 4 bad
  have old : ThreeExtendedSkipRank.W b=(if (b/288)%12=9 then 128 else 81)*b := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨_,bad,_⟩|⟨ne,_⟩|⟨ne,_⟩)
      · exact off (Or.inl blk)
      · exact low bad
      · omega
      · omega),ite_eq_right (by rintro ⟨bad,_,_⟩;omega)]
    conv_lhs => rw [form,residueRank_224]
    rw [←form]
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right (by
    rintro ⟨_,bad⟩
    exact low ((pow_dvd_pow 2 (by norm_num : 19 ≤ 39)).trans bad))]
  split <;> rw [old] <;> split_ifs <;> ring

theorem price314 {b : ℕ} (blk : b%288=82) (phase : (b/288)%2=0) : W b=243000*b := by
  have form : b=82+288*(b/288) := by omega
  have low : ¬4 ∣ 46+162*(b/288) := by
    rintro ⟨m,hm⟩
    omega
  have old : ThreeExtendedSkipRank.W b=243*b := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨ne,_,_⟩|⟨ne,_⟩|⟨_,bad⟩)
      · exact off (Or.inr (Or.inr blk))
      · omega
      · omega
      · exact low ((by norm_num : (4:ℕ) ∣ 2^22).trans bad)),
      ite_eq_right (by rintro ⟨_,bad,_⟩;exact low bad)]
    conv_lhs => rw [form,residueRank_314,ite_eq_right (by omega)]
    rw [←form]
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩;omega)]
  split <;> rw [old] <;> ring

/-! ## Forms, moves and the site certificate -/

/-- The affine expression `2^i * 3^c * z + e`. -/
structure Form where
  i : ℕ
  c : ℕ
  e : ℕ
  deriving DecidableEq, Repr

def Form.eval (f : Form) (z : ℕ) : ℕ := 2 ^ f.i * 3 ^ f.c * z + f.e

inductive Move where
  | F (k : ℕ)
  | E
  | O
  | N
  | U
  deriving DecidableEq, Repr

def k303 (r : ℕ) : ℕ := if (r / 144) % 8 = 5 then 122000 else 81000

def k224 (r : ℕ) : ℕ := if (r / 288) % 12 = 9 then 128000 else 81000

/-- Certified exact price coefficient of a Bottom site form (`0` = not certified). -/
def siteK (f : Form) : ℕ :=
  if 7 ≤ f.i ∧ 3 ≤ f.c then
    if f.e % 3456 % 144 = 91 ∧ (3 * f.e - 1) % 2 ^ (min f.i 23) ≠ 0 then k303 (f.e % 3456)
    else if f.e % 3456 % 288 = 244 ∧ (f.e - 20) % 2 ^ (min f.i 21) ≠ 0 then k224 (f.e % 3456)
    else if f.e % 3456 % 288 = 82 ∧ (f.e % 3456 / 288) % 2 = 0 then 243000
    else 0
  else 0

/-- A site is payable below a caller `B = A*z + r` of price `tariff*B` when
`capA = tariff*A` and `capE = tariff*r`. -/
def siteOK (capA capE : ℕ) (f : Form) : Bool :=
  decide (0 < siteK f ∧ siteK f * (2 ^ f.i * 3 ^ f.c) ≤ capA ∧ siteK f * f.e < capE)

def stepF1 (f : Form) : Option Form :=
  if 1 ≤ f.i then
    if f.e % 2 = 0 then some ⟨f.i - 1, f.c, f.e / 2⟩
    else some ⟨f.i - 1, f.c + 1, (3 * f.e + 1) / 2⟩
  else none

def runF : ℕ → Form → Option Form
  | 0, f => some f
  | k + 1, f => match stepF1 f with
    | some f' => runF k f'
    | none => none

def execMove (capA capE : ℕ) (m : Move) (f : Form) : Option Form :=
  match m with
  | .F k => runF k f
  | .E => some ⟨f.i + 1, f.c, 2 * f.e⟩
  | .O => if 1 ≤ f.c ∧ f.e % 3 = 2 then some ⟨f.i + 1, f.c - 1, (2 * f.e - 1) / 3⟩ else none
  | .N =>
    if 2 ≤ f.c ∧ f.e % 81 = 8 ∧ siteOK capA capE ⟨f.i, f.c - 2, (f.e + 1) / 9⟩ = true then
      some ⟨f.i, f.c - 2, (f.e + 1) / 9⟩
    else none
  | .U =>
    if 2 ≤ f.c ∧ f.e % 9 = 1 ∧ siteOK capA capE f = true then
      some ⟨f.i, f.c + 2, 9 * f.e - 1⟩
    else none

def execWord (capA capE : ℕ) : List Move → Form → Option Form
  | [], f => some f
  | m :: ms, f => match execMove capA capE m f with
    | some f' => execWord capA capE ms f'
    | none => none

/-! ## Soundness -/

private def Tm (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private theorem step_eq (n : ℕ) : shortcutStep n = Tm n := by
  unfold Tm
  split_ifs with h
  · exact shortcutStep_eq_iff_dual_parents.mpr (Or.inl (by omega))
  · exact shortcutStep_eq_iff_dual_parents.mpr (Or.inr ⟨by omega, by omega⟩)

private theorem stepF1_sound {f f' : Form} (hs : stepF1 f = some f') (z : ℕ) :
    shortcutStep (f.eval z) = f'.eval z := by
  unfold stepF1 at hs
  split_ifs at hs with hi heven
  · simp only [Option.some.injEq] at hs
    subst hs
    simp only [Form.eval]
    have hpow : 2 ^ f.i = 2 * 2 ^ (f.i - 1) := by rw [← pow_succ', Nat.sub_add_cancel hi]
    have hM : 2 ^ f.i * 3 ^ f.c * z = 2 * (2 ^ (f.i - 1) * 3 ^ f.c * z) := by rw [hpow]; ring
    rw [hM]
    generalize 2 ^ (f.i - 1) * 3 ^ f.c * z = M
    rw [step_eq]; unfold Tm; split_ifs <;> omega
  · simp only [Option.some.injEq] at hs
    subst hs
    simp only [Form.eval]
    have hpow : 2 ^ f.i = 2 * 2 ^ (f.i - 1) := by rw [← pow_succ', Nat.sub_add_cancel hi]
    have hM : 2 ^ f.i * 3 ^ f.c * z = 2 * (2 ^ (f.i - 1) * 3 ^ f.c * z) := by rw [hpow]; ring
    have h3 : 2 ^ (f.i - 1) * 3 ^ (f.c + 1) * z = 3 * (2 ^ (f.i - 1) * 3 ^ f.c * z) := by
      ring
    rw [hM, h3]
    generalize 2 ^ (f.i - 1) * 3 ^ f.c * z = M
    rw [step_eq]; unfold Tm; split_ifs <;> omega

private theorem label_iterate {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ k x, P x ↔ P (shortcutStep^[k] x)
  | 0, _ => Iff.rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (label_iterate inv k _)

private theorem runF_sound : ∀ k (f f' : Form), runF k f = some f' →
    ∀ z, shortcutStep^[k] (f.eval z) = f'.eval z
  | 0, f, f', h, z => by
    simp only [runF, Option.some.injEq] at h; subst h; rfl
  | k + 1, f, f', h, z => by
    unfold runF at h
    cases hs : stepF1 f with
    | none => rw [hs] at h; contradiction
    | some f1 =>
      rw [hs] at h
      rw [Function.iterate_succ_apply, stepF1_sound hs z, runF_sound k f1 f' h z]

private theorem dvd_low {m i c z : ℕ} (hm : m ≤ i) : 2 ^ m ∣ 2 ^ i * 3 ^ c * z :=
  Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow 2 hm) _) _

private theorem low_mod {m X d : ℕ} (hX : 2 ^ m ∣ X) (h : 2 ^ m ∣ X + d) : d % 2 ^ m = 0 :=
  Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right hX).mp h)

private theorem big_dvd {i c : ℕ} (hi : 7 ≤ i) (hc : 3 ≤ c) : 3456 ∣ 2 ^ i * 3 ^ c := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 7 := ⟨i - 7, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, c = b + 3 := ⟨c - 3, by omega⟩
  exact ⟨2 ^ a * 3 ^ b, by rw [pow_add, pow_add]; ring⟩

private theorem siteK_ic {f : Form} (hK : 0 < siteK f) : 7 ≤ f.i ∧ 3 ≤ f.c := by
  by_contra h
  unfold siteK at hK
  rw [if_neg h] at hK
  exact lt_irrefl 0 hK

/-- `siteK` is the exact price coefficient on every member of a certified form. -/
theorem siteK_sound {f : Form} (hK : 0 < siteK f) (z : ℕ) :
    W (f.eval z) = siteK f * f.eval z := by
  have hic := siteK_ic hK
  obtain ⟨t, ht⟩ := big_dvd hic.1 hic.2
  have hres : f.eval z % 3456 = f.e % 3456 := by
    unfold Form.eval; rw [ht, Nat.mul_assoc]; omega
  unfold siteK at hK ⊢
  rw [if_pos hic] at hK ⊢
  split_ifs at hK ⊢ with h303 h224 h314
  · -- row 303
    obtain ⟨hr, hv⟩ := h303
    have blk : f.eval z % 144 = 91 := by omega
    have high : ¬2 ^ 23 ∣ 3 * f.eval z - 1 := by
      intro bad
      have e1 : 3 * f.eval z - 1 = 2 ^ f.i * 3 ^ f.c * (3 * z) + (3 * f.e - 1) := by
        have hm : 2 ^ f.i * 3 ^ f.c * (3 * z) = 3 * (2 ^ f.i * 3 ^ f.c * z) := by ring
        unfold Form.eval; rw [hm]
        generalize 2 ^ f.i * 3 ^ f.c * z = M
        omega
      rw [e1] at bad
      exact hv (low_mod (dvd_low (min_le_left _ _))
        ((pow_dvd_pow 2 (min_le_right f.i 23)).trans bad))
    rw [price303 blk high]
    have q : (f.eval z / 144) % 8 = (f.e % 3456 / 144) % 8 := by omega
    unfold k303; rw [q]
  · -- row 224
    obtain ⟨hr, hv⟩ := h224
    have blk : f.eval z % 288 = 244 := by omega
    have high : ¬2 ^ 21 ∣ f.eval z - 20 := by
      intro bad
      have e1 : f.eval z - 20 = 2 ^ f.i * 3 ^ f.c * z + (f.e - 20) := by
        unfold Form.eval
        generalize 2 ^ f.i * 3 ^ f.c * z = M
        omega
      rw [e1] at bad
      exact hv (low_mod (dvd_low (min_le_left _ _))
        ((pow_dvd_pow 2 (min_le_right f.i 21)).trans bad))
    rw [price224 blk high]
    have q : (f.eval z / 288) % 12 = (f.e % 3456 / 288) % 12 := by omega
    unfold k224; rw [q]
  · -- row 314
    obtain ⟨hr, hp⟩ := h314
    exact price314 (by omega) (by omega)
  · exact absurd hK (lt_irrefl 0)

private theorem site_lt {capA capE tariff A r z : ℕ} {f : Form}
    (ok : siteOK capA capE f = true) (hA : capA = tariff * A) (hE : capE = tariff * r) :
    W (f.eval z) < tariff * (A * z + r) := by
  unfold siteOK at ok
  obtain ⟨hK, hcA, hcE⟩ := of_decide_eq_true ok
  rw [siteK_sound hK z]
  unfold Form.eval
  have h1 : siteK f * (2 ^ f.i * 3 ^ f.c) * z ≤ capA * z := Nat.mul_le_mul_right z hcA
  calc siteK f * (2 ^ f.i * 3 ^ f.c * z + f.e)
      = siteK f * (2 ^ f.i * 3 ^ f.c) * z + siteK f * f.e := by ring
    _ < capA * z + capE := by omega
    _ = tariff * (A * z + r) := by rw [hA, hE]; ring

private theorem site_pos {f : Form} (hK : 0 < siteK f) (z : ℕ) : 0 < f.eval z := by
  have he : f.e ≠ 0 := by
    intro he
    have : siteK f = 0 := by unfold siteK; simp [he]
    omega
  unfold Form.eval; omega

private theorem execMove_sound {capA capE z B : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith W P B)
    (cash : ∀ f : Form, siteOK capA capE f = true → W (f.eval z) < W B)
    {m : Move} {f f' : Form} (hm : execMove capA capE m f = some f') :
    P (f.eval z) ↔ P (f'.eval z) := by
  cases m with
  | F k =>
    rw [← runF_sound k f f' hm z]; exact label_iterate inv k _
  | E =>
    simp only [execMove, Option.some.injEq] at hm
    subst hm
    have hstep : shortcutStep ((⟨f.i + 1, f.c, 2 * f.e⟩ : Form).eval z) = f.eval z := by
      simp only [Form.eval]
      have hM : 2 ^ (f.i + 1) * 3 ^ f.c * z = 2 * (2 ^ f.i * 3 ^ f.c * z) := by ring
      rw [hM]
      generalize 2 ^ f.i * 3 ^ f.c * z = M
      rw [step_eq]; unfold Tm; split_ifs <;> omega
    rw [← hstep]; exact (inv _).symm
  | O =>
    simp only [execMove] at hm
    split_ifs at hm with hcond
    simp only [Option.some.injEq] at hm
    subst hm
    obtain ⟨hc1, hd3⟩ := hcond
    have hstep : shortcutStep ((⟨f.i + 1, f.c - 1, (2 * f.e - 1) / 3⟩ : Form).eval z) =
        f.eval z := by
      simp only [Form.eval]
      have hM : 2 ^ (f.i + 1) * 3 ^ (f.c - 1) * z = 2 * (2 ^ f.i * 3 ^ (f.c - 1) * z) := by
        ring
      have hp3 : 3 ^ f.c = 3 * 3 ^ (f.c - 1) := by rw [← pow_succ', Nat.sub_add_cancel hc1]
      have h3 : 2 ^ f.i * 3 ^ f.c * z = 3 * (2 ^ f.i * 3 ^ (f.c - 1) * z) := by
        rw [hp3]; ring
      rw [hM, h3]
      generalize 2 ^ f.i * 3 ^ (f.c - 1) * z = M
      rw [step_eq]; unfold Tm; split_ifs <;> omega
    rw [← hstep]; exact (inv _).symm
  | N =>
    simp only [execMove] at hm
    split_ifs at hm with hcond
    simp only [Option.some.injEq] at hm
    subst hm
    obtain ⟨hc2, hd81, hok⟩ := hcond
    have hK : 0 < siteK ⟨f.i, f.c - 2, (f.e + 1) / 9⟩ := by
      unfold siteOK at hok; exact (of_decide_eq_true hok).1
    have h3c : 3 ≤ f.c - 2 := (siteK_ic hK).2
    have hc5 : 5 ≤ f.c := by omega
    set s : Form := ⟨f.i, f.c - 2, (f.e + 1) / 9⟩ with hs
    have h9 : 2 ^ f.i * 3 ^ (f.c - 2) * z = 9 * (2 ^ f.i * 3 ^ (f.c - 4) * z) := by
      conv_lhs => rw [show f.c - 2 = (f.c - 4) + 2 by omega, pow_add]
      ring
    have h81 : 2 ^ f.i * 3 ^ f.c * z = 81 * (2 ^ f.i * 3 ^ (f.c - 4) * z) := by
      conv_lhs => rw [show f.c = (f.c - 4) + 4 by omega, pow_add]
      ring
    have hmod : s.eval z % 9 = 1 := by
      show (2 ^ f.i * 3 ^ (f.c - 2) * z + (f.e + 1) / 9) % 9 = 1
      rw [h9]
      generalize 2 ^ f.i * 3 ^ (f.c - 4) * z = M
      omega
    have hnine : 9 * s.eval z - 1 = f.eval z := by
      show 9 * (2 ^ f.i * 3 ^ (f.c - 2) * z + (f.e + 1) / 9) - 1 = 2 ^ f.i * 3 ^ f.c * z + f.e
      rw [h9, h81]
      generalize 2 ^ f.i * 3 ^ (f.c - 4) * z = M
      omega
    have hQ := below (s.eval z) (site_pos hK z) hmod (cash s hok)
    rw [hnine] at hQ
    exact hQ.symm
  | U =>
    simp only [execMove] at hm
    split_ifs at hm with hcond
    simp only [Option.some.injEq] at hm
    subst hm
    obtain ⟨hc2, hd9, hok⟩ := hcond
    have hK : 0 < siteK f := by
      unfold siteOK at hok; exact (of_decide_eq_true hok).1
    have h9 : 2 ^ f.i * 3 ^ f.c * z = 9 * (2 ^ f.i * 3 ^ (f.c - 2) * z) := by
      conv_lhs => rw [show f.c = (f.c - 2) + 2 by omega, pow_add]
      ring
    have hmod : f.eval z % 9 = 1 := by
      unfold Form.eval; rw [h9]
      generalize 2 ^ f.i * 3 ^ (f.c - 2) * z = M
      omega
    have hnine : 9 * f.eval z - 1 = (⟨f.i, f.c + 2, 9 * f.e - 1⟩ : Form).eval z := by
      show 9 * (2 ^ f.i * 3 ^ f.c * z + f.e) - 1 = 2 ^ f.i * 3 ^ (f.c + 2) * z + (9 * f.e - 1)
      have h2 : 2 ^ f.i * 3 ^ (f.c + 2) * z = 9 * (2 ^ f.i * 3 ^ f.c * z) := by ring
      rw [h2]
      generalize 2 ^ f.i * 3 ^ f.c * z = M
      omega
    have hQ := below (f.eval z) (site_pos hK z) hmod (cash f hok)
    rw [hnine] at hQ
    exact hQ

theorem execWord_sound {capA capE z B : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith W P B)
    (cash : ∀ f : Form, siteOK capA capE f = true → W (f.eval z) < W B) :
    ∀ (ms : List Move) (f f' : Form), execWord capA capE ms f = some f' →
      (P (f.eval z) ↔ P (f'.eval z))
  | [], f, f', h => by
    simp only [execWord, Option.some.injEq] at h; subst h; exact Iff.rfl
  | m :: ms, f, f', h => by
    unfold execWord at h
    cases hm : execMove capA capE m f with
    | none => rw [hm] at h; contradiction
    | some f1 =>
      rw [hm] at h
      exact (execMove_sound inv below cash hm).trans (execWord_sound inv below cash ms f1 f' h)

/-- Generic meet: a caller `B = A*z + r` of price `tariff*B`, two words from the forms of
`B` and `9B-1` that end at one form. -/
theorem meet {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {tariff A r z : ℕ}
    {f0 f9 g : Form} {w0 w9 : List Move}
    (hW : W (A * z + r) = tariff * (A * z + r))
    (below : TriplingAgreementBelowWith W P (A * z + r))
    (run0 : execWord (tariff * A) (tariff * r) w0 f0 = some g)
    (run9 : execWord (tariff * A) (tariff * r) w9 f9 = some g)
    (e0 : f0.eval z = A * z + r) (e9 : f9.eval z = 9 * (A * z + r) - 1) :
    P (A * z + r) ↔ P (9 * (A * z + r) - 1) := by
  have cash : ∀ f : Form, siteOK (tariff * A) (tariff * r) f = true →
      W (f.eval z) < W (A * z + r) := fun f ok => by
    rw [hW]; exact site_lt ok rfl rfl
  have a := execWord_sound inv below cash w0 f0 g run0
  have b := execWord_sound inv below cash w9 f9 g run9
  rw [e0] at a; rw [e9] at b
  exact a.trans b.symm

/-! ## The depth-55 row-314 word -/

def r0 : ℕ := 124906673013060178

/-- The cylinder `B ≡ -D314 (mod 2^55)`, `B ≡ 1 (mod 9)`. -/
def cyl (z : ℕ) : ℕ := 2 ^ 55 * 9 * z + r0

def wordB : List Move := [.F 37, .E, .E, .O, .E, .E, .O, .E, .O, .O, .O, .E, .E, .E, .O, .E, .O, .E, .O, .O, .E, .O, .E, .O, .N, .F 35, .E, .E, .O, .O, .N, .F 7, .E, .E, .O, .O, .E, .O, .O, .E, .E, .E, .E, .O, .O, .O, .E, .O, .O, .O, .O, .O, .O, .O, .O, .E, .O, .O, .U, .F 29, .E, .E, .O, .O, .O, .O, .O, .O, .E, .O, .E, .E, .E, .O, .E, .O, .E, .N, .F 15, .O, .E, .E, .E, .O, .E, .E, .E, .E, .O, .O, .O, .E, .O, .E, .N, .F 17, .E, .E, .E, .E, .O, .E, .O, .O, .O, .E, .O, .E, .O, .E, .E, .O, .E, .O, .E, .E, .O, .O, .N]

def word9 : List Move := [.F 55, .E, .E, .O, .O, .O, .E, .E, .O, .O, .E, .E, .O, .E, .E, .O, .O, .O, .E, .O, .E, .O, .O, .E, .O, .O, .E, .O, .O, .E, .O, .E, .E, .O, .O, .O, .E, .O, .O, .U, .F 11, .O, .O, .E, .E, .O, .O, .E, .E, .E, .O, .E, .O, .E, .O, .E, .O, .E, .N, .F 32, .O, .E, .O, .E, .E, .E, .E, .O, .E, .E]

theorem cyl_row (z : ℕ) : cyl z % 288 = 82 ∧ (cyl z / 288) % 2 = 0 := by
  unfold cyl r0
  rw [show (2:ℕ) ^ 55 * 9 * z = 576 * (2 ^ 49 * z) by ring]
  generalize 2 ^ 49 * z = t
  omega

theorem cyl_price (z : ℕ) : W (cyl z) = 243000 * cyl z :=
  price314 (cyl_row z).1 (cyl_row z).2

private theorem runB :
    execWord (243000 * (2 ^ 55 * 9)) (243000 * r0) wordB ⟨55, 2, r0⟩ =
      some ⟨22, 13, 2575903479508⟩ := by decide +kernel

private theorem run9 :
    execWord (243000 * (2 ^ 55 * 9)) (243000 * r0) word9 ⟨55, 4, 9 * r0 - 1⟩ =
      some ⟨22, 13, 2575903479508⟩ := by decide +kernel

/-- Theorem 3 of `n-e9b961ae90` at depth 55: eight Bottom helpers, each smaller in price
than `B`, join `B` to `9B-1`. -/
theorem pay {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (cyl z)) :
    P (cyl z) ↔ P (9 * cyl z - 1) := by
  have hW := cyl_price z
  unfold cyl at hW below ⊢
  refine meet inv hW below runB run9 ?_ ?_
  · show 2 ^ 55 * 3 ^ 2 * z + r0 = 2 ^ 55 * 9 * z + r0
    ring
  · show 2 ^ 55 * 3 ^ 4 * z + (9 * r0 - 1) = 9 * (2 ^ 55 * 9 * z + r0) - 1
    rw [show (2:ℕ) ^ 55 * 3 ^ 4 * z = 9 * (2 ^ 55 * 9 * z) by ring]
    generalize 2 ^ 55 * 9 * z = M
    unfold r0
    omega

/-! ## Removing the cylinder from the criterion -/

private theorem decomp_gen {P D X w c r : ℕ} (hw : X + D = P * w) (hc : D + r = P * c)
    (hX : X % 9 = 1) (hr9 : r % 9 = 1) (hc9 : c % 9 = 5) (hP9 : P % 9 = 2) (hr : r < 4 * P) :
    ∃ v, X = P * 9 * v + r := by
  have hE : X + P * c = P * w + r := by rw [← hc, ← hw]; omega
  have ha : P * w % 9 = 2 * w % 9 := by rw [Nat.mul_mod P w 9, hP9]; omega
  have hb : P * c % 9 = 2 * c % 9 := by rw [Nat.mul_mod P c 9, hP9]; omega
  have hw9 : w % 9 = 5 := by
    clear hw hc hr
    generalize P * w = a at ha hE
    generalize P * c = b at hb hE
    omega
  have hlow : c ≤ w + 3 := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have h1 : P * (w + 4) ≤ P * c := Nat.mul_le_mul_left P (by omega)
    rw [Nat.mul_add] at h1
    clear hw hc ha hb
    generalize P * w = a at h1 hE
    generalize P * c = b at h1 hE
    omega
  obtain ⟨v, rfl⟩ : ∃ v, w = c + 9 * v := ⟨(w - c) / 9, by omega⟩
  refine ⟨v, ?_⟩
  have h2 : P * (c + 9 * v) = P * c + 9 * (P * v) := by ring
  have h3 : P * 9 * v = 9 * (P * v) := by ring
  rw [h2] at hE
  rw [h3]
  clear hw hc ha hb hw9 hlow
  generalize P * c = b at hE
  generalize P * v = t at hE ⊢
  omega

theorem decompose {h : ℕ} (hd : 2 ^ 55 ∣ 82 + 288 * h + ExactGateLowCylindersOrbit.D314) :
    ∃ z, 82 + 288 * h = cyl z := by
  obtain ⟨w, hw⟩ := hd
  obtain ⟨v, hv⟩ := decomp_gen (c := 5515364317892) (r := r0) hw (by decide +kernel)
    (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨v, by unfold cyl; exact hv⟩

/-- `ExactEvenGateCriterion.Remaining` with the depth-55 row-314 cylinder removed. -/
def RemainingWithout55 (P : ℕ → Prop) : Prop :=
  (∀ k, ¬ 2 ^ 19 ∣ 56 + 72 * k → ¬ ExactEvenGateCriterion.accepts (244 + 288 * k) →
    TriplingAgreementBelowWith W P (244 + 288 * k) →
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
  (∀ i, ¬ 2 ^ 23 ∣ 272 + 432 * i → ¬ ExactEvenGateCriterion.accepts (91 + 144 * i) →
    TriplingAgreementBelowWith W P (91 + 144 * i) →
    (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
  (∀ h, ¬ ((2 ^ 22 ∣ 46 + 162 * h) ∨ (2 ^ 61 ∣ 56 + 216 * h) ∨
      (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19)) →
    ¬ ExactEvenGateCriterion.accepts (82 + 288 * h) →
    ¬ 2 ^ 55 ∣ (82 + 288 * h + ExactGateLowCylindersOrbit.D314) →
    TriplingAgreementBelowWith W P (82 + 288 * h) →
    (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))

/-- Global residue agreement at `W` reduces to `RemainingWithout55`. -/
theorem criterion_without_55 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔ RemainingWithout55 P := by
  rw [ExactEvenGateCriterion.criterion inv]
  constructor
  · rintro ⟨h224, h303, h314⟩
    exact ⟨h224, h303, fun h h1 h2 _ => h314 h h1 h2⟩
  · rintro ⟨h224, h303, h314⟩
    refine ⟨h224, h303, fun h h1 h2 below => ?_⟩
    by_cases hdvd : 2 ^ 55 ∣ (82 + 288 * h + ExactGateLowCylindersOrbit.D314)
    · obtain ⟨z, hz⟩ := decompose hdvd
      rw [hz] at below ⊢
      exact pay inv z below
    · exact h314 h h1 h2 hdvd below

#print axioms price224
#print axioms price303
#print axioms price314
#print axioms siteK_sound
#print axioms meet
#print axioms pay
#print axioms criterion_without_55

end CollatzConjecture.ExactGateMeetWord314
