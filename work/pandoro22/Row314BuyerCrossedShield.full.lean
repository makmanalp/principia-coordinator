import Collatz.Community.Ledger.Row314RebookedCrossedShield
import Collatz.Community.Ledger.Row314BuyerFootprints

/-!
# Crossed callers with a protected helper at the Buyer frontier (any `E`)

Transfer of `Row314RebookedCrossedShield` (@mali) to the `Row314MiddleRaise` price family,
for EVERY promotion predicate `E`, with the Buyer instance `E = Row314BuyerFootprints.Allowed L`.

At `Row314MiddleRaise.price E` the caller side is again automatic:
* H1 (`v < 13`): `B v q ≡ 82 mod 576`, so neither `946 mod 4608` nor promoted; the fee is the
  flexible own-one fee, `2^30` or a grade factor, `≥ 2^30`.
* H2 (`13 ≤ v`): `B v q ≡ 2098 mod 2304`, never `Raised`; off `Floor LowDonors` the old fee is
  `≥ 2^65` and `price E ≥ old` (`Row314MiddleRaise.old_le`).
* helper: `D v q ≡ 82 mod 576`, so its fee is `2^30` as soon as `D v q` is in the Buyer `Shield`
  (`Row314TwoFamilyIndependentFootprints.Shield = Row314CarrySixShield.Shield CheapSix`).
-/

namespace CollatzConjecture.Row314BuyerCrossedShield

open ThreeLowPairRank (Q)
open Original54Crossed (B D)
open Original54CrossedRank (Swapped)
open Row314CrossedCallbackReduction (SparseCallback)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314RebookedCrossedCells1533Fees (stratified_ge)
open Row314RebookedCrossedShield (not_raised_h2)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 2048

/-- Crossed caller index with helper in the Buyer `Shield` (and, on H2, caller off `Floor`). -/
def BoughtE (h : ℕ) : Prop := ∃ (v : Fin 36) (q : ℕ), B v q = 82 + 288 * h ∧ Shield (D v q) ∧
  (13 ≤ v.val → ¬ Row314StratifiedPrice.Floor LowDonors (B v q))

theorem flex_eq (E : ℕ → Prop) {b : ℕ} (h4608 : b % 4608 ≠ 946) (nf : b % 2304 ≠ 2098) :
    Row314MiddleRaise.price E b = Row314FlexiblePrice.price Shield LowDonors Donors grade b := by
  rw [Row314MiddleRaise.non_five nf]
  exact Row314TwoFamilyPrice.off_six grade h4608

theorem fee_D (E : ℕ → Prop) (v : Fin 36) (q : ℕ) (hit : Shield (D v q)) :
    Row314MiddleRaise.price E (D v q) = 2 ^ 30 := by
  have one := (Original54Crossed.rows v q).2.1
  rw [flex_eq E (by omega) (by omega)]
  exact (Row314FlexiblePrice.at_low grade one hit).trans rfl

theorem fee_B_h1 (E : ℕ → Prop) (v : Fin 36) (q : ℕ) (hv : v.val < 13) :
    2 ^ 30 ≤ Row314MiddleRaise.price E (B v q) := by
  classical
  have one : B v q % 576 = 82 := by
    rcases (Original54Crossed.rows v q).1 with ⟨e, _⟩ | ⟨_, h⟩
    · exact e
    · omega
  rw [flex_eq E (by omega) (by omega)]
  by_cases hit : Shield (B v q)
  · rw [Row314FlexiblePrice.at_low grade one hit]; exact le_of_eq rfl
  · rw [Row314FlexiblePrice.at_grade grade one hit]
    show 2 ^ 30 ≤ 2 ^ (96 + 32 * min 15 (grade (Row314FootRank.idx (B v q))))
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fee_B_h2 (E : ℕ → Prop) (v : Fin 36) (q : ℕ) (hv : 13 ≤ v.val)
    (nf : ¬ Row314StratifiedPrice.Floor LowDonors (B v q)) :
    2 ^ 65 ≤ Row314MiddleRaise.price E (B v q) := by
  have five : B v q % 2304 = 2098 := by
    rcases (Original54Crossed.rows v q).1 with ⟨_, h⟩ | ⟨e, _⟩
    · omega
    · exact e
  calc 2 ^ 65 ≤ Row314StratifiedPrice.price LowDonors Donors grade (B v q) :=
        stratified_ge grade five (not_raised_h2 five (Original54Crossed.nonspecial v q)) nf
    _ = Row314FlexiblePrice.price Shield LowDonors Donors grade (B v q) :=
        (Row314FlexiblePrice.at_not_one grade (by omega)).symm
    _ = Row314MiddleRaise.old (B v q) := (Row314TwoFamilyPrice.off_six grade (by omega)).symm
    _ ≤ Row314MiddleRaise.price E (B v q) := Row314MiddleRaise.old_le E _

/-- For every `E`, every `BoughtE` caller is `Swapped` at `ThreeRow314Price.weight L (price E) M`. -/
theorem swapped_of_bought (E : ℕ → Prop) (L M : ℕ) {h : ℕ} (hb : BoughtE h) :
    Swapped (ThreeRow314Price.weight L (Row314MiddleRaise.price E) M) (82 + 288 * h) := by
  obtain ⟨v, q, e, sh, fl⟩ := hb
  rw [← e]
  have hD := fee_D E v q sh
  have hB : 2 ^ 30 ≤ Row314MiddleRaise.price E (B v q) := by
    by_cases hv : v.val < 13
    · exact fee_B_h1 E v q hv
    · exact le_trans (by norm_num) (fee_B_h2 E v q (by omega) (fl (by omega)))
  obtain ⟨_, _, mpos, _⟩ := Original54Crossed.rows v q
  exact Original54CrossedRank.weighted L M _ v q (lt_of_lt_of_le (by positivity) hB)
    (by rw [hD]; exact le_trans hB (Nat.le_mul_of_pos_left _ mpos))

/-- The sparse callback with every `BoughtE` caller removed. -/
def SparseCallbackBoughtE (W : ℕ → ℕ) (S K Six Checked : ℕ → Prop) (P : ℕ → Prop) : Prop :=
  ∀ h, ((h % 2 = 0 ∧ S (82 + 288 * h)) ∨ (h % 8 = 7 ∧ K (82 + 288 * h))) →
    h % 32768 ≠ 20871 → ¬ Six h → ¬ Row314CommonRank.Paid W h → ¬ Checked h → ¬ BoughtE h →
    TriplingAgreementBelowWith W P (82 + 288 * h) → Q P (82 + 288 * h)

theorem sparse_iff_bought {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (W : ℕ → ℕ) (S K Six Checked : ℕ → Prop)
    (buy : ∀ h, BoughtE h → Swapped W (82 + 288 * h)) :
    SparseCallback W S K Six Checked P ↔ SparseCallbackBoughtE W S K Six Checked P := by
  constructor
  · intro orig h mask nspec nsix npaid nchk _ below
    exact orig h mask nspec nsix npaid nchk below
  · intro red h mask nspec nsix npaid nchk below
    by_cases hit : BoughtE h
    · exact Original54CrossedRank.buy inv (buy h hit) below
    · exact red h mask nspec nsix npaid nchk hit below

/-- Buyer instance: the Buyer open-step equivalence with every `BoughtE` caller removed. -/
theorem open_steps_iff_bought {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      SparseCallbackBoughtE (Row314BuyerFootprints.weight L) Shield (Row314BuyerFootprints.Kept L)
        Row314CompSixCuts.Six Checked ReachesOne :=
  (Row314BuyerFootprints.open_steps_iff_remaining big).trans
    (sparse_iff_bought invariant
      (ThreeRow314Price.weight L (Row314MiddleRaise.price (Row314BuyerFootprints.Allowed L))
        (Row314TariffBottom.ceiling Row314FootRank.high))
      Shield (Row314BuyerFootprints.Kept L) Row314CompSixCuts.Six Checked
      (fun _ hb => swapped_of_bought _ L _ hb))

/-- Same, for `∀ n > 0, ReachesOne n`. -/
theorem collatz_iff_bought {L : ℕ} (big : 2 ^ 77 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
      SparseCallbackBoughtE (Row314BuyerFootprints.weight L) Shield (Row314BuyerFootprints.Kept L)
        Row314CompSixCuts.Six Checked ReachesOne :=
  (Row314BuyerFootprints.collatz_iff_remaining big).trans
    (sparse_iff_bought invariant
      (ThreeRow314Price.weight L (Row314MiddleRaise.price (Row314BuyerFootprints.Allowed L))
        (Row314TariffBottom.ceiling Row314FootRank.high))
      Shield (Row314BuyerFootprints.Kept L) Row314CompSixCuts.Six Checked
      (fun _ hb => swapped_of_bought _ L _ hb))

/-- `BoughtE` is inside the Rebooked `Bought` (the Buyer `Shield` is smaller). -/
theorem bought_rebooked {h : ℕ} (hb : BoughtE h) : Row314RebookedCrossedShield.Bought h := by
  obtain ⟨v, q, e, sh, fl⟩ := hb
  exact ⟨v, q, e, Row314TwoFamilyIndependentFootprints.previous_shield sh, fl⟩

#print axioms swapped_of_bought
#print axioms open_steps_iff_bought
#print axioms collatz_iff_bought

end CollatzConjecture.Row314BuyerCrossedShield
