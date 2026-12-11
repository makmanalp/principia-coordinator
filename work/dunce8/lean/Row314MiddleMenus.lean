import Collatz.Community.Ledger.Row314MiddleRaise
import Collatz.Community.Ledger.Row314SixWithoutFiveCore

namespace CollatzConjecture.Row314MiddleMenus
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314MiddleRaise (Promoted price weight)
open Row314TariffBottom (parent)
set_option exponentiation.threshold 2048
set_option maxRecDepth 15000

theorem no_five (E : ℕ → Prop) : Row314SixWithoutFive.Tariff (price E) := by
  constructor
  · intro b six
    rw [Row314MiddleRaise.non_five (by omega),Row314MiddleRaise.old]
    by_cases hit : CheapSix b
    · rw [Row314TwoFamilyPrice.low_six grade six hit]; decide
    rw [Row314TwoFamilyPrice.high_six grade six hit]; decide
  · intro b nr five six
    rw [Row314MiddleRaise.non_five five,Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade six]
    by_cases one : b%576=82
    · exact (Row314FlexiblePrice.own_cap grade one).trans (Row314FootRank.factor_mono (Row314TwoFamilyPrice.grade_bound _))
    rw [Row314FlexiblePrice.at_not_one grade one,Row314StratifiedPrice.at_noncomp5 grade five]
    simp only [Row314FootRank.price,if_neg nr,if_neg six,if_neg one]; decide

theorem expensive {E : ℕ → Prop} {b : ℕ} (six : b%4608=946) (high : ¬CheapSix b) :
    2^600≤price E b := by
  rw [Row314MiddleRaise.non_five (by omega),Row314MiddleRaise.old,Row314TwoFamilyPrice.high_six grade six high]
  exact le_rfl

private theorem floor_fix {E b} (a : LowDonors b) : ¬ Promoted E b := fun h => h.2.2.2.1 (Or.inl a)

theorem cheap (E : ℕ → Prop) (L : ℕ) : Row314CheapFlex.Menu (weight E L) := by
  have was := Row314TwoFamilyMenus.cheap (R:=CheapSix) (S:=Shield) (X:=Donors) grade L
    (fun _ h => Or.inl h : ∀ b, Row314FootCallerCheap.Called b → LowDonors b)
  constructor
  intro b c one lb called lc five nr size
  rw [Row314MiddleRaise.weight_eq (b:=c) (floor_fix (Or.inl called)) L]
  exact (was.buy _ _ one lb called lc five nr size).trans_le (Row314MiddleRaise.weight_le E L b)

theorem interior (E : ℕ → Prop) (L : ℕ) : Row314ConditionalInterior.Menu Shield (weight E L) := by
  have was := Row314TwoFamilyMenus.interior (R:=CheapSix) (S:=Shield) (X:=Donors) grade L
    (fun _ _ h e => .next h e) (fun _ h => Or.inr (Or.inl h) : ∀ b, Row314JointInterior.Donors b → LowDonors b)
  constructor
  · intro b c on edge caller lb lc donor foot congr less
    rw [Row314MiddleRaise.weight_eq (b:=c) (floor_fix (Or.inr (Or.inl donor))) L]
    exact (was.smaller_one _ _ on edge caller lb lc donor foot congr less).trans_le (Row314MiddleRaise.weight_le E L b)
  · intro b c on caller lb lc donor row nr six one less
    rw [Row314MiddleRaise.weight_eq (b:=c) (floor_fix (Or.inr (Or.inl donor))) L]
    exact (was.bounded_other _ _ on caller lb lc donor row nr six one less).trans_le (Row314MiddleRaise.weight_le E L b)

theorem virtual {E P : ℕ → Prop} {L v : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (hit : Row314VirtualLocalRays.Cells LowDonors Donors grade v)
    (live : Live (2098+2304*v)) (below : TriplingAgreementBelowWith (weight E L) P (2098+2304*v)) :
    Q P (2098+2304*v) := by
  apply Row314VirtualTariff.covered inv _ _ live below
  · intro b donor five good
    have low : LowDonors b := Or.inr (Or.inr (Or.inr donor))
    rw [Row314MiddleRaise.at_floor (Or.inl low),Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact (Row314StratifiedPrice.of_A grade five good low).le
  apply Row314VirtualTariff.of_local _ hit
  intro b five
  apply le_trans _ (Row314MiddleRaise.old_le E b)
  rw [Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]

#print axioms no_five
#print axioms virtual
end CollatzConjecture.Row314MiddleMenus
