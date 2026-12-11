import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314MiddleRaise
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Keep Middle Floor middleCharge highCharge baseCharge)
open Row314TariffBottom (parent)
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000

noncomputable abbrev old := Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade
def Promoted (E : ℕ → Prop) (b : ℕ) : Prop :=
  b%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised b ∧ Middle b ∧ ¬Floor LowDonors b ∧ E b
noncomputable def price (E : ℕ → Prop) (b : ℕ) : ℕ := by
  classical
  exact if Promoted E b then highCharge else old b
noncomputable abbrev weight (E : ℕ → Prop) (L : ℕ) := Row314TariffBottom.weight Row314FootRank.high (price E) L

theorem on {E b} (hit : Promoted E b) : price E b=highCharge := by
  classical
  simp [price,hit]
theorem off {E b} (hit : ¬Promoted E b) : price E b=old b := by
  classical
  simp [price,hit]
theorem non_five {E b} (n : b%2304≠2098) : price E b=old b := off (fun h => n h.1)
theorem at_floor {E b} (floor : Floor LowDonors b) : price E b=old b := off (fun h => h.2.2.2.1 floor)

theorem old_middle {E b} (hit : Promoted E b) : old b=middleCharge := by
  obtain ⟨five,nr,mid,notFloor,_⟩ := hit
  have keep := (Row314TwoFamilyIndependentFootprints.protected_five_iff b).2 (Or.inr mid)
  rw [old,Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
  simp [Row314StratifiedPrice.price,five,nr,keep,notFloor,mid]

theorem old_le (E : ℕ → Prop) (b : ℕ) : old b ≤ price E b := by
  by_cases h : Promoted E b
  · rw [old_middle h,on h]; decide
  exact (off h).ge

theorem positive (E : ℕ → Prop) (b : ℕ) : 0 < price E b :=
  (Row314TwoFamilyPrice.positive CheapSix Shield LowDonors Donors grade b).trans_le (old_le E b)

theorem protected_tariff (E : ℕ → Prop) :
    Row314TariffBottom.Protected Row314FootRank.high (price E) := by
  have prior := Row314TwoFamilyPrice.protected_tariff CheapSix Shield LowDonors Donors grade
  refine ⟨prior.positive,?_,?_⟩
  · intro b
    by_cases hit : Promoted E b
    · rw [on hit]
      have pos : 0<Row314CompSixRank.price b := by
        unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
        split_ifs <;> decide
      exact (by decide : highCharge ≤ Row314FootRank.high).trans (Nat.le_mul_of_pos_right _ pos)
    rw [off hit]; exact prior.dominated b
  · intro b nr
    rw [off (fun h => h.2.1 nr)]
    exact prior.fixed b nr

theorem five_tariff (E : ℕ → Prop) : Row314CompFiveHigh.Tariff (price E) baseCharge := by
  have prior := Row314TwoFamilyPrice.compFive_tariff CheapSix Shield LowDonors Donors grade
  refine ⟨by decide,?_,?_⟩
  · intro b nr
    by_cases hit : Promoted E b
    · rw [on hit]; exact le_rfl
    rw [off hit]; exact prior.ordinary _ nr
  · intro b nr notFive
    rw [non_five notFive]
    exact prior.off _ nr notFive

theorem comp_five {E P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {L h : ℕ}
    (cls : h%8=7) (free : ¬(Keep LowDonors Donors (parent h) ∧ ¬Promoted E (parent h)))
    (live : Live (parent h)) (below : TriplingAgreementBelowWith (weight E L) P (parent h)) : Q P (parent h) := by
  apply Row314CompFiveHigh.compFive_paid (five_tariff E) inv cls live _ below
  classical
  by_cases hit : Promoted E (parent h)
  · rw [on hit]; exact le_rfl
  have outside : ¬Keep LowDonors Donors (parent h) := fun k => free ⟨k,hit⟩
  rw [off hit]
  have six : (parent h)%4608≠946 := by unfold parent; omega
  have one : (parent h)%576≠82 := by unfold parent; omega
  have five : (parent h)%2304=2098 := by unfold parent; omega
  rw [old,Row314TwoFamilyPrice.off_six grade six,Row314FlexiblePrice.at_not_one grade one]
  by_cases raised : Row314OwnThreeFourFive.Raised (parent h)
  · rw [Row314StratifiedPrice.at_protected grade raised,Row314FootRank.price,if_pos raised]
    have pos : 0<Row314CompSixRank.price (parent h) := by
      unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
      split_ifs <;> decide
    exact (by decide : baseCharge*Row314CompFiveHigh.unit≤Row314FootRank.high).trans (Nat.le_mul_of_pos_right _ pos)
  exact (Row314StratifiedPrice.at_high grade five raised outside).ge

theorem weight_eq {E b} (hit : ¬Promoted E b) (L : ℕ) :
    weight E L b=Row314TwoFamilyIndependentFootprints.weight L b := by
  by_cases active : Live b ∧ b%288=82
  · simp only [weight,Row314TwoFamilyIndependentFootprints.weight,Row314TwoFamilyPrice.weight,
      Row314TariffBottom.weight,ThreeRow314Price.at_open314 active.1 active.2,off hit]
  simp only [weight,Row314TwoFamilyIndependentFootprints.weight,Row314TwoFamilyPrice.weight,
    Row314TariffBottom.weight,ThreeRow314Price.at_protected active]

theorem weight_le (E : ℕ → Prop) (L b : ℕ) :
    Row314TwoFamilyIndependentFootprints.weight L b ≤ weight E L b := by
  by_cases active : Live b ∧ b%288=82
  · simp only [weight,Row314TwoFamilyIndependentFootprints.weight,Row314TwoFamilyPrice.weight,Row314TariffBottom.weight,
      ThreeRow314Price.at_open314 active.1 active.2]
    exact Nat.mul_le_mul_right _ (old_le E b)
  simp only [weight,Row314TwoFamilyIndependentFootprints.weight,Row314TwoFamilyPrice.weight,Row314TariffBottom.weight,
    ThreeRow314Price.at_protected active,le_refl]

#print axioms comp_five
#print axioms protected_tariff
end CollatzConjecture.Row314MiddleRaise
