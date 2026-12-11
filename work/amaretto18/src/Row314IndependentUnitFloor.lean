import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

/-! The stock Independent tariff on deusalter's literal Ball 1 receiver family. -/
namespace CollatzConjecture.Row314IndependentUnitFloor

open Row314CommonRank (parent Guard)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (Gate value)

set_option exponentiation.threshold 2048
set_option maxRecDepth 10000

abbrev s (v : ℕ) : ℕ := 95159 + 177147 * v
abbrev receiverIndex (v : ℕ) : ℕ := 127 + 288 * s v
abbrev receiver (v : ℕ) : ℕ := parent (receiverIndex v)
noncomputable abbrev fee := Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade

private def ticket : Gate := ⟨⟨14031830674,13060694016⟩,13,false⟩

/-- The old source226 image uses literal donor gate 16 of `b729_54`. -/
theorem source_foot (v : ℕ) : Row314FootRank.Foot (parent (226 + 512 * s v)) := by
  have mem : ticket ∈ Row314FootRank.b729_54 :=
    List.mem_of_getElem? (show Row314FootRank.b729_54[16]? = some ticket by rfl)
  have hit := Row314FootRank.in_foot Row314FootRank.CompanionBook.of729_54 mem (2*v)
  rw [show value ticket.form (2*v) = parent (226+512*s v) by
    simp only [value,ticket,parent,s]; omega] at hit
  exact hit

theorem keep (v : ℕ) : Row314StratifiedPrice.Keep LowDonors Donors (receiver v) :=
  Or.inr (Or.inl ⟨s v,rfl,source_foot v⟩)

theorem floor (v : ℕ) : Row314StratifiedPrice.Floor LowDonors (receiver v) :=
  Or.inr (Or.inl ⟨s v,rfl,source_foot v⟩)

theorem receiver_phase (v : ℕ) : receiver v % 2304 = 2098 ∧ receiver v % 1024 = 818 := by
  simp only [receiver,receiverIndex,s,parent]
  omega

theorem receiver_live (v : ℕ) : Live (receiver v) := by
  refine ⟨Or.inr (Or.inr ⟨receiverIndex v,rfl,?_⟩),Or.inr (by unfold receiver parent; omega)⟩
  change Guard (receiverIndex v)
  unfold Row314CommonRank.Guard Row314SeedContraction.Live314
  have phase : receiverIndex v % 16 = 15 := by unfold receiverIndex s; omega
  rintro (own | six | ⟨g,w,eq,_⟩)
  · omega
  · omega
  · obtain ⟨d,hd⟩ := Nat.pow_dvd_pow 4 (by omega : 4 ≤ g+11)
    change 4^(g+11)=256*d at hd
    rw [hd,Nat.mul_assoc] at eq
    have bits := (receiver_phase v).2
    simp only [receiver, Row314SeedContraction.parent, Row314CommonRank.parent] at bits eq
    omega

/-- Every Ball 1 receiver has fee one at the actual stock Independent rank. -/
theorem receiver_fee (v : ℕ) : fee (receiver v) = 1 := by
  obtain ⟨five,bits⟩ := receiver_phase v
  have ordinary : ¬Row314OwnThreeFourFive.Raised (receiver v) := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  unfold fee
  rw [Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega)]
  exact Row314StratifiedPrice.at_floor grade five ordinary (keep v) (floor v)

theorem receiver_weight (L v : ℕ) :
    Row314TwoFamilyIndependentFootprints.weight L (receiver v) = receiver v := by
  change ThreeRow314Price.weight L fee (Row314TariffBottom.ceiling Row314FootRank.high) (receiver v) = _
  rw [ThreeRow314Price.at_open314 (receiver_live v) (by unfold receiver parent; omega),
    receiver_fee, Nat.one_mul]

/-- A physically smaller Ball 1 receiver is strictly cheaper than any live row-314 caller. -/
theorem order {L h v : ℕ} (live : Live (parent h)) (smaller : receiver v < parent h) :
    Row314TwoFamilyIndependentFootprints.weight L (receiver v) <
      Row314TwoFamilyIndependentFootprints.weight L (parent h) := by
  rw [receiver_weight]
  change receiver v < ThreeRow314Price.weight L fee (Row314TariffBottom.ceiling Row314FootRank.high) (parent h)
  rw [ThreeRow314Price.at_open314 live (by unfold parent; omega)]
  have pos := Row314TwoFamilyPrice.positive CheapSix Shield LowDonors Donors grade (parent h)
  exact Nat.lt_of_lt_of_le smaller (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (parent h) pos)

/-- Existential Ball 1 address form used by the all-shell transfer. -/
theorem order_of_ball {L h c : ℕ} (live : Live (parent h)) (smaller : c < parent h)
    (ball : ∃ t : ℕ, c = parent (127+288*t) ∧ t % 177147 = 95159) :
    Row314TwoFamilyIndependentFootprints.weight L c <
      Row314TwoFamilyIndependentFootprints.weight L (parent h) := by
  obtain ⟨t,address,phase⟩ := ball
  have index : t = s (t/177147) := by unfold s; omega
  rw [index] at address
  subst c
  exact order (v := t/177147) live smaller

#print axioms receiver_fee
#print axioms order_of_ball
end CollatzConjecture.Row314IndependentUnitFloor
