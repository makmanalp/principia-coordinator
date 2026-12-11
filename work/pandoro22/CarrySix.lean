import Collatz.Community.Ledger.Row314CarrySix
import Collatz.Community.Ledger.Row314TwoFamilyPrice

namespace CollatzConjecture.Row314CarrySixShield
open ThreeHeightSixGateCertificates (value)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314CarrySix (Edge)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option exponentiation.threshold 2048
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

/-- Earlier height-one helpers remain inexpensive exactly when required by a
direct comparison, an inexpensive companion-six source, or an interior path
from one of those sources. -/
inductive Shield (R : ℕ → Prop) : ℕ → Prop where
  | seed {c : ℕ} : Row314RebookedFootprints.Shield c →
      (Row314RepriceLower.DirectImages c ∨ ∃ b, R b ∧ Edge b c) → Shield R c
  | next {b c : ℕ} : Shield R b → Row314ConditionalInterior.Transition b c → Shield R c

theorem subset {R : ℕ → Prop} {b} (hit : Shield R b) : Row314RebookedFootprints.Shield b := by
  induction hit with
  | seed old _ => exact old
  | next _ step ih => exact .next ih step

theorem direct {R : ℕ → Prop} {b} (hit : Row314RepriceLower.DirectImages b) : Shield R b :=
  .seed (.seed (.inr (.inr hit))) (.inl hit)

theorem edge_six {b c} (edge : Edge b c) : b%4608=946 := by
  obtain ⟨f,gs,reg,g,_,t,rfl,_⟩ := edge
  have residues : f.constant%4608=946 ∧ f.slope%4608=0 := by cases reg <;> decide +kernel
  exact mod_val f t _ _ residues.1 residues.2

theorem order {R X : ℕ → Prop} {L : ℕ}
    (requires : ∀ b c, Edge b c → c%4608=946 → R c) :
    Row314CarrySix.Order (Row314GradedCriterion.weight X L)
      (Row314TwoFamilyPrice.weight R (Shield R) LowDonors X grade L) := by
  intro b c edge live old
  have six := edge_six edge
  let T := Row314RebookedFootprints.Shield
  let S := Shield R
  let V := Row314FlexiblePrice.weight T LowDonors X grade L
  let W := Row314TwoFamilyPrice.weight R S LowDonors X grade L
  change V c < V b at old
  change W c < W b
  have equality (z : ℕ) (same : Row314TwoFamilyPrice.price R S LowDonors X grade z =
      Row314FlexiblePrice.price T LowDonors X grade z) : W z=V z := by
    by_cases active : Live z ∧ z%288=82
    · simp only [W,V,Row314TwoFamilyPrice.weight,Row314FlexiblePrice.weight,
        Row314TariffBottom.weight,ThreeRow314Price.at_open314 active.1 active.2,same]
    simp only [W,V,Row314TwoFamilyPrice.weight,Row314FlexiblePrice.weight,
      Row314TariffBottom.weight,ThreeRow314Price.at_protected active]
  by_cases hit : R b
  · have src : W b=V b := equality _ ((Row314TwoFamilyPrice.low_six grade six hit).trans
        (Row314TwoFamilyPrice.old_six grade six).symm)
    have dst : W c=V c := by
      apply equality
      by_cases otherSix : c%4608=946
      · rw [Row314TwoFamilyPrice.low_six grade otherSix (requires b c edge otherSix),
          Row314TwoFamilyPrice.old_six grade otherSix]
      rw [Row314TwoFamilyPrice.off_six grade otherSix]
      by_cases one : c%576=82
      · by_cases oldShield : T c
        · have newShield : S c := .seed oldShield (.inr ⟨b,hit,edge⟩)
          rw [Row314FlexiblePrice.at_low grade one newShield,Row314FlexiblePrice.at_low grade one oldShield]
        have outside : ¬ S c := fun h => oldShield (subset h)
        rw [Row314FlexiblePrice.at_grade grade one outside,Row314FlexiblePrice.at_grade grade one oldShield]
      rw [Row314FlexiblePrice.at_not_one grade one,Row314FlexiblePrice.at_not_one grade one]
    rwa [dst,src]
  have src : W b=Row314TwoFamilyPrice.gain*V b := by
    simp only [W,V,Row314TwoFamilyPrice.weight,Row314FlexiblePrice.weight,Row314TariffBottom.weight,
      ThreeRow314Price.at_open314 live (show b%288=82 by omega),Row314TwoFamilyPrice.high_six grade six hit,
      Row314TwoFamilyPrice.old_six grade six,←Nat.mul_assoc]
    rfl
  exact (Row314TwoFamilyPrice.weight_domination R S T LowDonors X L c).trans_lt
    ((Nat.mul_lt_mul_of_pos_left old (by decide : 0<Row314TwoFamilyPrice.gain)).trans_eq src.symm)

#print axioms subset
#print axioms order
end CollatzConjecture.Row314CarrySixShield
