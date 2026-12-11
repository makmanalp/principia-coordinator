import Collatz.Community.Ledger.Row314FlexibleOne
import Collatz.Community.Ledger.Row314FlexibleLegacy
import Collatz.Community.Ledger.Row314CheapFlexCuts
import Collatz.Community.Ledger.Row314VirtualTariff
import Collatz.Community.Ledger.Row314FlexibleLowerMenus

namespace CollatzConjecture.Row314FlexibleCriterion
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors GradedDonors Checked)
open Row314FlexiblePrice (price weight)
open Row314TariffBottom (parent)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

noncomputable abbrev Here (S : ℕ → Prop) (L : ℕ) := weight S LowDonors GradedDonors grade L

/-- A complete equivalence with the earlier companion-five mask and a variable own-one mask. -/
def Remaining (S : ℕ → Prop) (L : ℕ) (P : ℕ → Prop) :=
  Row314TariffBottom.Sparse (Here S L) S (Row314StratifiedPrice.Keep LowDonors GradedDonors) Checked P

structure Port (S : ℕ → Prop) (L : ℕ) (P : ℕ → Prop) : Prop where
  six : ∀ h, h%16=3 → Live (parent h) → Row314TariffBottom.Goal (Here S L) P h
  inside : ∀ h, Row314JointInterior.Interior h → Live (parent h) → Row314TariffBottom.Goal (Here S L) P h
  direct : ∀ v, Row314StratDirectPlus.Cells LowDonors GradedDonors grade v → Live (2098+2304*v) →
    TriplingAgreementBelowWith (Here S L) P (2098+2304*v) → Q P (2098+2304*v)

private theorem interior_even {h : ℕ} (inside : Row314JointInterior.Interior h) : h%2=0 := by
  rcases inside with cell|cell|cell
  · unfold Row314JointInterior.Part0 at cell
    omega
  · unfold Row314JointInterior.Part1 at cell
    omega
  · unfold Row314JointInterior.Part2 at cell
    omega

theorem port {S : ℕ → Prop} {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (six : ∀ h, h%16=3 → Live (parent h) → Row314TariffBottom.Goal (Here S L) P h)
    (protect : ∀ b, Row314RepriceLower.DirectImages b → S b)
    (closed : ∀ b c, S b → Row314ConditionalInterior.Transition b c → S c) : Port S L P := by
  refine ⟨six,?_,?_⟩
  · intro h inside live below
    by_cases enabled : S (parent h)
    · exact Row314ConditionalInterior.paid (Row314FlexibleLowerMenus.interior closed (fun _ hit => Or.inr (Or.inl hit))) inv inside enabled live below
    exact Row314FlexibleOne.paid (fun _ x => x) inv (interior_even inside) enabled live below
  · intro v receipt live below
    exact Row314CarryDirectPlus.covered inv (Row314FlexibleLowerMenus.direct protect)
      (fun _ x => Or.inr (Or.inr (Or.inl x))) receipt live below

private theorem buys {S : ℕ → Prop} {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (subset : ∀ b, b%576=82 → S b → Row314FootRank.Foot b) (port : Port S L P) :
    Row314TariffBottom.Purchases (Here S L) S (Row314StratifiedPrice.Keep LowDonors GradedDonors) Checked P := by
  refine ⟨port.six,?_,?_,?_,?_⟩
  · intro h one off live below
    exact Row314FlexibleOne.paid (fun _ x => x) inv one off live below
  · intro h five _ off live below
    exact Row314FlexiblePrice.compFive_off_keep inv five off live below
  · intro h tight named _
    exact Row314FlexibleLegacy.paid inv subset tight named
  intro h paid live below
  have menu : Row314CheapFlex.Menu (Here S L) :=
    Row314CheapFlex.flexible_menu grade L (fun _ hit => Or.inl hit)
  rcases paid with cheap|splice|interior|⟨v,rfl,direct|virtual⟩
  · by_cases fo : Row314FootRank.Foot (parent h)
    · exact Row314CheapFlex.cheap_paid inv menu cheap fo live below
    exact Row314FlexibleOne.paid (fun _ x => x) inv (cheap_even cheap)
      (fun s => fo (subset _ (by unfold parent; have := cheap_even cheap; omega) s)) live below
  · by_cases fo : Row314FootRank.Foot (parent h)
    · exact Row314CheapFlex.splice_paid inv menu splice fo live below
    exact Row314FlexibleOne.paid (fun _ x => x) inv (splice_even splice)
      (fun s => fo (subset _ (by unfold parent; have := splice_even splice; omega) s)) live below
  · exact port.inside h interior live below
  · have eq : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [eq] at live below ⊢
    exact port.direct v direct live below
  · have eq : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [eq] at live below ⊢
    apply Row314VirtualTariff.covered inv _ _ live below
    · intro b donor five good
      rw [Row314FlexiblePrice.at_not_one grade (by omega)]
      exact (Row314StratifiedPrice.of_A grade five good (Or.inr (Or.inr (Or.inr donor)) : LowDonors b)).le
    exact Row314VirtualTariff.of_local (fun b five => (Row314FlexiblePrice.at_not_one grade (by omega)).ge) virtual

theorem collatz_iff_remaining {S : ℕ → Prop} {L : ℕ} (big : 2^77<L)
    (subset : ∀ b, b%576=82 → S b → Row314FootRank.Foot b) (port : Port S L ReachesOne) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining S L ReachesOne :=
  Row314TariffBottom.collatz_iff_sparse big (Row314FlexiblePrice.protected_tariff S LowDonors GradedDonors grade) (buys invariant subset port)

theorem open_steps_iff_remaining {S : ℕ → Prop} {L : ℕ} (big : 2^77<L)
    (subset : ∀ b, b%576=82 → S b → Row314FootRank.Foot b) (port : Port S L ReachesOne) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining S L ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big (Row314FlexiblePrice.protected_tariff S LowDonors GradedDonors grade) (buys invariant subset port)

#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314FlexibleCriterion
