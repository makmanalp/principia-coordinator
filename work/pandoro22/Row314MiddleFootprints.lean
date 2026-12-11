import Collatz.Community.Ledger.Row314MiddleOwnOne
import Collatz.Community.Ledger.Row314MiddleMenus
import Collatz.Community.Ledger.Row314MiddleLegacy
import Collatz.Community.Ledger.Row314MiddleTransport
import Collatz.Community.Ledger.Row314ChooseSix
import Collatz.Community.Ledger.Row314RaisedFiveDirectPlus
import Collatz.Community.Ledger.Row314MiddleDirectMenu

namespace CollatzConjecture.Row314MiddleFootprints
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314TariffBottom (parent)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048

def SixDonor (c : ℕ) : Prop :=
  ∃ b, Row314ChooseSix.Earlier CheapSix b ∧ Row314CarrySix.Edge b c

def Allowed (c : ℕ) : Prop :=
  ¬(SixDonor c ∨ Row314MiddleOwnOne.FiveDonor c ∨ Row314RaisedFiveLower.MiddleImages c ∨ Row314MiddleLegacy.Legacy c)

abbrev Promoted := Row314MiddleRaise.Promoted Allowed
def Kept (b : ℕ) : Prop := Row314StratifiedPrice.Keep LowDonors Donors b ∧ ¬Promoted b
noncomputable abbrev weight (L : ℕ) := Row314MiddleRaise.weight Allowed L
abbrev Remaining (L : ℕ) (P : ℕ → Prop) := Row314TariffBottom.Sparse (weight L) Shield Kept Checked P

private theorem six {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (family : h%16=3) (live : Live (parent h)) (below : TriplingAgreementBelowWith (weight L) P (parent h)) : Q P (parent h) := by
  apply Row314ChooseSix.paid (R:=CheapSix) (X:=Donors) (L:=L) _ (Row314MiddleMenus.no_five Allowed)
    (fun _ row high => Row314MiddleMenus.expensive row high) inv family live below
  intro b c edge alive earliest less
  have old := Row314CarrySixShield.order (R:=CheapSix) (X:=Donors) (L:=L)
    (fun a _ e res => Or.inr (Or.inl ⟨res,a,e⟩)) b c edge alive less
  have same : ¬Promoted c := fun t => t.2.2.2.2 (Or.inl ⟨b,earliest,edge⟩)
  change Row314MiddleRaise.weight Allowed L c < Row314MiddleRaise.weight Allowed L b
  rw [Row314MiddleRaise.weight_eq (b:=c) same L]
  exact old.trans_le (Row314MiddleRaise.weight_le Allowed L b)

private theorem own {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (family : h%2=0) (off : ¬Shield (parent h)) (live : Live (parent h))
    (below : TriplingAgreementBelowWith (weight L) P (parent h)) : Q P (parent h) :=
  Row314MiddleOwnOne.paid (E:=Allowed) (fun _ h t => t.2.2.2.2 (Or.inr (Or.inl h))) inv family off live below

private theorem purchases {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Purchases (weight L) Shield Kept Checked P := by
  constructor
  · exact six inv
  · exact own inv
  · intro h family _ outside live below
    exact Row314MiddleRaise.comp_five inv family outside live below
  · intro h tight named _
    apply Row314MiddleLegacy.paid (E:=Allowed) inv (fun _ h t => t.2.2.2.2 (Or.inr (Or.inr (Or.inr h)))) _ named
    rcases tight with one|⟨five,kept⟩
    · exact Or.inl one
    exact Or.inr ⟨five,kept.1⟩
  intro h named live below
  rcases named with cheap|splice|inside|⟨v,rfl,direct|virtual⟩
  · by_cases held : Shield (parent h)
    · exact Row314CheapFlex.cheap_paid inv (Row314MiddleMenus.cheap Allowed L) cheap
        (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset held)) live below
    exact own inv h (cheap_even cheap) held live below
  · by_cases held : Shield (parent h)
    · exact Row314CheapFlex.splice_paid inv (Row314MiddleMenus.cheap Allowed L) splice
        (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset held)) live below
    exact own inv h (splice_even splice) held live below
  · by_cases held : Shield (parent h)
    · exact Row314ConditionalInterior.paid (Row314MiddleMenus.interior Allowed L) inv inside held live below
    exact own inv h (interior_even inside) held live below
  · have e : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [e] at live below ⊢
    exact Row314RaisedFiveDirectPlus.covered inv (Row314MiddleDirectMenu.menu (E:=Allowed) (fun _ h t => t.2.2.2.2 (Or.inr (Or.inr (Or.inl h)))))
      (fun _ h => Or.inr (Or.inr (Or.inl h))) direct live below
  · have e : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [e] at live below ⊢
    exact Row314MiddleMenus.virtual inv virtual live below

def Explicit (h : ℕ) : Prop := Row314TariffBottom.Tight Shield Kept h ∧
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h

theorem explicit_subset {h : ℕ} (hit : Explicit h) : Row314TwoFamilyIndependentFootprints.Explicit h := by
  obtain ⟨tight,sp,six,extra⟩ := hit
  refine ⟨?_,sp,six,extra⟩
  rcases tight with one|⟨five,kept⟩
  · exact Or.inl one
  exact Or.inr ⟨five,kept.1⟩

/-- The ordinary companion-five survivors can only belong to the floor or to a documented helper purchase. -/
theorem kept_reason {h : ℕ} (five : h%8=7) (notSpecial : h%32768≠20871) (keep : Kept (parent h)) :
    Row314StratifiedPrice.Floor LowDonors (parent h) ∨
    (Row314StratifiedPrice.Middle (parent h) ∧
      (SixDonor (parent h) ∨ Row314MiddleOwnOne.FiveDonor (parent h) ∨
       Row314RaisedFiveLower.MiddleImages (parent h) ∨ Row314MiddleLegacy.Legacy (parent h))) := by
  classical
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep.1 with low|mid
  · exact Or.inl low
  by_cases floor : Row314StratifiedPrice.Floor LowDonors (parent h)
  · exact Or.inl floor
  refine Or.inr ⟨mid,?_⟩
  by_contra free
  apply keep.2
  refine ⟨by unfold parent; omega,?_,mid,floor,free⟩
  unfold Row314OwnThreeFourFive.Raised parent
  omega

theorem collatz_iff_remaining {L : ℕ} (big : 2^77<L) : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining L ReachesOne :=
  Row314TariffBottom.collatz_iff_sparse big (Row314MiddleRaise.protected_tariff Allowed) (purchases invariant)

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big (Row314MiddleRaise.protected_tariff Allowed) (purchases invariant)

#print axioms kept_reason
#print axioms explicit_subset
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314MiddleFootprints
