import Collatz.Community.Ledger.Row314TwoFamilyIndependentOne
import Collatz.Community.Ledger.Row314CarrySixShield
import Collatz.Community.Ledger.Row314TwoFamilyLegacy
import Collatz.Community.Ledger.Row314TwoFamilyMenus
import Collatz.Community.Ledger.Row314TwoFamilyDirectPlus
import Collatz.Community.Ledger.Row314TwoFamilyLowerMenu

namespace CollatzConjecture.Row314TwoFamilyIndependentFootprints
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TariffBottom (parent)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000

/-- The companion-six helpers used by height one, by companion six and by the direct companion-five cuts. -/
def CheapSix (b : ℕ) : Prop :=
  Row314TwoFamilyIndependentOne.SixDonor b ∨ (b%4608=946 ∧ ∃ a, Row314CarrySix.Edge a b) ∨ Row314TwoFamilyLower.SixImages b

abbrev Shield := Row314CarrySixShield.Shield CheapSix
abbrev Donors (_ : ℕ) : Prop := False
abbrev Checked := Row314GradedCriterion.Checked Donors
noncomputable abbrev weight (L : ℕ) := Row314TwoFamilyPrice.weight CheapSix Shield LowDonors Donors grade L
abbrev Remaining (L : ℕ) (P : ℕ → Prop) :=
  Row314TariffBottom.Sparse (weight L) Shield (Row314StratifiedPrice.Keep LowDonors Donors) Checked P

theorem previous_shield {b : ℕ} : Shield b → Row314RebookedFootprints.Shield b := Row314CarrySixShield.subset

def Explicit (h : ℕ) : Prop :=
  Row314TariffBottom.Tight Shield (Row314StratifiedPrice.Keep LowDonors Donors) h ∧
  h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h

theorem explicit_subset {h : ℕ} (hit : Explicit h) : Row314StableFootprints.Explicit Donors h := by
  obtain ⟨tight,a,b,c⟩ := hit
  refine ⟨?_,a,b,c⟩
  rcases tight with ⟨one,shield⟩|five
  · exact Or.inl ⟨one,previous_shield shield⟩
  exact Or.inr five


theorem explicit_subset_deep {h : ℕ} (hit : Explicit h) :
    Row314StableFootprints.Explicit Row314DeepStableFootprints.Donors h := by
  obtain ⟨tight,sp,name,all⟩ := explicit_subset hit
  refine ⟨?_,sp,name,fun old => all (Row314GradedCriterion.checked_mono (fun _ hit => False.elim (show False from hit)) old)⟩
  rcases tight with one|⟨five,held⟩
  · exact Or.inl one
  exact Or.inr ⟨five,Row314GradedTransport.keep_mono (fun _ hit => False.elim (show False from hit)) held⟩

/-- All protected companion-five parents now use the low or middle tariff. -/
theorem protected_five_iff (b : ℕ) : Row314StratifiedPrice.Keep LowDonors Donors b ↔
    Row314StratifiedPrice.Floor LowDonors b ∨ Row314StratifiedPrice.Middle b := by
  constructor
  · rintro (base|legacy|⟨t,eq,src⟩)
    · rcases base with f|a|dead
      · exact Or.inr (Or.inl f)
      · exact Or.inl (Or.inl a)
      exact dead.elim
    · exact Or.inl (Or.inr (Or.inl legacy))
    rcases src with f|a|dead
    · exact Or.inr (Or.inr ⟨t,eq,f⟩)
    · exact Or.inl (Or.inr (Or.inr ⟨t,eq,a⟩))
    exact dead.elim
  · rintro ((a|legacy|⟨t,eq,a⟩)|f|⟨t,eq,f⟩)
    · exact Or.inl (Or.inr (Or.inl a))
    · exact Or.inr (Or.inl legacy)
    · exact Or.inr (Or.inr ⟨t,eq,Or.inr (Or.inl a)⟩)
    · exact Or.inl (Or.inl f)
    exact Or.inr (Or.inr ⟨t,eq,Or.inl f⟩)

private theorem own {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ)
    (family : h%2=0) (outside : ¬Shield (parent h)) (live : Live (parent h))
    (below : TriplingAgreementBelowWith (weight L) P (parent h)) : Q P (parent h) :=
  Row314TwoFamilyIndependentOne.paid (fun _ h => Or.inl h) (fun _ h => h.2.elim) (fun _ h => Or.inr (Or.inl h))
    inv family outside live below

private theorem purchases {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Purchases (weight L) Shield (Row314StratifiedPrice.Keep LowDonors Donors) Checked P := by
  constructor
  · intro h group live below
    apply Row314CarrySix.paid (X:=Donors) (L:=L) _ inv group live below
    exact Row314CarrySixShield.order (fun b _ edge residue => Or.inr (Or.inl ⟨residue,b,edge⟩))
  · exact own inv
  · intro h family _ off live below
    exact Row314TwoFamilyPrice.compFive_off_keep inv family off live below
  · intro h tight named _
    exact Row314TwoFamilyLegacy.paid inv (fun _ _ hit => Row314RebookedFootprints.shield_foot (previous_shield hit)) tight named
  intro h paid live below
  rcases paid with cheap|splice|interior|⟨v,rfl,direct|virtual⟩
  · by_cases held : Shield (parent h)
    · exact Row314CheapFlex.cheap_paid inv (Row314TwoFamilyMenus.cheap grade L (fun _ hit => Or.inl hit))
        cheap (Row314RebookedFootprints.shield_foot (previous_shield held)) live below
    exact own inv h (cheap_even cheap) held live below
  · by_cases held : Shield (parent h)
    · exact Row314CheapFlex.splice_paid inv (Row314TwoFamilyMenus.cheap grade L (fun _ hit => Or.inl hit))
        splice (Row314RebookedFootprints.shield_foot (previous_shield held)) live below
    exact own inv h (splice_even splice) held live below
  · by_cases held : Shield (parent h)
    · exact Row314ConditionalInterior.paid (Row314TwoFamilyMenus.interior grade L (fun _ _ h e => .next h e)
        (fun _ hit => Or.inr (Or.inl hit))) inv interior held live below
    exact own inv h (interior_even interior) held live below
  · have e : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [e] at live below ⊢
    exact Row314TwoFamilyDirectPlus.covered inv (Row314TwoFamilyLower.menu (fun _ h => Row314CarrySixShield.direct h) (fun _ h => Or.inr (Or.inr h)))
      (fun _ hit => Or.inr (Or.inr (Or.inl hit))) direct live below
  · have e : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [e] at live below ⊢
    apply Row314VirtualTariff.covered inv _ _ live below
    · intro b donor five good
      rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
      exact (Row314StratifiedPrice.of_A grade five good (Or.inr (Or.inr (Or.inr donor)) : LowDonors b)).le
    exact Row314VirtualTariff.of_local (fun b five => by rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]) virtual


theorem paid_at_high_six {L h : ℕ} (live : Live (parent h)) (six : (parent h)%4608=946)
    (off : ¬CheapSix (parent h)) (old : Row314CommonRank.Paid (Row314GradedCriterion.weight Donors L) h) :
    Row314CommonRank.Paid (weight L) h := by
  apply Row314GradedTransport.paid_of_order _ old
  intro c lt
  have eq : weight L (parent h)=Row314TwoFamilyPrice.gain*Row314GradedCriterion.weight Donors L (parent h) := by
    simp only [weight,Row314GradedCriterion.weight,Row314TwoFamilyPrice.weight,Row314FlexiblePrice.weight,
      Row314TariffBottom.weight,ThreeRow314Price.at_open314 live (show (parent h)%288=82 by unfold parent; omega),
      Row314TwoFamilyPrice.high_six grade six off,Row314TwoFamilyPrice.old_six grade six,←Nat.mul_assoc]
    rfl
  exact (Row314TwoFamilyPrice.weight_domination CheapSix Shield Row314RebookedFootprints.Shield LowDonors Donors L c).trans_lt
    ((Nat.mul_lt_mul_of_pos_left lt (by decide : 0<Row314TwoFamilyPrice.gain)).trans_eq eq.symm)

theorem collatz_iff_remaining {L : ℕ} (big : 2^77<L) : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining L ReachesOne :=
  Row314TariffBottom.collatz_iff_sparse big (Row314TwoFamilyPrice.protected_tariff CheapSix Shield LowDonors Donors grade) (purchases invariant)

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big (Row314TwoFamilyPrice.protected_tariff CheapSix Shield LowDonors Donors grade) (purchases invariant)

#print axioms protected_five_iff
#print axioms explicit_subset_deep
#print axioms explicit_subset
#print axioms paid_at_high_six
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314TwoFamilyIndependentFootprints
