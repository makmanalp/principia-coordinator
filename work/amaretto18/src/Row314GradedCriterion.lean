import Collatz.Community.Ledger.Row314GradedTransport
import Collatz.Community.Ledger.Row314GradeFreeSix
namespace CollatzConjecture.Row314GradedCriterion
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314RebookedFootprints (Shield)
open Row314TariffBottom (parent)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 2048
set_option maxRecDepth 40000

noncomputable abbrev weight (X : ℕ → Prop) (L : ℕ) := Row314FlexiblePrice.weight Shield LowDonors X grade L

def Checked (X : ℕ → Prop) (h : ℕ) : Prop :=
  Row314CheapOne.Cheap h ∨ Row314CheapOneSplice.Splice h ∨ Row314JointInterior.Interior h ∨
    ∃ v, h=7+8*v ∧ (Row314StratDirectPlus.Cells LowDonors X grade v ∨ Row314VirtualLocalRays.Cells LowDonors X grade v)

def Remaining (X : ℕ → Prop) (L : ℕ) (P : ℕ → Prop) : Prop :=
  Row314TariffBottom.Sparse (weight X L) Shield (Row314StratifiedPrice.Keep LowDonors X) (Checked X) P

def OwnOne (X : ℕ → Prop) (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, h%2=0 → ¬Shield (parent h) → Live (parent h) → Row314TariffBottom.Goal (weight X L) P h

private theorem transferRow314StratDirect {X Y : ℕ → Prop} (sub : ∀ b, Y b → X b) {v : ℕ}
    (hit : Row314StratDirect.Cells LowDonors X grade v) : Row314StratDirect.Cells LowDonors Y grade v := by
  cases hit with
  | cell23328_14244 z grow => exact .cell23328_14244 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell73728_14126 z grow => exact .cell73728_14126 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell124416_6569 z grow => exact .cell124416_6569 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell209952_162852 z grow => exact .cell209952_162852 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell209952_22884 z grow => exact .cell209952_22884 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell209952_149028 z grow => exact .cell209952_149028 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell209952_156804 z grow => exact .cell209952_156804 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell209952_100644 z grow => exact .cell209952_100644 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell209952_86820 z grow => exact .cell209952_86820 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell209952_92868 z grow => exact .cell209952_92868 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell209952_16836 z grow => exact .cell209952_16836 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell331776_75627 z grow => exact .cell331776_75627 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell373248_173028 z grow => exact .cell373248_173028 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell373248_297444 z grow => exact .cell373248_297444 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell373248_48612 z grow => exact .cell373248_48612 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell373248_283620 z grow => exact .cell373248_283620 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell663552_30510 z grow => exact .cell663552_30510 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell663552_176252 z grow => exact .cell663552_176252 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell663552_480407 z grow => exact .cell663552_480407 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell663552_102524 z grow => exact .cell663552_102524 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell663552_332951 z grow => exact .cell663552_332951 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell663552_659580 z grow => exact .cell663552_659580 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell663552_38039 z grow => exact .cell663552_38039 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell663552_111767 z grow => exact .cell663552_111767 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell663552_471164 z grow => exact .cell663552_471164 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell663552_397436 z grow => exact .cell663552_397436 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell663552_510135 z grow => exact .cell663552_510135 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell663552_28796 z grow => exact .cell663552_28796 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell663552_406679 z grow => exact .cell663552_406679 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell786432_537694 z grow => exact .cell786432_537694 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell786432_54092 z grow => exact .cell786432_54092 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell1048576_991247 z grow => exact .cell1048576_991247 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell4194304_1393164 z grow => exact .cell4194304_1393164 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell6291456_2210572 z grow => exact .cell6291456_2210572 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell6291456_3241658 z grow => exact .cell6291456_3241658 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell6291456_1144506 z grow => exact .cell6291456_1144506 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell8388608_2245516 z grow => exact .cell8388608_2245516 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell8388608_8367245 z grow => exact .cell8388608_8367245 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell8388608_2337561 z grow => exact .cell8388608_2337561 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell8388608_3867993 z grow => exact .cell8388608_3867993 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell9437184_4338562 z grow => exact .cell9437184_4338562 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
private theorem transferRow314StratDirectMore {X Y : ℕ → Prop} (sub : ∀ b, Y b → X b) {v : ℕ}
    (hit : Row314StratDirectMore.Cells LowDonors X grade v) : Row314StratDirectMore.Cells LowDonors Y grade v := by
  cases hit with
  | cell1492992_486921 z grow => exact .cell1492992_486921 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell1990656_1217687 z grow => exact .cell1990656_1217687 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell1990656_1871996 z grow => exact .cell1990656_1871996 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell1990656_1577084 z grow => exact .cell1990656_1577084 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | cell1990656_1512599 z grow => exact .cell1990656_1512599 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
private theorem transferRow314VirtualLocalRays {X Y : ℕ → Prop} (sub : ∀ b, Y b → X b) {v : ℕ}
    (hit : Row314VirtualLocalRays.Cells LowDonors X grade v) : Row314VirtualLocalRays.Cells LowDonors Y grade v := by
  cases hit with
  | c23748 z grow => exact .c23748 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | c70404 z grow => exact .c70404 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | c74724 z grow => exact .c74724 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | c96324 z grow => exact .c96324 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | c98916 z grow => exact .c98916 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | c101508 z grow => exact .c101508 z (grow.trans (Row314GradedTransport.price_mono grade sub _))
  | c109284 z grow => exact .c109284 z (grow.trans (Row314GradedTransport.price_mono grade sub _))

/-- Narrowing the graded support preserves every previously named certificate. -/
theorem checked_mono {X Y : ℕ → Prop} (sub : ∀ b, Y b → X b) {h : ℕ}
    (hit : Checked X h) : Checked Y h := by
  rcases hit with cheap|splice|inside|⟨v,rfl,(direct|more)|virtual⟩
  · exact Or.inl cheap
  · exact Or.inr (Or.inl splice)
  · exact Or.inr (Or.inr (Or.inl inside))
  · exact Or.inr (Or.inr (Or.inr ⟨v,rfl,Or.inl (Or.inl (transferRow314StratDirect sub direct))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨v,rfl,Or.inl (Or.inr (transferRow314StratDirectMore sub more))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨v,rfl,Or.inr (transferRow314VirtualLocalRays sub virtual)⟩))

private theorem purchases {X : ℕ → Prop} {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (own : OwnOne X L P) :
    Row314TariffBottom.Purchases (weight X L) Shield (Row314StratifiedPrice.Keep LowDonors X) (Checked X) P := by
  constructor
  · intro h group live below
    apply Row314RebookCompSix.compSix_paid inv _ group live below
    constructor
    · exact fun _ hit => Shield.seed (Or.inl hit)
    · exact Row314GradeFreeSix.replacement
        ⟨fun _ hit => Shield.seed (Or.inr (Or.inl hit)),fun _ hit => Or.inr (Or.inl hit)⟩ inv
  · exact own
  · intro h family _ off live below
    exact Row314FlexiblePrice.compFive_off_keep inv family off live below
  · intro h tight named _
    exact Row314FlexibleLegacy.paid inv (fun _ _ hit => Row314RebookedFootprints.shield_foot hit) tight named
  intro h paid live below
  rcases paid with cheap|splice|interior|⟨v,rfl,direct|virtual⟩
  · by_cases held : Shield (parent h)
    · exact Row314CheapFlex.cheap_paid inv (Row314CheapFlex.flexible_menu grade L (fun _ hit => Or.inl hit))
        cheap (Row314RebookedFootprints.shield_foot held) live below
    exact own h (cheap_even cheap) held live below
  · by_cases held : Shield (parent h)
    · exact Row314CheapFlex.splice_paid inv (Row314CheapFlex.flexible_menu grade L (fun _ hit => Or.inl hit))
        splice (Row314RebookedFootprints.shield_foot held) live below
    exact own h (splice_even splice) held live below
  · by_cases held : Shield (parent h)
    · exact Row314ConditionalInterior.paid (Row314FlexibleLowerMenus.interior (fun _ _ h e => Shield.next h e)
        (fun _ hit => Or.inr (Or.inl hit))) inv interior held live below
    exact own h (interior_even interior) held live below
  · have e : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [e] at live below ⊢
    exact Row314CarryDirectPlus.covered inv (Row314FlexibleLowerMenus.direct (fun _ h => Shield.seed (Or.inr (Or.inr h))))
      (fun _ hit => Or.inr (Or.inr (Or.inl hit))) direct live below
  · have e : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [e] at live below ⊢
    apply Row314VirtualTariff.covered inv _ _ live below
    · intro b donor five good
      rw [Row314FlexiblePrice.at_not_one grade (by omega)]
      exact (Row314StratifiedPrice.of_A grade five good (Or.inr (Or.inr (Or.inr donor)) : LowDonors b)).le
    exact Row314VirtualTariff.of_local (fun b five => (Row314FlexiblePrice.at_not_one grade (by omega)).ge) virtual

theorem collatz_iff_remaining {X : ℕ → Prop} {L : ℕ} (big : 2^77<L) (own : OwnOne X L ReachesOne) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining X L ReachesOne :=
  Row314TariffBottom.collatz_iff_sparse big (Row314FlexiblePrice.protected_tariff Shield LowDonors X grade) (purchases invariant own)

theorem open_steps_iff_remaining {X : ℕ → Prop} {L : ℕ} (big : 2^77<L) (own : OwnOne X L ReachesOne) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining X L ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big (Row314FlexiblePrice.protected_tariff Shield LowDonors X grade) (purchases invariant own)

#print axioms checked_mono
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314GradedCriterion
