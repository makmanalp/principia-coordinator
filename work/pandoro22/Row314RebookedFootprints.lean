import Collatz.Community.Ledger.Row314FlexibleCriterion
import Collatz.Community.Ledger.Row314RebookCompSix
import Collatz.Community.Ledger.Row314WideSix
import Collatz.Community.Ledger.Row314ImageFoot

namespace CollatzConjecture.Row314RebookedFootprints
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors GradedDonors)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 10000

/-- The only initially protected own-one parents are actual helpers of the funded books. -/
def Seed (b : ℕ) : Prop := Row314RebookCompSix.LegacyH1 b ∨ Row314WideSix.Needed b ∨ Row314RepriceLower.DirectImages b

/-- Protect exactly the seeds and finite chains of interior-comparison helper purchases from them. -/
inductive Shield : ℕ → Prop where
  | seed {b : ℕ} : Seed b → Shield b
  | next {b c : ℕ} : Shield b → Row314ConditionalInterior.Transition b c → Shield c

theorem seed_foot {b : ℕ} (seed : Seed b) : Row314FootRank.Foot b := by
  rcases seed with legacy|replacement|direct
  · exact Row314RebookCompSix.legacy_foot legacy
  · exact Row314WideSix.needed_foot replacement
  · exact Row314ImageFoot.direct direct

theorem shield_foot {b : ℕ} (h : Shield b) : Row314FootRank.Foot b := by
  cases h with
  | seed starts => exact seed_foot starts
  | next _ edge => exact Row314ImageFoot.interior edge

/-- Any other protected set containing the same seeds and closed under the same purchases contains Shield. -/
theorem least {T : ℕ → Prop} (starts : ∀ b, Seed b → T b)
    (stable : ∀ b c, T b → Row314ConditionalInterior.Transition b c → T c) {b : ℕ} (hit : Shield b) : T b := by
  induction hit with
  | seed s => exact starts _ s
  | next _ e ih => exact stable _ _ ih e

/-- Dropping the initial part of each path gives an explicit bound at every finite depth. -/
def Upper : ℕ → ℕ → Prop
  | 0, b => Row314FootRank.Foot b
  | n+1, b => Seed b ∨ ∃ a, Upper n a ∧ Row314ConditionalInterior.Transition a b

theorem shield_in_upper (n : ℕ) {b : ℕ} (hit : Shield b) : Upper n b := by
  induction n generalizing b with
  | zero => exact shield_foot hit
  | succ n ih =>
    cases hit with
    | seed s => exact Or.inl s
    | next h e => exact Or.inr ⟨_,ih h,e⟩

private theorem six {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h, h%16=3 → Live (Row314TariffBottom.parent h) →
      Row314TariffBottom.Goal (Row314FlexibleCriterion.Here Shield L) P h := by
  intro h group live below
  apply Row314RebookCompSix.compSix_paid inv _ group live below
  constructor
  · exact fun _ hit => Shield.seed (Or.inl hit)
  · exact Row314WideSix.replacement
      ⟨fun _ hit => Shield.seed (Or.inr (Or.inl hit)),fun _ hit => Or.inr (Or.inl hit),fun _ hit => hit⟩ inv

abbrev Remaining := Row314FlexibleCriterion.Remaining Shield

theorem collatz_iff_remaining {L : ℕ} (big : 2^77<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining L ReachesOne :=
  Row314FlexibleCriterion.collatz_iff_remaining big (fun _ _ h => shield_foot h)
    (Row314FlexibleCriterion.port invariant (six invariant) (fun _ h => Shield.seed (Or.inr (Or.inr h))) (fun _ _ h e => Shield.next h e))

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  Row314FlexibleCriterion.open_steps_iff_remaining big (fun _ _ h => shield_foot h)
    (Row314FlexibleCriterion.port invariant (six invariant) (fun _ h => Shield.seed (Or.inr (Or.inr h))) (fun _ _ h e => Shield.next h e))

#print axioms shield_in_upper
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314RebookedFootprints
