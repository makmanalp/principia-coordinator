import Collatz.Community.Ledger.Row314PartialSixLegacy
import Collatz.Community.Ledger.Row314PartialSixWide
import Collatz.Community.Ledger.Row314GradedCriterion
namespace CollatzConjecture.Row314PartialSix
open Row314RebookedFootprints (Shield)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)

theorem paid {K : ℕ → Prop} {W : ℕ → ℕ} {X P : ℕ → Prop} {L h : ℕ}
    (move : Order K (Row314GradedCriterion.weight X L) W)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (six : h%16=3) (live : Live (82+288*h))
    (below : Before K W P (82+288*h)) : Q P (82+288*h) := by
  apply Row314PartialSixLegacy.compSix_paid inv (S:=Shield) (A:=LowDonors) (X:=X) (G:=grade) (L:=L) _ six live below
  refine ⟨move,fun _ h => .seed (.inl h),?_⟩
  intro z active small
  apply Row314PartialSixWide.replacement inv (S:=Shield) (A:=LowDonors) (X:=X) (G:=grade) (L:=L) _ z active small
  exact ⟨move,fun _ h => .seed (.inr (.inl h)),fun _ h => .inr (.inl h)⟩

#print axioms paid
end CollatzConjecture.Row314PartialSix
