import Collatz.Community.Ledger.HeightTwoWideBook
import Collatz.Community.Ledger.HeightTwoChainFrontier

namespace CollatzConjecture.HeightTwoWideFrontier
open Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)

def extra (b : ℕ) := HeightTwoWideBook.covered b || HeightTwoChainBook.covered b
def root (b : ℕ) := extra b || HeightTwoLargeFrontier.root b
def frontier := BoundedRepresentativePurchase.guarded root HeightTwoChainWall.callbacks
  ReverseTypedFrontier.size

/-- The added root checks work with any funded callback menu at this rank. -/
theorem extend {F : IndependentParentFrontier.Menu} (funded : IndependentParentFrontier.Refines
    ScaledResidualRecursion.frontier F) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d ∈ BoundedRepresentativePurchase.guarded root F ReverseTypedFrontier.size b, Q P d) :=
  HeightTwoLargeFrontier.extend funded inv extra fun _ _ below h =>
    (Bool.or_eq_true_iff.mp h).elim (HeightTwoWideBook.pay inv below) (HeightTwoChainBook.pay inv below)

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b → ∀ d ∈ frontier b, Q P d) :=
  extend (IndependentParentFrontier.trans MixedCurrentParentUnion.receipts
    (MixedSecondGuardedCriterion.refines _)) inv

theorem empty {q : ℕ} (hit : HeightTwoWideBook.accepts q = true) :
    frontier (HeightTwoLiteralPrice.parent q) = ∅ := by
  simp [frontier, BoundedRepresentativePurchase.guarded, root, extra,
    HeightTwoWideBook.covered_parent, hit]

theorem subset (b : ℕ) : frontier b ⊆ HeightTwoChainFrontier.frontier b := by
  cases h : HeightTwoWideBook.covered b <;>
    simp [frontier, HeightTwoChainFrontier.frontier, BoundedRepresentativePurchase.guarded,
      root, extra, HeightTwoChainFrontier.root, h]

/-- One fixed two-donor positive word buys this whole ternary progression. -/
theorem ternary69 (q : ℕ) (phase : q % 243 = 69) :
    frontier (HeightTwoLiteralPrice.parent q) = ∅ :=
  empty (HeightTwoWideBook.accept69 q phase)

#print axioms extend
#print axioms criterion
#print axioms subset
#print axioms ternary69
end CollatzConjecture.HeightTwoWideFrontier
