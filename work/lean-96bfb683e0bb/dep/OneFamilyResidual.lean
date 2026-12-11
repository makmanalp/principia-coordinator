import Collatz.Community.Ledger.OneFamilyPaperSourceRule

/-! # Residual interface for Step on S

`StepOn R`: Step at the one-family rank on the members of `S` that lie in `R`.
A family of parents with Step shrinks the open set only through `stepOnS_of_residual`:
if every member of `S` outside `R` gets Step, then Step on `R` is equivalent to the conjecture
(`collatz_iff_stepOn_residual`). Nothing about any member of S is proved here. -/

namespace CollatzConjecture.OneFamilyResidual
open OneFamilyChainEndToEnd

/-- Step at the one-family rank on `S ∩ R`. -/
def StepOn (R : ℕ → Prop) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ B, 0 < B → TriplingMersenneSupport.S B → R B →
      TriplingAgreementBelowWith V P B → TriplingOneFamilySparseRequests.Q P B

theorem stepOn_true_iff : StepOn (fun _ => True) ↔ StepOnS :=
  ⟨fun h P hp B pB hS below => h P hp B pB hS trivial below,
   fun h P hp B pB hS _ below => h P hp B pB hS below⟩

/-- Covering `S \ R` reduces Step on S to Step on `R`. -/
theorem stepOnS_of_residual {R : ℕ → Prop} (off : StepOn (fun c => ¬ R c))
    (on : StepOn R) : StepOnS := by
  intro P hp B pB hS below
  by_cases h : R B
  · exact on P hp B pB hS h below
  · exact off P hp B pB hS h below

/-- With `S \ R` covered, Step on `R` is exactly the conjecture. -/
theorem collatz_iff_stepOn_residual {R : ℕ → Prop} (off : StepOn (fun c => ¬ R c)) :
    (∀ n, 0 < n → ReachesOne n) ↔ StepOn R := by
  constructor
  · intro h
    have s := OneFamilyPaperSourceRule.collatz_iff_stepOnS.mp h
    exact fun P hp B pB hS _ below => s P hp B pB hS below
  · intro on
    exact OneFamilyPaperSourceRule.collatz_iff_stepOnS.mpr (stepOnS_of_residual off on)

/-- The official form from a covered complement and Step on the residual. -/
theorem official_of_residual {R : ℕ → Prop} (off : StepOn (fun c => ¬ R c))
    (on : StepOn R) (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1 :=
  OneFamilyPaperSourceRule.official_of_stepOnS (stepOnS_of_residual off on) n hn

#print axioms stepOnS_of_residual
#print axioms collatz_iff_stepOn_residual
#print axioms official_of_residual
end CollatzConjecture.OneFamilyResidual
