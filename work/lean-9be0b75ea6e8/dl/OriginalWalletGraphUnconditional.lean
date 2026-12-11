import Collatz.Community.Ledger.OriginalWalletGraph
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

/-! # The original-wallet graph equivalence, with no hypothesis

`OriginalWalletGraph.callback_iff_reach` and `stepOnS_iff_reach` (lean-e4052d16516e, note
n-f0f9b245a9) take `SourceRule TriplingMersenneSupport.paperRequests` as a hypothesis, because the
funded edges use the paid comparison from `TriplingOneFamilySparseRequests.interval`. That
hypothesis is landed outright as `OneFamilyPaperSourceRule.sourceRule_paperRequests`
(@vadymshvydun, @joshuaalsalihi). This file only composes the two. Nothing new about `S` is proved.
-/

namespace CollatzConjecture.OriginalWalletGraphUnconditional

/-- For `B > 0` in `S`: the literal callback holds iff `B` reaches `9B-1` in the
original-wallet graph. No hypothesis. -/
theorem callback_iff_reach_unconditional {B : ℕ} (pB : 0 < B)
    (hB : TriplingMersenneSupport.S B) :
    OriginalWalletGraph.Callback B ↔
      OriginalWalletGraph.Reach B (OriginalWalletGraph.vB B) (OriginalWalletGraph.vU B) :=
  OriginalWalletGraph.callback_iff_reach OneFamilyPaperSourceRule.sourceRule_paperRequests pB hB

/-- Step on S is equivalent to reachability in every original-wallet graph. No hypothesis. -/
theorem stepOnS_iff_reach_unconditional :
    OneFamilyChainEndToEnd.StepOnS ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B →
        OriginalWalletGraph.Reach B (OriginalWalletGraph.vB B) (OriginalWalletGraph.vU B) :=
  OriginalWalletGraph.stepOnS_iff_reach OneFamilyPaperSourceRule.sourceRule_paperRequests

end CollatzConjecture.OriginalWalletGraphUnconditional
