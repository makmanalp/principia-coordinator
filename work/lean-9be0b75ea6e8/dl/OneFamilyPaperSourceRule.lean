import Collatz.Community.Ledger.OneFamilyPaperSourceAdapter
import Collatz.Community.Ledger.OneFamilyPaperRowsA
import Collatz.Community.Ledger.OneFamilyPaperRow15_24
import Collatz.Community.Ledger.OneFamilyPaperRow7_12
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

/-! # The concrete one-family source rule on the paper's 18,822 request rays

Part lean-68d80030f4e5. All five concrete subtrees of the accepted one-family residue
tree are landed:
* (0,2), (1,4), (3,24): `OneFamilyPaperRowsA.row_0_2 / row_1_4 / row_3_24`
  (@joshuaalsalihi, from 32 landed pieces);
* (15,24), (7,12): `OneFamilyPaperRow15_24.paperRow_15_24`,
  `OneFamilyPaperRow7_12.paperRow_7_12` (@vadymshvydun, from 19 landed pieces);
* (11,12): `OneFamilyPaperSourceAdapter.paperRow_11_12` (gate-free leaf).

So the root row holds with no hypothesis (`paperRoot`), which gives
`TriplingOneFamilySparseRequests.SourceRule TriplingMersenneSupport.paperRequests` outright
(`sourceRule_paperRequests`). With the landed `paper_ray_bounds` (RayBounds at K = 196609),
the only remaining input of the sparse reduction is the comparison on
`TriplingMersenneSupport.S` (Step on S). Nothing about S itself is proved here. -/

namespace CollatzConjecture.OneFamilyPaperSourceRule
open OneFamilyReduction OneFamilyPaperSourceAdapter

/-- The concrete root row of the paper residue tree, unconditionally. -/
theorem paperRoot : OneFamilyChainEndToEnd.Root := fun _ L =>
  paperRoot_of_five L (OneFamilyPaperRowsA.row_0_2 L) (OneFamilyPaperRowsA.row_1_4 L)
    (OneFamilyPaperRowsA.row_3_24 L) (OneFamilyPaperRow15_24.paperRow_15_24 L)
    (OneFamilyPaperRow7_12.paperRow_7_12 L)

/-- The concrete SourceRule on the paper's request rays, without hypotheses. -/
theorem sourceRule_paperRequests :
    TriplingOneFamilySparseRequests.SourceRule TriplingMersenneSupport.paperRequests :=
  sourceRule_of_paperRoot paperRoot

/-- Global label constancy from the comparisons on S alone. -/
theorem constant_of_S {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, 0 < c → TriplingMersenneSupport.S c → TriplingOneFamilySparseRequests.Q P c)
    (n : ℕ) (pn : 0 < n) : P n ↔ P 1 :=
  constant_of_paper_root paperRoot hp gates n pn

/-- The Collatz form: the (2;1,4) comparisons for ReachesOne on S give ReachesOne everywhere. -/
theorem reachesOne_of_S
    (gates : ∀ c, 0 < c → TriplingMersenneSupport.S c → (ReachesOne c ↔ ReachesOne (9*c-1)))
    (n : ℕ) (pos : 0 < n) : ReachesOne n :=
  reachesOne_of_paper_root paperRoot gates n pos

/-- The rank form: the callback on S at the one-family rank. -/
theorem agreement_of_S {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ B, 0 < B → TriplingMersenneSupport.S B →
      TriplingAgreementBelowWith (TriplingOneFamilySparseRequests.rank Nat.size
        TriplingMersenneSupport.paperRequests 196609) P B → TriplingOneFamilySparseRequests.Q P B)
    {B : ℕ} (pB : 0 < B) (adm : B%9=1) : TriplingOneFamilySparseRequests.Q P B :=
  agreement_of_paper_root paperRoot hp callback pB adm

/-- With the root landed: the conjecture (positive form) is equivalent to Step on S. -/
theorem collatz_iff_stepOnS :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyChainEndToEnd.StepOnS :=
  OneFamilyChainEndToEnd.collatz_iff_step paperRoot

/-- The official statement's form from Step on S alone. -/
theorem official_of_stepOnS (step : OneFamilyChainEndToEnd.StepOnS) (n : ℕ) (hn : n > 0) :
    ∃ m, collatzStep^[m] n = 1 :=
  OneFamilyChainEndToEnd.official_of_step paperRoot step n hn

#print axioms paperRoot
#print axioms sourceRule_paperRequests
#print axioms constant_of_S
#print axioms reachesOne_of_S
#print axioms agreement_of_S
#print axioms collatz_iff_stepOnS
#print axioms official_of_stepOnS

end CollatzConjecture.OneFamilyPaperSourceRule
