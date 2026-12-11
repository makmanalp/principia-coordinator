import Collatz.Community.Ledger.OriginalWalletGraph
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! # Collatz iff the two arms merge on `S ∩ Residual4` (meet form and drop form)

Statement of @mali's note n-9cea713079, Theorem 1 (write-up n-653bbc6bf2), part lean-5d798c353a25.
With `T = shortcutStep`, `S = TriplingMersenneSupport.S`, `Residual4 =
TriplingFullHorizonResidual.Residual4`, and `Meet`, `Funded` from `OriginalWalletGraph`:

* `collatz_iff_meet_on_r4` (meet form): the conjecture holds iff for every `B > 0` in
  `S ∩ Residual4` the two arms `B` and `9B-1` meet under `T` (independent clocks).
* `collatz_iff_meet_or_funded_on_r4` (drop form): the same with
  `Meet B (9B-1) ∨ (Funded B B ∧ Funded B (9B-1))`, where `Funded B x` means `x` meets some
  `y > 0` with `196609*y ≤ B`.

Forward directions: `reachesOne_iff_shortcut`. Backward: `TriplingFullHorizonResidual.r4_iff_collatz`
(Step on `Residual4` is the conjecture); a meeting gives the comparison directly (`meet_label`);
the funded clause gives the path `B — 1 — 9B-1` in the original-wallet graph and hence the
callback (`OriginalWalletGraph.callback_of_reach` with the landed
`OneFamilyPaperSourceRule.sourceRule_paperRequests`).

This is a restatement of the open link `StepOn Residual4`; it proves no link and asserts nothing
about any particular `B`. -/

namespace CollatzConjecture.Residual4MergeForm

open OriginalWalletGraph

/-- Under the conjecture, any two positive starts meet under `T`. -/
theorem meet_of_reachesOne {x y : ℕ} (hx : ReachesOne x) (hy : ReachesOne y) : Meet x y := by
  obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut x).mp hx
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut y).mp hy
  exact ⟨i, j, hi.trans hj.symm⟩

/-- A meeting of the two arms gives the comparison at `B` for every invariant label. -/
theorem stepOn_of_meet {R : ℕ → Prop}
    (h : ∀ B, 0 < B → TriplingMersenneSupport.S B → R B → Meet B (9*B-1)) :
    OneFamilyResidual.StepOn R := by
  intro P hp B pB hS hR _
  exact meet_label hp (h B pB hS hR)

/-- Both arms funded gives the callback at `B` (path `B — 1 — 9B-1`). -/
theorem callback_of_funded {B : ℕ} (hS : TriplingMersenneSupport.S B)
    (f1 : Funded B B) (f2 : Funded B (9*B-1)) : Callback B := by
  have e1 : Edge B (vB B) (vOne B) := Or.inr (Or.inr (Or.inr ⟨rfl, f1⟩))
  have e2 : Edge B (vOne B) (vU B) := Or.inr (Or.inr (Or.inl ⟨rfl, f2⟩))
  exact callback_of_reach hS OneFamilyPaperSourceRule.sourceRule_paperRequests
    (Relation.ReflTransGen.tail (Relation.ReflTransGen.single e1) e2)

/-- **Meet form.** -/
theorem collatz_iff_meet_on_r4 :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → TriplingFullHorizonResidual.Residual4 B →
        Meet B (9*B-1) := by
  constructor
  · intro h B pB _ _
    exact meet_of_reachesOne (h B pB) (h (9*B-1) (by omega))
  · intro h
    exact TriplingFullHorizonResidual.r4_iff_collatz.mpr (stepOn_of_meet h)

/-- **Drop form.** -/
theorem collatz_iff_meet_or_funded_on_r4 :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → TriplingFullHorizonResidual.Residual4 B →
        (Meet B (9*B-1) ∨ (Funded B B ∧ Funded B (9*B-1))) := by
  constructor
  · intro h B pB hS hR
    exact Or.inl (collatz_iff_meet_on_r4.mp h B pB hS hR)
  · intro h
    refine TriplingFullHorizonResidual.r4_iff_collatz.mpr ?_
    intro P hp B pB hS hR below
    rcases h B pB hS hR with m | ⟨f1, f2⟩
    · exact meet_label hp m
    · exact callback_of_funded hS f1 f2 P hp below

#print axioms collatz_iff_meet_on_r4
#print axioms collatz_iff_meet_or_funded_on_r4

end CollatzConjecture.Residual4MergeForm
