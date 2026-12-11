import Collatz.Community.Ledger.OneFamilyPaperSourceAdapter

/-! # The (2;1,4) chain end to end: Step on S ↔ the official statement

Consolidation only; nothing new is proved about S. This file states the whole landed chain as one
theorem, from the open link to `CollatzConjecture.collatz_conjecture`'s exact form.

* `StepOnS`: the open link, Step on the paper's sparse set `TriplingMersenneSupport.S` at the
  one-family rank `V(c) = c` on S, `9·196609·c` off S, for every shortcut-invariant `P`.
* `official_of_step`: `root` (the five PaperRow subtrees, lean-68d80030f4e5 / lean-32df987a1f32)
  and `StepOnS` give `∃ m, collatzStep^[m] n = 1` for every `n > 0`.
* `collatz_iff_step`: given `root`, the conjecture is EQUIVALENT to `StepOnS`. The converse is
  elementary: if every orbit reaches 1, every shortcut-invariant label is constant on positives.

So once `root` lands, `StepOnS` is exactly the conjecture, neither stronger nor weaker. -/

namespace CollatzConjecture.OneFamilyChainEndToEnd

open OneFamilyPaperSourceAdapter

/-- The one-family sparse rank used by the chain. -/
abbrev V : ℕ → ℕ :=
  TriplingOneFamilySparseRequests.rank Nat.size TriplingMersenneSupport.paperRequests 196609

/-- The open link: Step on the paper's sparse set S at the one-family rank. -/
def StepOnS : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ B, 0 < B → TriplingMersenneSupport.S B →
      TriplingAgreementBelowWith V P B → TriplingOneFamilySparseRequests.Q P B

/-- The concrete source-rule input still being landed. -/
def Root : Prop := ∀ P : ℕ → Prop, OneFamilyReduction.Laws P → PaperRow P 0 1

theorem S_mod_nine {c : ℕ} (h : TriplingMersenneSupport.S c) : c % 9 = 1 := by
  have := TriplingOneFamilySparseRequests.sparse_profile
    (fuel := Nat.size) (rays := TriplingMersenneSupport.paperRequests) h
  omega

theorem reachesOne_shortcut_invariant (x : ℕ) :
    ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

theorem label_iterate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ m n, P n ↔ P (shortcutStep^[m] n)
  | 0, _ => Iff.rfl
  | m+1, n => by
    rw [Function.iterate_succ_apply]
    exact (hp n).trans (label_iterate hp m _)

/-- Root and Step on S give `ReachesOne` everywhere. -/
theorem reachesOne_of_step (root : Root) (step : StepOnS) (n : ℕ) (pos : 0 < n) :
    ReachesOne n :=
  reachesOne_of_paper_root root
    (fun _c pc hc => agreement_of_paper_root root reachesOne_shortcut_invariant
      (fun B pB hB below => step _ reachesOne_shortcut_invariant B pB hB below)
      pc (S_mod_nine hc))
    n pos

/-- Conversely, the conjecture gives Step on S for every shortcut-invariant label. -/
theorem step_of_reachesOne (h : ∀ n, 0 < n → ReachesOne n) : StepOnS := by
  intro P hp B pB _ _
  obtain ⟨a, ha⟩ := (reachesOne_iff_shortcut B).mp (h B pB)
  obtain ⟨b, hb⟩ := (reachesOne_iff_shortcut (9 * B - 1)).mp (h _ (by omega))
  have e1 := label_iterate hp a B
  have e2 := label_iterate hp b (9 * B - 1)
  rw [ha] at e1
  rw [hb] at e2
  exact e1.trans e2.symm

/-- **The chain as one equivalence.** Given the concrete root, Step on S is the conjecture. -/
theorem collatz_iff_step (root : Root) :
    (∀ n, 0 < n → ReachesOne n) ↔ StepOnS :=
  ⟨step_of_reachesOne, fun step => reachesOne_of_step root step⟩

/-- The official statement's exact form from Root and Step on S. -/
theorem official_of_step (root : Root) (step : StepOnS) (n : ℕ) (hn : n > 0) :
    ∃ m, collatzStep^[m] n = 1 :=
  reachesOne_of_step root step n hn

#print axioms collatz_iff_step
#print axioms official_of_step

end CollatzConjecture.OneFamilyChainEndToEnd
