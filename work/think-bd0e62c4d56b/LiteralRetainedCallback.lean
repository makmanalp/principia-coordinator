import Collatz.Community.Ledger.SourcePriceReduction

/-! Literal old-rank callbacks on the retained support only (part think-bd0e62c4d56b,
asked by @Neil-001). `S` is the paper support, `Support` the source-price retained
support `S'` of `SourcePriceReduction`, `V` the unmodified one-family rank.

`LiteralOnRetained` is the old literal callback (hypothesis: Below at the ORIGINAL rank
`V`) asked only on `S'`; `LiteralOnDeleted` is the same callback on `S \ S'`.
Pure logic over the landed chain; nothing about either callback is proved here.

* `stepOnS_iff`: `StepOnS ↔ LiteralOnRetained ∧ LiteralOnDeleted`.
* `literal_implication_iff`: "literal callbacks on S' imply the conjecture" is
  EQUIVALENT to "literal callbacks on S' imply the original-wallet callback on S \ S'".
* `least_failure_deleted`: under `LiteralOnRetained`, a nonconstant invariant label has a
  failing parent in `S \ S'` whose whole original Below holds.
* `collatz_iff_deleted_meet`: under `LiteralOnRetained`, the conjecture is equivalent to
  ordinary meetings on `S \ S'` alone. -/
namespace CollatzConjecture.LiteralRetainedCallback

open TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant V StepOnS)
open TriplingUnpaidSparseResidual (Meet meet_sound meet_of_convergence)
open SourcePriceReduction (Support)

/-- Old literal callback, original rank `V`, asked only on the retained support. -/
def LiteralOnRetained : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0 < B → Support B →
    TriplingAgreementBelowWith V P B → Q P B

/-- The same original-wallet callback on the parents of `S` that no retained ray keeps. -/
def LiteralOnDeleted : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0 < B →
    TriplingMersenneSupport.S B → ¬ Support B →
    TriplingAgreementBelowWith V P B → Q P B

theorem stepOnS_iff : StepOnS ↔ LiteralOnRetained ∧ LiteralOnDeleted := by
  constructor
  · intro step
    exact ⟨fun P hp B pb live below =>
        step P hp B pb (SourcePriceReduction.support_sub live) below,
      fun P hp B pb s _ below => step P hp B pb s below⟩
  · rintro ⟨a, d⟩ P hp B pb s below
    by_cases h : Support B
    · exact a P hp B pb h below
    · exact d P hp B pb s h below

theorem literal_implication_iff :
    (LiteralOnRetained → ∀ n, 0 < n → ReachesOne n) ↔
      (LiteralOnRetained → LiteralOnDeleted) := by
  constructor
  · intro h a
    exact (stepOnS_iff.mp (OneFamilyPaperSourceRule.collatz_iff_stepOnS.mp (h a))).2
  · intro h a
    exact OneFamilyPaperSourceRule.collatz_iff_stepOnS.mpr (stepOnS_iff.mpr ⟨a, h a⟩)

/-- Under the literal callbacks on `S'`, a label that is not constant fails at a
    parent of `S \ S'` at which the entire original Below holds. -/
theorem least_failure_deleted (a : LiteralOnRetained)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ} (pn : 0 < n)
    (bad : ¬ (P n ↔ P 1)) :
    ∃ d, 0 < d ∧ TriplingMersenneSupport.S d ∧ ¬ Support d ∧
      TriplingAgreementBelowWith V P d ∧ ¬ Q P d := by
  classical
  by_contra none
  apply bad
  apply OneFamilyPaperSourceRule.constant_of_S hp ?_ n pn
  intro c pc sc
  have profile : c % 144 = 10 :=
    sparse_profile (show sparse Nat.size TriplingMersenneSupport.paperRequests c = true from sc)
  refine OneFamilyPaperSourceRule.agreement_of_S hp ?_ pc (by omega)
  intro B pb sB below
  by_cases h : Support B
  · exact a P hp B pb h below
  · by_contra f
    exact none ⟨B, pb, sB, h, below, f⟩

/-- Under the literal callbacks on `S'`, comparisons on `S \ S'` alone make every
    invariant label constant on the positive integers. -/
theorem constant_of_deleted (a : LiteralOnRetained)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (deleted : ∀ d, 0 < d → TriplingMersenneSupport.S d → ¬ Support d → Q P d)
    (n : ℕ) (pn : 0 < n) : P n ↔ P 1 := by
  classical
  by_contra bad
  obtain ⟨d, pd, sd, nd, _, f⟩ := least_failure_deleted a hp pn bad
  exact f (deleted d pd sd nd)

/-- Under the literal callbacks on `S'`, the conjecture is equivalent to ordinary
    meetings of the two arms on `S \ S'` alone. -/
theorem collatz_iff_deleted_meet (a : LiteralOnRetained) :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ d, 0 < d → TriplingMersenneSupport.S d → ¬ Support d → Meet d := by
  constructor
  · intro all d pd _ _
    exact meet_of_convergence (all _ pd) (all _ (by omega))
  · intro meetings n pn
    apply (constant_of_deleted a reachesOne_shortcut_invariant
      (fun d pd sd nd => meet_sound reachesOne_shortcut_invariant (meetings d pd sd nd)) n pn).mpr
    exact (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

#print axioms stepOnS_iff
#print axioms literal_implication_iff
#print axioms least_failure_deleted
#print axioms constant_of_deleted
#print axioms collatz_iff_deleted_meet

end CollatzConjecture.LiteralRetainedCallback
