import Collatz.Community.Ledger.R2StepOnSForm
import Collatz.Community.Ledger.SparseSharePositive
import Collatz.Community.Ledger.SparseShareUnionTail

/-! # One export for the residual ladder and the complement share

Consolidation only, no new mathematics: every statement here is a restatement or a two-line
arithmetic consequence of a landed theorem.

Part 1, the ladder. `Residual4 ⊆ R₂ ⊆ S`, with each rung equivalent to the conjecture:
`OneFamilyPaperSourceRule.collatz_iff_stepOnS` with `OneFamilyResidual.stepOn_true_iff` for `S`,
`R2StepOnSForm.collatz_iff_stepOn_R2` (check a23b43e2) for `R₂`, and
`TriplingFullHorizonResidual.r4_iff_collatz` (check 2c560299) for `Residual4`. The inclusions are
`R2StepOnSForm.r4_sub_r2`, and `R2StepOnSForm.cofinal_S_R2_not_R4` shows the bottom rung is
cofinally strictly smaller inside `S`, so no rung is a restatement of its neighbour by vacuity.

Part 2, the complement share, in the strongest landed form. From
`SparseShareUnionTail.share_min_class_tail` (check a6d5dfae) and
`SparseSharePositive.accepted_iff` (check 28b15aa9): for every `X ≥ 2^180`,
`#{c ≤ X : S c} ≤ 18822 * 2^181 * #{c ≤ X : S c, ¬ Residual4 c}`, and hence the counting share of
`Residual4` inside `S` is at most `1 - 1 / (18822 * 2^181)` (`share_r4_upper`, stated without
subtraction). That share bound is the only one below 1 that is proved.

What is deliberately NOT here. `OneFamilyStepBridge.Class11` is not used: nothing proves it meets
the actual residual, so `Residual4 ∧ ¬ Class11` is not known to be a smaller nonempty rung.
`TiedMergeGate.Residual5` is not used: it is degenerate (n-4d6d9a5a84), so its equivalence carries
no information. Step on `S ∩ Residual4` stays open; this file bounds the complement only. -/

namespace CollatzConjecture.OneFamilyResidualLadder

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport

/-- `Residual4` is a decidable predicate: it is the Bool test `test4 (B / 144) = false`.
Supplied here so the counting sets below can be written with `¬ Residual4` directly. -/
instance decidableResidual4 (B : ℕ) : Decidable (TriplingFullHorizonResidual.Residual4 B) :=
  decidable_of_iff (TriplingFullHorizonResidual.test4 (B / 144) = false) Iff.rfl

/-! ## 1. The ladder `Residual4 ⊆ R₂ ⊆ S` -/

/-- Top rung: the conjecture is Step on all of `S`. -/
theorem collatz_iff_stepOn_S :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn (fun _ => True) :=
  OneFamilyPaperSourceRule.collatz_iff_stepOnS.trans OneFamilyResidual.stepOn_true_iff.symm

/-- Middle rung (n-998d6aba2b in Step-on-S form, `R2StepOnSForm`). -/
theorem collatz_iff_stepOn_R2 :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn R2StepOnSForm.R2 :=
  R2StepOnSForm.collatz_iff_stepOn_R2

/-- Bottom rung (`TriplingFullHorizonResidual.r4_iff_collatz`). -/
theorem collatz_iff_stepOn_R4 :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 :=
  TriplingFullHorizonResidual.r4_iff_collatz

/-- `Residual4 ⊆ R₂` on every parent. -/
theorem r4_sub_r2 (B : ℕ) (h : TriplingFullHorizonResidual.Residual4 B) : R2StepOnSForm.R2 B :=
  R2StepOnSForm.r4_sub_r2 B h

/-- Each rung is formally weaker than the one above it: `S` to `R₂`. -/
theorem stepOn_S_to_R2 (h : OneFamilyResidual.StepOn (fun _ => True)) :
    OneFamilyResidual.StepOn R2StepOnSForm.R2 :=
  R2StepOnSForm.stepOn_anti (fun _ _ => trivial) h

/-- Each rung is formally weaker than the one above it: `R₂` to `Residual4`. -/
theorem stepOn_R2_to_R4 (h : OneFamilyResidual.StepOn R2StepOnSForm.R2) :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 :=
  R2StepOnSForm.stepOn_anti r4_sub_r2 h

/-- The ladder is not a chain of equal sets: `S ∩ R₂` is unbounded. -/
theorem r2_cofinal_in_S (N : ℕ) :
    ∃ B > N, TriplingMersenneSupport.S B ∧ R2StepOnSForm.R2 B :=
  R2StepOnSForm.cofinal_S_R2 N

/-- `S ∩ (R₂ \ Residual4)` is unbounded, so the bottom rung is cofinally strictly smaller. -/
theorem r4_strictly_below_r2 (N : ℕ) :
    ∃ B > N, TriplingMersenneSupport.S B ∧ R2StepOnSForm.R2 B ∧
      ¬ TriplingFullHorizonResidual.Residual4 B :=
  R2StepOnSForm.cofinal_S_R2_not_R4 N

/-! ## 2. The complement share, in the strongest landed form -/

/-- **The complement of `Residual4` in `S` carries at least `1 / (18822 * 2^181)` of `S`.**
For every `X ≥ 2^180`, `#{c ≤ X : S c} ≤ 18822 * 2^181 * #{c ≤ X : S c, ¬ Residual4 c}`.
This is `SparseShareUnionTail.share_min_class_tail` with its acceptance set rewritten by
`SparseSharePositive.accepted_iff`. Bounded-clock certificate on one congruence class of least
modulus `3^37`; a lower bound on the complement only. -/
theorem share_outside_r4 (X : ℕ) (hX : 2 ^ 180 ≤ X) :
    ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      18822 * 2 ^ 181 * ((Finset.Icc 1 X).filter
        (fun c => sparse Nat.size paperRequests c = true ∧
          ¬ TriplingFullHorizonResidual.Residual4 c)).card := by
  refine (SparseShareUnionTail.share_min_class_tail X hX).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro c hc
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, hc.2.1, (SparseSharePositive.accepted_iff c).1 hc.2.2⟩

/-- The two parts of `S` split by `Residual4` add up to `S`. -/
theorem split_card (X : ℕ) :
    ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧
        ¬ TriplingFullHorizonResidual.Residual4 c)).card +
      ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧
        TriplingFullHorizonResidual.Residual4 c)).card =
      ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card := by
  have hdisj : Disjoint
      ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧
        ¬ TriplingFullHorizonResidual.Residual4 c))
      ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧
        TriplingFullHorizonResidual.Residual4 c)) := by
    refine Finset.disjoint_left.mpr ?_
    intro c hc hc'
    rw [Finset.mem_filter] at hc hc'
    exact hc.2.2 hc'.2.2
  have hunion :
      ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧
          ¬ TriplingFullHorizonResidual.Residual4 c)) ∪
        ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧
          TriplingFullHorizonResidual.Residual4 c)) =
      (Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true) := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro c hc
      rcases Finset.mem_union.1 hc with h | h
      · rw [Finset.mem_filter] at h ⊢
        exact ⟨h.1, h.2.1⟩
      · rw [Finset.mem_filter] at h ⊢
        exact ⟨h.1, h.2.1⟩
    · intro c hc
      rw [Finset.mem_filter] at hc
      by_cases h4 : TriplingFullHorizonResidual.Residual4 c
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc.1, hc.2, h4⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc.1, hc.2, h4⟩)
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- **Upper bound on the counting share of `Residual4` in `S`.** For every `X ≥ 2^180`,
`18822 * 2^181 * #{c ≤ X : S c, Residual4 c} + #{c ≤ X : S c} ≤ 18822 * 2^181 * #{c ≤ X : S c}`,
that is, the share of `Residual4` inside `S` is at most `1 - 1 / (18822 * 2^181)`. This is the
only proved bound below 1 on that share. -/
theorem share_r4_upper (X : ℕ) (hX : 2 ^ 180 ≤ X) :
    18822 * 2 ^ 181 * ((Finset.Icc 1 X).filter
        (fun c => sparse Nat.size paperRequests c = true ∧
          TriplingFullHorizonResidual.Residual4 c)).card +
      ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      18822 * 2 ^ 181 * ((Finset.Icc 1 X).filter
        (fun c => sparse Nat.size paperRequests c = true)).card := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 18822 * 2 ^ 181 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ((Finset.Icc 1 X).filter
      (fun c => sparse Nat.size paperRequests c = true ∧
        ¬ TriplingFullHorizonResidual.Residual4 c)).card := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ((Finset.Icc 1 X).filter
      (fun c => sparse Nat.size paperRequests c = true ∧
        TriplingFullHorizonResidual.Residual4 c)).card := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ((Finset.Icc 1 X).filter
      (fun c => sparse Nat.size paperRequests c = true)).card := ⟨_, rfl⟩
  have hsum : a + b = n := by rw [ha, hb, hn]; exact split_card X
  have hshare : n ≤ C * a := by rw [hn, hC, ha]; exact share_outside_r4 X hX
  rw [← hC, ← hb, ← hn]
  calc C * b + n ≤ C * b + C * a := Nat.add_le_add_left hshare _
    _ = C * (b + a) := (Nat.mul_add C b a).symm
    _ = C * n := by rw [show b + a = n by omega]

#print axioms collatz_iff_stepOn_S
#print axioms collatz_iff_stepOn_R2
#print axioms collatz_iff_stepOn_R4
#print axioms r4_sub_r2
#print axioms stepOn_S_to_R2
#print axioms stepOn_R2_to_R4
#print axioms r2_cofinal_in_S
#print axioms r4_strictly_below_r2
#print axioms share_outside_r4
#print axioms split_card
#print axioms share_r4_upper

end CollatzConjecture.OneFamilyResidualLadder
