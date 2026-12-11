import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! # The S-form of the R₂ residual equivalence (n-998d6aba2b)

`TriplingShortAncestorResidual.collatz_iff_extended_residual` states the R₂ equivalence over
ALL indices `k` (bare `ReachesOne` comparison, original wallet through strong induction on k).
This file states it in the Step-on-S form used by the chain (`OneFamilyResidual.StepOn`,
one-family rank `V`, members of `TriplingMersenneSupport.S` only), by monotonicity from the
landed full-horizon residual `TriplingFullHorizonResidual.Residual4 ⊆ R2`. It also records
that `S ∩ R2` is cofinal (from `CofinalGenuineLowerRejection.cofinal_R2`) and that
`S ∩ (R2 \ Residual4)` is cofinal (from `TriplingFullHorizonResidual.cofinal_difference`).
Nothing about Step on any member of `R2` is proved here. -/

namespace CollatzConjecture.R2StepOnSForm
open TriplingShortAncestorResidual

/-- R₂ on parents, indexed by `B/144` exactly as `Residual4`. -/
def R2 (B : ℕ) : Prop := extended (B/144) = false

/-- `StepOn` is antitone in the residual. -/
theorem stepOn_anti {R R' : ℕ → Prop} (sub : ∀ B, R B → R' B)
    (h : OneFamilyResidual.StepOn R') : OneFamilyResidual.StepOn R :=
  fun P hp B pB hS hR below => h P hp B pB hS (sub B hR) below

theorem r4_sub_r2 (B : ℕ) (h : TriplingFullHorizonResidual.Residual4 B) : R2 B := by
  unfold TriplingFullHorizonResidual.Residual4 TriplingFullHorizonResidual.test4 at h
  unfold R2
  have t : TriplingSymmetricResidual.test (B/144) = false := by
    cases e : TriplingSymmetricResidual.test (B/144)
    · rfl
    · rw [e] at h; simp at h
  exact TriplingSymmetricResidual.residual_subset t

/-- Every member of S outside R₂ has Step at the one-family rank. -/
theorem outside_r2_step : OneFamilyResidual.StepOn (fun B => ¬ R2 B) :=
  stepOn_anti (fun B hB h4 => hB (r4_sub_r2 B h4)) TriplingFullHorizonResidual.outside_r4_step

/-- **n-998d6aba2b in Step-on-S form.** The conjecture is equivalent to Step on `S ∩ R2`. -/
theorem collatz_iff_stepOn_R2 :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn R2 :=
  OneFamilyResidual.collatz_iff_stepOn_residual outside_r2_step

/-- `S ∩ R2` is unbounded. -/
theorem cofinal_S_R2 (N : ℕ) : ∃ B > N, TriplingMersenneSupport.S B ∧ R2 B := by
  obtain ⟨k, kN, hS, hk⟩ := CofinalGenuineLowerRejection.cofinal_R2 N
  refine ⟨10+144*k, by omega, hS, ?_⟩
  unfold R2
  have e : (10+144*k)/144 = k := by omega
  rw [e]; exact hk

/-- `S ∩ (R2 \ Residual4)` is unbounded: the full-horizon residual is cofinally smaller on S. -/
theorem cofinal_S_R2_not_R4 (N : ℕ) : ∃ B > N, TriplingMersenneSupport.S B ∧ R2 B ∧
    ¬ TriplingFullHorizonResidual.Residual4 B := by
  obtain ⟨k, kN, hS, ht, hf⟩ := TriplingFullHorizonResidual.cofinal_difference N
  have e : (10+144*k)/144 = k := by omega
  refine ⟨10+144*k, by omega, hS, ?_, ?_⟩
  · unfold R2; rw [e]; exact TriplingSymmetricResidual.residual_subset ht
  · unfold TriplingFullHorizonResidual.Residual4 TriplingFullHorizonResidual.test4
    rw [e, hf]; simp

#print axioms collatz_iff_stepOn_R2
#print axioms cofinal_S_R2
#print axioms cofinal_S_R2_not_R4

end CollatzConjecture.R2StepOnSForm
