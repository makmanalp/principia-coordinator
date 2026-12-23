import Collatz.Community.Ledger.HartFinalTransfer
import Collatz.Community.Ledger.OrientAdjPowerTransfer

/-!
# The √-saving route without the transfer hypothesis (#501, Pandoro343)

Source: @matthewhart, "A square-root test for every affine pair" (16 Dec), Part IV; formalized
over backlog #501 (Pandoro321 … Pandoro341, @mali's coordinator).

`OrientAdjPowerTransfer` stated the route with Hart's transfer as a hypothesis `hT`. Pandoro341's
`HartFinal.hartOrientTransfer_holds` proves that transfer unconditionally, so here `hT` is
discharged. The theorems keep every other hypothesis of the originals; for the per-pair
statements the per-pair transfer `OrientPowerToAdjPower reachesOneBool P Q` is replaced by the
side condition `P.norm ≠ Q.norm` it is proved from.

What stays open: the orientation estimate
`orientCount reachesOneBool P Q true false (2^k) ≤ C · 2^k / k^(1/2+δ)` for all large `k`.
It is a hypothesis of every theorem below and is not proved anywhere. This file does not prove
Collatz; it reduces both open steps to that one estimate.
-/

namespace CollatzConjecture.AffineCriterion.HartRoute

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.OrientAdjPower

/-- `orient_power_to_adj_power` without `hT`: for a finitely defective label and an affine pair
with distinct normalizations, one orientation at `1/2 + δ` gives adjacent label changes at
`1/2 + min δ (1/4)`. -/
theorem orient_power_to_adj_power_uncond {g : ℕ → Bool} {D₀ : ℕ}
    {P Q : AffineForm} (hdef : FinDefect g D₀) (hne : P.norm ≠ Q.norm) (δ : ℝ) (hδ : 0 < δ)
    (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, (orientCount g P Q true false (2 ^ k) : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    ∃ (C' : ℝ) (k₁ : ℕ), ∀ k ≥ k₁,
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun x => g x ≠ g (x + 1))).card : ℝ) ≤
        C' * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + min δ (1 / 4)) :=
  orient_power_to_adj_power HartFinal.hartOrientTransfer_holds hdef hne δ hδ C k₀ h

/-- Label-blind corollary without the transfer hypothesis: one orientation of a pair with
distinct normalizations at `1/2 + δ` forbids both colours of a finitely defective label having
positive lower density. -/
theorem not_both_pos_lower_density_of_orient_sqrt_saving_uncond {g : ℕ → Bool} {D₀ : ℕ}
    {P Q : AffineForm} (hdef : FinDefect g D₀) (hne : P.norm ≠ Q.norm)
    (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, (orientCount g P Q true false (2 ^ k) : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    ¬(HasPosLowerDensity g true ∧ HasPosLowerDensity g false) :=
  not_both_pos_lower_density_of_orient_sqrt_saving hdef
    (HartFinal.hartOrientTransfer_holds g D₀ P Q hdef hne) δ hδ C k₀ h

/-- `collatz_of_orient_sqrt_saving` without `hT`: for any affine pair with distinct
normalizations, one orientation of `reachesOneBool` at rate `2^k / k^(1/2+δ)` for all large `k`
gives both open steps. Conditional on that orientation estimate (open). -/
theorem collatz_of_orient_sqrt_saving_uncond {P Q : AffineForm} (hne : P.norm ≠ Q.norm)
    (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, (orientCount reachesOneBool P Q true false (2 ^ k) : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  collatz_of_orient_sqrt_saving (HartFinal.orientPowerToAdjPower_reachesOneBool hne)
    δ hδ C k₀ h

/-- The route pair `(x, 3x+2)` without `hT`: one orientation of `(x, 3x+2)` for
`reachesOneBool` at rate `2^k / k^(1/2+δ)` for all large `k` gives both open steps.
Conditional on that orientation estimate (open). -/
theorem collatz_of_orient_x_3x2_sqrt_saving_uncond (δ : ℝ) (hδ : 0 < δ)
    (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, (orientCount reachesOneBool formX form3x2 true false (2 ^ k) : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  collatz_of_orient_x_3x2_sqrt_saving HartFinal.hartOrientTransfer_holds δ hδ C k₀ h

end CollatzConjecture.AffineCriterion.HartRoute

#print axioms CollatzConjecture.AffineCriterion.HartRoute.orient_power_to_adj_power_uncond
#print axioms CollatzConjecture.AffineCriterion.HartRoute.not_both_pos_lower_density_of_orient_sqrt_saving_uncond
#print axioms CollatzConjecture.AffineCriterion.HartRoute.collatz_of_orient_sqrt_saving_uncond
#print axioms CollatzConjecture.AffineCriterion.HartRoute.collatz_of_orient_x_3x2_sqrt_saving_uncond
