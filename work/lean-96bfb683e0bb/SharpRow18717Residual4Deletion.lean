import Collatz.Community.Ledger.TriplingForwardBandResidual
import Collatz.Community.Ledger.OriginalSparseSharpSourcePrice

/-! # A strict deletion from the historical Residual4 domain on sharp row 18717

Formalizes the explicit assertions of findings n-4a6c65b0d1 (@kelvinleung), part
"Certify strict actual historical Residual4 deletion by the sharp-row mixed receipt".

On actual paper row 18717 at `t = 24231634`: source `n = 2604789885037339`, parent
`B = 512122529717421358474 = 10+144*3556406456370981656`, upper `U = 9B-1 =
4609102767456792226265`. The source stays `≥ n` through all `52 = n.log2+1` clocks, so
`OriginalSparseSharpSourcePrice.row18717_exact` gives the saturated wallet and genuine
membership in `S`. Phase data: `T^14 n + 1 = 2^3*q`, `q = 1173478988049087`,
`Y = 9q ≡ 3 mod 4` (i = 0, k = 3).

Receipts at the original wallet `196609`, under the same original `Below`:
* lower: `T^29 B = 2086184867642821`, which is paid;
* upper (mixed): the donor `y = 902401886873599` (paid) reaches `n` at clock 27; `n` at clock
  19 and `U` at clock 35 both reach `7920983169331337`.
This gives the literal singleton `StepOn` at the one-family rank (`singleton_step`), using
only `V B = B` on `S` and the published wallet interval; no stronger rank is imported.

Yet every upper mechanism of the historical test fails: `forwardCheck B U = false`
(first wallet visit at clock 70 > 69), `bank B (6B-1) = false`, and the pure inverse search
into `U` through clock 69 is false (via `TriplingResidual4Witness.prunedSearch_eq` and
`decide +kernel`). Hence `TriplingFullHorizonResidual.Residual4 B` (`sharp_residual4`).
Deleting `B` keeps the exact residual comparison (`collatz_iff_deleted`), and the new domain
is strictly smaller on `S` (`strict_deletion`).

Both ordinary arms pay below `B^2` (`sharp_bandPair`), so `B` lies outside the stricter
historical forward-band residual; this file claims nothing about that band.
The comparison on the remaining residual stays open. -/

namespace CollatzConjecture.SharpRow18717Residual4Deletion
open Function TriplingShortAncestorResidual

def sharpIndex : ℕ := 3556406456370981656
def sharpParent : ℕ := 10+144*sharpIndex
def sharpSource : ℕ := 2604789885037339
def sharpUpper : ℕ := 4609102767456792226265
def sharpDonor : ℕ := 902401886873599
def sharpMeet : ℕ := 7920983169331337
def sharpLower : ℕ := 2086184867642821

theorem parent_eq : sharpParent = 512122529717421358474 := by decide +kernel
theorem index_eq : sharpParent/144 = sharpIndex := by decide +kernel
theorem upper_eq : 9*sharpParent-1 = sharpUpper := by decide +kernel
theorem wallet_max : sharpParent/196609 = 2604776636458256 := by decide +kernel

theorem parent_row :
    TriplingOneFamilySparseRequests.parent OriginalSparseSharpSourcePrice.row18717 24231634
      = sharpParent := by decide +kernel
theorem source_row :
    TriplingOneFamilySparseRequests.source OriginalSparseSharpSourcePrice.row18717 24231634
      = sharpSource := by decide +kernel
theorem parent_price : sharpParent = 196608*sharpSource+212362 := by decide +kernel

/-- Phase zero, `k = 3`: `T^14 n + 1 = 2^3 q`, `q` odd, `Y = 3^2 q ≡ 3 mod 4`. -/
theorem source_phase :
    shortcutStep^[14] sharpSource + 1 = 2^3*1173478988049087 ∧ 1173478988049087 % 2 = 1 ∧
      3^2*1173478988049087 = 10561310892441783 ∧ 10561310892441783 % 4 = 3 := by
  decide +kernel

theorem source_horizon : sharpSource.log2+1 = 52 := by decide +kernel

set_option maxRecDepth 8192 in
/-- The source stays at or above `n` through its full binary-length horizon. -/
theorem source_stays : ∀ i ≤ 52, sharpSource ≤ shortcutStep^[i] sharpSource := by
  have h : ∀ i : Fin 53, sharpSource ≤ shortcutStep^[(i : ℕ)] sharpSource := by decide +kernel
  intro i hi
  exact h ⟨i, by omega⟩

set_option maxRecDepth 8192 in
theorem sharp_saturates :
    OriginalSparseSharpSourcePrice.SaturatesSourceWallet
      OriginalSparseSharpSourcePrice.row18717 24231634 := by
  have live := (FullHorizonOccupancy.live_iff_drops (n := sharpSource) (by decide +kernel)).mpr
    (by decide +kernel)
  rw [← source_row] at live
  exact OriginalSparseSharpSourcePrice.row18717_exact live

theorem sharp_sparse : TriplingMersenneSupport.S sharpParent := by
  have h : OriginalSparseFirstFailure.Sparse
      (TriplingOneFamilySparseRequests.parent OriginalSparseSharpSourcePrice.row18717 24231634) :=
    sharp_saturates.2.1
  rw [parent_row] at h
  exact h

/-! ## The receipts -/

theorem lower_paid : shortcutStep^[29] sharpParent = sharpLower := by decide +kernel
theorem lower_fee : 196609*sharpLower ≤ sharpParent := by decide +kernel
theorem donor_fee : 196609*sharpDonor ≤ sharpParent := by decide +kernel
theorem donor_source : shortcutStep^[27] sharpDonor = sharpSource := by decide +kernel
theorem source_meet : shortcutStep^[19] sharpSource = sharpMeet := by decide +kernel
theorem upper_meet : shortcutStep^[35] sharpUpper = sharpMeet := by decide +kernel

private theorem step_at_sparse_of_wallet_labels {P : ℕ → Prop} {B y z : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hit : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (yp : 0 < y) (zp : 0 < z) (payy : 196609*y ≤ B) (payz : 196609*z ≤ B)
    (lo : P B ↔ P y) (hi : P (9*B-1) ↔ P z) :
    TriplingOneFamilySparseRequests.Q P B := by
  have rankEq : TriplingOneFamilySparseRequests.rank Nat.size TriplingMersenneSupport.paperRequests 196609 B = B :=
    TriplingOneFamilySparseRequests.rank_at_sparse hit
  have Ly : P y ↔ P 1 := TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    hp below yp (by rw [rankEq]; exact payy)
  have Lz : P z ↔ P 1 := TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    hp below zp (by rw [rankEq]; exact payz)
  exact (lo.trans Ly).trans (hi.trans Lz).symm

/-- The literal original singleton `StepOn`, from the same original `Below`. -/
theorem singleton_step : OneFamilyResidual.StepOn (fun c => c = sharpParent) := by
  intro P hp B _ hit hB below
  subst hB
  have lo : P sharpParent ↔ P sharpLower := by
    have a := TriplingR3NativeAdapter.labels hp 29 sharpParent
    rw [lower_paid] at a
    exact a
  have hi : P (9*sharpParent-1) ↔ P sharpDonor := by
    rw [upper_eq]
    have a := TriplingR3NativeAdapter.labels hp 35 sharpUpper
    have b := TriplingR3NativeAdapter.labels hp 19 sharpSource
    have c := TriplingR3NativeAdapter.labels hp 27 sharpDonor
    rw [upper_meet] at a
    rw [source_meet] at b
    rw [donor_source] at c
    exact a.trans (b.symm.trans c.symm)
  exact step_at_sparse_of_wallet_labels hp hit below (by decide +kernel) (by decide +kernel)
    lower_fee donor_fee lo hi

/-! ## Every upper mechanism of the historical test fails -/

/-- The first ordinary upper wallet visit is at clock 70. -/
theorem upper_first_visit :
    (∀ i : Fin 70, ¬ (0 < shortcutStep^[(i : ℕ)] sharpUpper ∧
      196609*shortcutStep^[(i : ℕ)] sharpUpper ≤ sharpParent)) ∧
    shortcutStep^[70] sharpUpper = 2411435173889162 ∧
    196609*2411435173889162 ≤ sharpParent := by
  decide +kernel

theorem upper_forward_miss :
    ResistantTwoBlockNative.forwardCheck sharpParent (9*sharpParent-1) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_bank_miss :
    TriplingExactWordDecision.bank sharpParent (6*sharpParent-1) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_search_miss :
    search sharpParent (sharpParent.log2+1) (9*sharpParent-1) = false := by
  rw [← TriplingResidual4Witness.prunedSearch_eq]
  decide +kernel

theorem upper_shortAncestor_miss :
    shortAncestor sharpParent (9*sharpParent-1) = false := by
  rw [← reverse_search_eq]
  exact upper_search_miss

set_option maxHeartbeats 0 in
theorem sharp_test4_miss : TriplingFullHorizonResidual.test4 sharpIndex = false := by
  have clock : TriplingSymmetricResidual.clock sharpParent = sharpParent.log2+1 := by
    decide +kernel
  have impMiss : TriplingExactWordDecision.improved sharpIndex = false := by
    unfold TriplingExactWordDecision.improved
    change ((ResistantTwoBlockNative.forwardCheck sharpParent sharpParent ||
      TriplingExactWordDecision.bank sharpParent sharpParent) &&
      (ResistantTwoBlockNative.forwardCheck sharpParent (9*sharpParent-1) ||
      TriplingExactWordDecision.bank sharpParent (6*sharpParent-1))) = false
    simp only [upper_forward_miss, upper_bank_miss, Bool.or_false, Bool.and_false]
  have extMiss : TriplingShortAncestorResidual.extended sharpIndex = false := by
    unfold TriplingShortAncestorResidual.extended
    change (TriplingExactWordDecision.improved sharpIndex ||
      (ResistantTwoBlockNative.forwardCheck sharpParent sharpParent &&
        shortAncestor sharpParent (9*sharpParent-1))) = false
    simp only [impMiss, upper_shortAncestor_miss, Bool.false_or, Bool.and_false]
  have pairMiss : TriplingSymmetricResidual.pairSearch sharpIndex = false := by
    unfold TriplingSymmetricResidual.pairSearch
    change (search sharpParent (TriplingSymmetricResidual.clock sharpParent) sharpParent &&
      search sharpParent (TriplingSymmetricResidual.clock sharpParent) (9*sharpParent-1)) = false
    simp only [clock, upper_search_miss, Bool.and_false]
  have fullMiss : TriplingFullHorizonResidual.fullPair sharpIndex = false := by
    unfold TriplingFullHorizonResidual.fullPair
    change (search sharpParent (sharpParent.log2+1) sharpParent &&
      search sharpParent (sharpParent.log2+1) (9*sharpParent-1)) = false
    simp only [upper_search_miss, Bool.and_false]
  simp only [TriplingFullHorizonResidual.test4, TriplingSymmetricResidual.test,
    extMiss, pairMiss, fullMiss, Bool.false_or]

/-- The actual sparse parent lies in the official historical residual `Residual4`. -/
theorem sharp_residual4 : TriplingFullHorizonResidual.Residual4 sharpParent := by
  unfold TriplingFullHorizonResidual.Residual4
  rw [index_eq]
  exact sharp_test4_miss

/-! ## The strictly smaller exact residual -/

/-- The historical residual with the sharp-row parent deleted. -/
def DeletedResidual4 (c : ℕ) : Prop :=
  TriplingFullHorizonResidual.Residual4 c ∧ c ≠ sharpParent

theorem deleted_subset {c : ℕ} (h : DeletedResidual4 c) :
    TriplingFullHorizonResidual.Residual4 c := h.1

theorem outside_deleted_step : OneFamilyResidual.StepOn (fun c => ¬ DeletedResidual4 c) := by
  intro P hp B pB hit out below
  by_cases h : TriplingFullHorizonResidual.Residual4 B
  · have e : B = sharpParent := by
      by_contra ne
      exact out ⟨h, ne⟩
    exact singleton_step P hp B pB hit e below
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B pB hit h below

/-- Exact historical residual comparison after the deletion. -/
theorem collatz_iff_deleted :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn DeletedResidual4 :=
  OneFamilyResidual.collatz_iff_stepOn_residual outside_deleted_step

/-- Strictness: an actual positive member of `S ∩ Residual4` is not in the new domain. -/
theorem strict_deletion :
    0 < sharpParent ∧ TriplingMersenneSupport.S sharpParent ∧
      TriplingFullHorizonResidual.Residual4 sharpParent ∧ ¬ DeletedResidual4 sharpParent :=
  ⟨by decide +kernel, sharp_sparse, sharp_residual4, fun h => h.2 rfl⟩

/-! ## Both ordinary arms pay below `B^2` -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sharp_bandPair : TriplingForwardBandResidual.bandPair sharpParent = true := by
  decide +kernel

theorem not_residualBand : ¬ TriplingForwardBandResidual.ResidualBand sharpParent :=
  fun h => absurd (h.2.symm.trans sharp_bandPair) (by decide)

#print axioms sharp_saturates
#print axioms sharp_sparse
#print axioms singleton_step
#print axioms sharp_residual4
#print axioms collatz_iff_deleted
#print axioms strict_deletion
#print axioms not_residualBand

end CollatzConjecture.SharpRow18717Residual4Deletion
