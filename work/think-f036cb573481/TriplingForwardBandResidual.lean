import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.CofinalGenuineLowerRejection

namespace CollatzConjecture.TriplingResidual4Witness
open Function TriplingShortAncestorResidual
open private paidNow from Collatz.Community.Ledger.TriplingOriginalSymmetricResidual

private theorem step_bound (x : ℕ) : 2*(shortcutStep x+1) ≤ 3*(x+1) := by
  rw [shortcutStep]
  split <;> omega

private theorem iterate_bound (j y : ℕ) :
    2^j*(shortcutStep^[j] y+1) ≤ 3^j*(y+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    calc
      _ ≤ 2^j*(3*(shortcutStep^[j] y+1)) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (step_bound _)
      _ = 3*(2^j*(shortcutStep^[j] y+1)) := by ring
      _ ≤ 3*(3^j*(y+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

private theorem paid_search_bound {B t x : ℕ} (hit : search B t x=true) :
    2^t*(x+1) ≤ 3^t*(B/196609+1) := by
  obtain ⟨y,j,_,fee,clock,orb⟩ := (search_iff ..).mp hit
  have cash : y ≤ B/196609 := by omega
  have stepj := iterate_bound j y
  rw [orb] at stepj
  have e : t=(t-j)+j := by omega
  conv_lhs => rw [e, pow_add, Nat.mul_assoc]
  conv_rhs => rw [e, pow_add, Nat.mul_assoc]
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_left (by decide) _
  · exact stepj.trans (Nat.mul_le_mul_left _ (by omega))

def prunedSearch (B : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (0<x ∧ 196609*x≤B)
  | t+1, x =>
    if 3^(t+1)*(B/196609+1) < 2^(t+1)*(x+1) then false
    else decide (0<x ∧ 196609*x≤B) || prunedSearch B t (2*x) ||
      (decide (x%3=2) && prunedSearch B t ((2*x-1)/3))

theorem prunedSearch_eq (B t x : ℕ) : prunedSearch B t x = search B t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    by_cases cut : 3^(t+1)*(B/196609+1) < 2^(t+1)*(x+1)
    · have miss : search B (t+1) x=false := by
        cases flag : search B (t+1) x with
        | false => rfl
        | true => exact False.elim ((not_le_of_gt cut) (paid_search_bound flag))
      rw [miss]
      simp only [prunedSearch,ite_eq_left cut]
    · simp only [prunedSearch,ite_eq_right cut,search,paidNow,ih]

def witnessIndex : ℕ := 106116821943950783113097671
def witnessParent : ℕ := 10+144*witnessIndex

theorem witness_sparse : TriplingMersenneSupport.S witnessParent :=
  LowerArmSparseMembership.sparse_member 6 81 395 (by decide) (by decide)
    (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem lower_search_miss :
    search witnessParent (witnessParent.log2+1) witnessParent=false := by
  rw [←prunedSearch_eq]
  decide +kernel

private theorem lower_forward_miss :
    ResistantTwoBlockNative.forwardCheck witnessParent witnessParent=false := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem lower_bank_miss :
    TriplingExactWordDecision.bank witnessParent witnessParent=false := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem witness_test4_miss : TriplingFullHorizonResidual.test4 witnessIndex=false := by
  have clock : TriplingSymmetricResidual.clock witnessParent=witnessParent.log2+1 := by decide
  have impMiss : TriplingExactWordDecision.improved witnessIndex=false := by
    unfold TriplingExactWordDecision.improved
    change ((ResistantTwoBlockNative.forwardCheck witnessParent witnessParent ||
      TriplingExactWordDecision.bank witnessParent witnessParent) &&
      (ResistantTwoBlockNative.forwardCheck witnessParent (9*witnessParent-1) ||
      TriplingExactWordDecision.bank witnessParent (6*witnessParent-1)))=false
    simp only [lower_forward_miss,lower_bank_miss,Bool.false_or,Bool.false_and]
  have extMiss : TriplingShortAncestorResidual.extended witnessIndex=false := by
    unfold TriplingShortAncestorResidual.extended
    change (TriplingExactWordDecision.improved witnessIndex ||
      (ResistantTwoBlockNative.forwardCheck witnessParent witnessParent &&
        shortAncestor witnessParent (9*witnessParent-1)))=false
    simp only [impMiss,lower_forward_miss,Bool.false_or,Bool.false_and]
  have pairMiss : TriplingSymmetricResidual.pairSearch witnessIndex=false := by
    unfold TriplingSymmetricResidual.pairSearch
    change (search witnessParent (TriplingSymmetricResidual.clock witnessParent) witnessParent &&
      search witnessParent (TriplingSymmetricResidual.clock witnessParent) (9*witnessParent-1))=false
    simp only [clock,lower_search_miss,Bool.false_and]
  have fullMiss : TriplingFullHorizonResidual.fullPair witnessIndex=false := by
    unfold TriplingFullHorizonResidual.fullPair
    change (search witnessParent (witnessParent.log2+1) witnessParent &&
      search witnessParent (witnessParent.log2+1) (9*witnessParent-1))=false
    simp only [lower_search_miss,Bool.false_and]
  simp only [TriplingFullHorizonResidual.test4,TriplingSymmetricResidual.test,
    extMiss,pairMiss,fullMiss,Bool.false_or]

theorem residual4_nonempty :
    ∃ B, TriplingMersenneSupport.S B ∧ TriplingFullHorizonResidual.Residual4 B := by
  refine ⟨witnessParent,witness_sparse,?_⟩
  have idx : witnessParent/144=witnessIndex := by decide
  unfold TriplingFullHorizonResidual.Residual4
  rw [idx]
  exact witness_test4_miss

#print axioms prunedSearch_eq
#print axioms residual4_nonempty
end CollatzConjecture.TriplingResidual4Witness

namespace CollatzConjecture.TriplingForwardBandResidual
open Function

private def Wallet (B x : ℕ) : Prop := 0 < x ∧ 196609*x ≤ B
private instance (B x : ℕ) : Decidable (Wallet B x) := by unfold Wallet; infer_instance

def visitsWallet (B M : ℕ) (f : ℕ → ℕ) (x j : ℕ) : Prop :=
  (∀ i ≤ j, f^[i] x ≤ M) ∧ Wallet B (f^[j] x)

def bandSearch (B M : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x ≤ M) && decide (Wallet B x)
  | t+1, x =>
    decide (x ≤ M) && (decide (Wallet B x) || bandSearch B M f t (f x))

theorem bandSearch_iff (B M : ℕ) (f : ℕ → ℕ) (t x : ℕ) :
    bandSearch B M f t x = true ↔ ∃ j ≤ t, visitsWallet B M f x j := by
  induction t generalizing x with
  | zero =>
    simp [bandSearch, visitsWallet]
  | succ t ih =>
    rw [bandSearch, Bool.and_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_eq,
      decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hx, h⟩
      rcases h with paid | ⟨j, hj, hcap, hpay⟩
      · exact ⟨0, Nat.zero_le _, by simpa [visitsWallet] using And.intro hx paid⟩
      · refine ⟨j+1, by omega, ⟨?_,?_⟩⟩
        · intro i hi
          cases i with
          | zero => simpa using hx
          | succ i =>
            rw [Function.iterate_succ_apply]
            exact hcap i (by omega)
        · simpa only [Function.iterate_succ_apply] using hpay
    · rintro ⟨j, hj, bounds, paid⟩
      refine ⟨by simpa using bounds 0 (Nat.zero_le _), ?_⟩
      cases j with
      | zero => exact Or.inl (by simpa using paid)
      | succ j =>
        refine Or.inr ⟨j, by omega, ⟨?_,?_⟩⟩
        · intro i hi
          simpa only [Function.iterate_succ_apply] using bounds (i+1) (by omega)
        · simpa only [Function.iterate_succ_apply] using paid

private theorem least_visit_le (B M : ℕ) (f : ℕ → ℕ) (x : ℕ)
    (h : ∃ j, visitsWallet B M f x j) :
    ∃ j ≤ M, visitsWallet B M f x j := by
  classical
  let j := Nat.find h
  have hj : visitsWallet B M f x j := Nat.find_spec h
  let v : Fin (j+1) → Fin (M+1) := fun i =>
    ⟨f^[i.val] x, by have hle := hj.1 i.val (by omega); omega⟩
  have short {i k : Fin (j+1)} (ik : i.val < k.val) (eq : v i = v k) : False := by
    have same : f^[i.val] x = f^[k.val] x := congrArg Fin.val eq
    let t := j - k.val
    have jEq : t+k.val = j := by have b := k.isLt; omega
    have lt : t+i.val < j := by omega
    have orbit : f^[t+i.val] x = f^[j] x := by
      calc
        f^[t+i.val] x = f^[t] (f^[i.val] x) := Function.iterate_add_apply f t i.val x
        _ = f^[t] (f^[k.val] x) := congrArg (f^[t]) same
        _ = f^[t+k.val] x := (Function.iterate_add_apply f t k.val x).symm
        _ = f^[j] x := congrArg (fun m => f^[m] x) jEq
    have hit : visitsWallet B M f x (t+i.val) :=
      ⟨fun i' hi' => hj.1 i' (by omega), orbit.symm ▸ hj.2⟩
    exact (not_lt_of_ge (Nat.find_min' h hit)) lt
  have inj : Injective v := by
    intro i k eq
    apply Fin.ext
    rcases lt_trichotomy i.val k.val with ik | e | ki
    · exact False.elim (short ik eq)
    · exact e
    · exact False.elim (short ki eq.symm)
  have card := Fintype.card_le_of_injective v inj
  simp only [Fintype.card_fin] at card
  exact ⟨j, by omega, hj⟩

/-- The forward orbit pays before exceeding height M, at any clock. -/
def forwardBand (B M x : ℕ) : Bool := bandSearch B M shortcutStep M x

theorem forwardBand_iff (B M x : ℕ) :
    forwardBand B M x = true ↔ ∃ j, visitsWallet B M shortcutStep x j := by
  rw [forwardBand, bandSearch_iff]
  exact ⟨fun ⟨j,_,hj⟩ => ⟨j,hj⟩, least_visit_le B M shortcutStep x⟩

def bandPair (B : ℕ) : Bool := forwardBand B (B^2) B && forwardBand B (B^2) (9*B-1)

def ResidualBand (B : ℕ) : Prop :=
  TriplingFullHorizonResidual.Residual4 B ∧ bandPair B = false

private theorem forward_label {P : ℕ → Prop} {B M x : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hit : forwardBand B M x = true) :
    ∃ y, 0<y ∧ 196609*y≤B ∧ (P x ↔ P y) := by
  obtain ⟨j, _, pos, cash⟩ := (forwardBand_iff ..).mp hit
  exact ⟨_, pos, cash, TriplingR3NativeAdapter.labels hp j x⟩

private theorem paid_pair {P : ℕ → Prop} {B : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hS : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (ok : bandPair B = true) : TriplingOneFamilySparseRequests.Q P B := by
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨y, yp, ypay, hy⟩ := forward_label hp lo
  obtain ⟨z, zp, zpay, hz⟩ := forward_label hp hi
  have rankEq : TriplingOneFamilySparseRequests.rank Nat.size TriplingMersenneSupport.paperRequests 196609 B = B :=
    TriplingOneFamilySparseRequests.rank_at_sparse hS
  have ly : P y ↔ P 1 := TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    hp below yp (by rw [rankEq]; exact ypay)
  have lz : P z ↔ P 1 := TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    hp below zp (by rw [rankEq]; exact zpay)
  exact (hy.trans ly).trans (hz.trans lz).symm

theorem outside_band_step : OneFamilyResidual.StepOn (fun B => ¬ ResidualBand B) := by
  intro P hp B bp hS hmiss below
  by_cases old : TriplingFullHorizonResidual.Residual4 B
  · have hit : bandPair B = true := by
      cases h : bandPair B with
      | true => rfl
      | false => exact False.elim (hmiss ⟨old,h⟩)
    exact paid_pair hp hS below hit
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B bp hS old below

theorem collatz_iff_band_residual :
    (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn ResidualBand :=
  OneFamilyResidual.collatz_iff_stepOn_residual outside_band_step

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem witness_band : bandPair TriplingResidual4Witness.witnessParent = true := by
  let B := TriplingResidual4Witness.witnessParent
  change (forwardBand B (B^2) B && forwardBand B (B^2) (9*B-1)) = true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply (forwardBand_iff ..).mpr
    obtain ⟨j,_,hj⟩ := (bandSearch_iff B (B^2) shortcutStep 433 B).mp (by decide +kernel)
    exact ⟨j,hj⟩
  · apply (forwardBand_iff ..).mpr
    obtain ⟨j,_,hj⟩ := (bandSearch_iff B (B^2) shortcutStep 178 (9*B-1)).mp (by decide +kernel)
    exact ⟨j,hj⟩

theorem strict_on_sparse :
    ∃ B, TriplingMersenneSupport.S B ∧ TriplingFullHorizonResidual.Residual4 B ∧ ¬ ResidualBand B := by
  refine ⟨TriplingResidual4Witness.witnessParent, TriplingResidual4Witness.witness_sparse, ?_, ?_⟩
  · have idx : TriplingResidual4Witness.witnessParent/144 =
      TriplingResidual4Witness.witnessIndex := by decide
    unfold TriplingFullHorizonResidual.Residual4
    rw [idx]
    exact TriplingResidual4Witness.witness_test4_miss
  · intro bad
    have h := bad.2
    rw [witness_band] at h
    contradiction

#print axioms bandSearch_iff
#print axioms forwardBand_iff
#print axioms outside_band_step
#print axioms collatz_iff_band_residual
#print axioms strict_on_sparse
end CollatzConjecture.TriplingForwardBandResidual
