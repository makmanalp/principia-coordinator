import Collatz.Community.Ledger.TriplingOriginalSymmetricResidual
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! Restrict the symmetric residual equivalence to the actual sparse requests.
Every successful branch needs only two paid labels at its original parent.
The proof uses the same sparse rank and its interval lemma.
-/
namespace CollatzConjecture.TriplingSparseSymmetricPaperCriterion
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open TriplingSymmetricResidual TriplingShortAncestorResidual
open TriplingExactWordDecision ResistantTwoBlockNative

theorem test_of_interval {k : ℕ} {P : ℕ→Prop}
    (hp : ∀ x,P x↔P (shortcutStep x))
    (pay : ∀ y, 0<y → 196609*y≤10+144*k → (P y↔P 1))
    (flag : test k=true) : P (10+144*k)↔P (9*(10+144*k)-1) := by
  let B := 10+144*k
  have bp : 0<B := by dsimp [B];omega
  have forward {x : ℕ} (h : forwardCheck B x=true) : P x↔P 1 := by
    obtain ⟨i,_,positive,cost⟩ := (forwardCheck_true ..).mp h
    exact (TriplingR3NativeAdapter.labels hp i x).trans (pay _ positive cost)
  have ancestor {x j y : ℕ} (positive : 0<y) (cost : 196609*y≤B)
      (orbit : shortcutStep^[j] y=x) : P x↔P 1 := by
    have same := TriplingR3NativeAdapter.labels hp j y
    rw [orbit] at same
    exact same.symm.trans (pay _ positive cost)
  have inverse {x : ℕ} (lx : B≤x) (h : bank B x=true) : P x↔P 1 := by
    obtain ⟨y,j,p,cost,orbit⟩ := bank_orbit ((bank_iff lx).mp h)
    exact ancestor p cost orbit
  have searchPay {x t : ℕ} (h : search B t x=true) : P x↔P 1 := by
    obtain ⟨y,j,p,cost,_,orbit⟩ := (search_iff ..).mp h
    exact ancestor p cost orbit
  rcases Bool.or_eq_true_iff.mp flag with old|both
  · rcases Bool.or_eq_true_iff.mp old with single|mixed
    · obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp single
      have left : P B↔P 1 := (Bool.or_eq_true_iff.mp low).elim forward (inverse le_rfl)
      rcases Bool.or_eq_true_iff.mp high with f|b
      · exact left.trans (forward f).symm
      · have edge : shortcutStep (6*B-1)=9*B-1 := by
          rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega : ¬Even (6*B-1))]
          omega
        have eq := hp (6*B-1)
        rw [edge] at eq
        exact left.trans ((inverse (by omega) b).symm.trans eq)
    · obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp mixed
      obtain ⟨y,j,p,cost,_,orbit⟩ := (shortAncestor_iff B _).mp high
      exact (forward low).trans (ancestor p cost orbit).symm
  · obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp both
    exact (searchPay low).trans (searchPay high).symm

/-- The actual S and literal R₃, under precisely the two named paper
certificates. Their unconditional native instances feed the public wrapper. -/
theorem collatz_iff_sparse_residual_of_certificates
    (raw : SourceRule paperRequests) (bounds : RayBounds paperRequests 196609) :
    (∀ n,0<n → ReachesOne n) ↔
    ∀ k, S (10+144*k) → test k=false →
      (ReachesOne (10+144*k) ↔ ReachesOne (9*(10+144*k)-1)) := by
  refine ⟨fun h k _ _ => iff_of_true (h _ (by omega)) (h _ (by omega)),?_⟩
  intro missed n hn
  have hp : ∀ x, ReachesOne x↔ReachesOne (shortcutStep x) := by
    intro x
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  have gates : ∀ c, 0<c → S c → Q ReachesOne c := by
    intro c pc sp
    apply agreement (fuel:=Nat.size) raw bounds hp _ pc (by have := sparse_profile sp;omega)
    intro B positive sparse below
    have prof := sparse_profile sparse
    let k := B/144
    have id : B=10+144*k := by dsimp [k];omega
    cases h : test k with
    | false =>
      rw [id] at sparse ⊢
      exact missed k sparse h
    | true =>
      rw [id] at below sparse ⊢
      apply test_of_interval hp _ h
      intro y yp cash
      apply interval raw bounds hp below yp
      simpa only [rank_at_sparse sparse] using cash
  exact (constant_of_sparse raw bounds hp gates n hn).mpr ⟨0,rfl⟩

/-- Unconditional exact reduction. Both reference theorems use the same
paperRequests and original price. All n, the original positive Collatz
formulation, follow from the ordinary comparison only on S ∩ R₃. -/
theorem collatz_iff_sparse_residual :
    (∀ n,0<n → ReachesOne n) ↔
    ∀ k, S (10+144*k) → test k=false →
      (ReachesOne (10+144*k) ↔ ReachesOne (9*(10+144*k)-1)) :=
  collatz_iff_sparse_residual_of_certificates
    OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds

end CollatzConjecture.TriplingSparseSymmetricPaperCriterion
