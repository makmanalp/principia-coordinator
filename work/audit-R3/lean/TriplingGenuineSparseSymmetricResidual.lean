import Collatz.Community.Ledger.TriplingOriginalSymmetricSelection
import Collatz.Community.Ledger.LowerArmSparseMembership

/-! The symmetric two-word choice on a genuine original sparse request.
The positive row-17311 assertion is @polarisli's LowerArmSparseMembership.
The selector, the two strict wallet payments behind pairSearch, and the
unchanged R₂ search are the Principia symmetric sparse residual construction.
-/
namespace CollatzConjecture.TriplingGenuineSparseSymmetricResidual
open Function TriplingSymmetricResidual TriplingShortAncestorResidual
open TriplingExactWordDecision ResistantTwoBlockNative

/-- The physical data of the two-word selector, at the same parent throughout. -/
def Physical (s k v : ℕ) : Prop :=
  let B := 10+144*k
  0<v ∧ v<3^(36*s+334) ∧ B+6=2^(3^s+4)*v ∧ 3^(s+2)∣B+8 ∧
    4*(36*s+334)≤3^s ∧ 3^s≤B.log2 ∧ B+1<2^(2*3^s)

/-- Every selected scale gives the actual row-17311 sparse request, both
original funded arms, the strengthened Boolean and the original bounded Step. -/
theorem selected_paid (s : ℕ) (hs : 8 ≤ s) :
    ∃ k v : ℕ, Physical s k v ∧ TriplingMersenneSupport.S (10+144*k) ∧
      pairSearch k=true ∧ test k=true ∧
      ∀ P : ℕ→Prop, (∀ x,P x↔P (shortcutStep x)) → OneFamilyBoundedRank.Step P k := by
  obtain ⟨k,v,vp,vc,dyadic,ternary,reserve,floor,ceiling,both⟩ :=
    TriplingSparseSymmetricSelection.select_pair s hs
  let B := 10+144*k
  have physical : Physical s k v := ⟨vp,vc,dyadic,ternary,reserve,floor,ceiling⟩
  change 3^(s+2)∣B+8 at ternary
  change B+6=2^(3^s+4)*v at dyadic
  have source : 2^(3^s+4)*v-6=B := by omega
  have d : 729∣B+8 :=
    (show 3^6∣3^(s+2) from pow_dvd_pow 3 (by omega)).trans ternary
  obtain ⟨n,hn⟩ := d
  have low : (2^(3^s+4)*v-6)%729=721 := by
    rw [source]
    omega
  have sparse := LowerArmSparseMembership.sparse_member (36*s+334) (3^s) v
    (by omega) reserve vp vc low
  rw [source] at sparse
  exact ⟨k,v,physical,sparse,both,by simp [test,both],fun _ hp => pair_step both hp⟩

/-- The checked positive comparison holds on unbounded original parent indices. -/
theorem cofinal_paid (N : ℕ) :
    ∃ k, N<k ∧ TriplingMersenneSupport.S (10+144*k) ∧ pairSearch k=true ∧
      ∀ P : ℕ→Prop, (∀ x,P x↔P (shortcutStep x)) → OneFamilyBoundedRank.Step P k := by
  let s := 10+144*N
  have hs : 8 ≤ s := by dsimp [s];omega
  obtain ⟨k,v,physical,sparse,both,_,step⟩ := selected_paid s hs
  obtain ⟨_,_,_,_,_,floor,_⟩ := physical
  have growth (n : ℕ) : n<3^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ];omega
  have grow := growth s
  have bound := Nat.log2_le_self (10+144*k)
  dsimp [s] at grow floor
  exact ⟨k,by omega,sparse,both,step⟩

/-- Exact consumers for the prior forward and full economic one-block bank.
Both exclusions apply to the lower input alone. -/
theorem old_rejects_of_lower_exclusions {k : ℕ}
    (forward : ¬∃ i≤(10+144*k).log2+1, 0<shortcutStep^[i] (10+144*k) ∧
      196609*shortcutStep^[i] (10+144*k) ≤ 10+144*k)
    (oneBlock : ¬TriplingExactWordDecision.Buys (10+144*k) (10+144*k)) : extended k=false := by
  let B := 10+144*k
  have f : forwardCheck B B=false := by
    cases e : forwardCheck B B
    · rfl
    · exact False.elim (forward ((forwardCheck_true ..).mp e))
  have b : bank B B=false := by
    cases e : bank B B
    · rfl
    · exact False.elim (oneBlock ((bank_iff (le_refl B)).mp e))
  change (improved k || (forwardCheck B B && shortAncestor B (9*B-1)))=false
  unfold improved
  change (((forwardCheck B B || bank B B) && _) || (forwardCheck B B && _))=false
  simp [f,b]

end CollatzConjecture.TriplingGenuineSparseSymmetricResidual
