import Collatz.Community.Ledger.TriplingSelectedLowerForward
import Collatz.Community.Ledger.TriplingSelectedLowerBank

/-! The genuine sparse set has cofinally many original indices on which R₂
misses and the symmetric search pays both ordinary operands. This uses the
original affordable bank with all exponents, the inclusive forward horizon
and row 17311 of the full request table.
-/
namespace CollatzConjecture.TriplingGenuineSparseResidualDifference
open TriplingGenuineSparseSymmetricResidual TriplingShortAncestorResidual
open TriplingSymmetricResidual

theorem selected_difference (s : ℕ) (hs : 8 ≤ s) :
    ∃ k v : ℕ, Physical s k v ∧ TriplingMersenneSupport.S (10+144*k) ∧
      extended k=false ∧ pairSearch k=true ∧ test k=true ∧
      ∀ P : ℕ→Prop, (∀ x,P x↔P (shortcutStep x)) → OneFamilyBoundedRank.Step P k := by
  obtain ⟨k,v,phys,sparse,both,new,step⟩ := selected_paid s hs
  have old := old_rejects_of_lower_exclusions
    (TriplingSelectedLowerForward.forward_miss phys)
    (TriplingSelectedLowerBank.bank_miss hs phys)
  exact ⟨k,v,phys,sparse,old,both,new,step⟩

theorem cofinal_difference (N : ℕ) :
    ∃ k, N<k ∧ TriplingMersenneSupport.S (10+144*k) ∧
      extended k=false ∧ pairSearch k=true ∧ test k=true ∧
      ∀ P : ℕ→Prop, (∀ x,P x↔P (shortcutStep x)) → OneFamilyBoundedRank.Step P k := by
  let s := 10+144*N
  have hs : 8 ≤ s := by dsimp [s];omega
  obtain ⟨k,v,phys,rest⟩ := selected_difference s hs
  obtain ⟨_,_,_,_,_,floor,_⟩ := phys
  have growth (n : ℕ) : n<3^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ];omega
  have grow := growth s
  have bound := Nat.log2_le_self (10+144*k)
  dsimp [s] at grow floor
  exact ⟨k,by omega,rest⟩

/-- Strict containment persists after intersecting each residual with S. -/
theorem proper_sparse_subset :
    {k : ℕ | TriplingMersenneSupport.S (10+144*k) ∧ test k=false} ⊂
    {k : ℕ | TriplingMersenneSupport.S (10+144*k) ∧ extended k=false} := by
  constructor
  · intro k h
    exact ⟨h.1,residual_subset h.2⟩
  · intro reverse
    obtain ⟨k,_,sparse,old,_,new,_⟩ := cofinal_difference 0
    have bad := (reverse (a:=k) ⟨sparse,old⟩).2
    simp [new] at bad

end CollatzConjecture.TriplingGenuineSparseResidualDifference
