import Collatz.Community.Ledger.EvenCoverParentDensity

namespace CollatzConjecture.SeparateWalletCriterion
open Function TriplingNineStackedThree EvenCoverActualParent
open EvenCoverParentDensity (Accepted)
open private floor224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def affordable (B x : ℕ) : Bool := decide (0<x ∧ cost*x≤W B)
def arm (B x : ℕ) : Bool :=
  (List.range (max 768 B.log2+1)).any fun j => affordable B (shortcutStep^[j] x)
def passes (B : ℕ) : Bool := Accepted B || (arm B B && arm B (9*B-1))

theorem arm_iff (B x : ℕ) : arm B x=true ↔
    ∃ j ≤ max 768 B.log2, 0<shortcutStep^[j] x ∧ cost*shortcutStep^[j] x≤W B := by
  constructor
  · intro h
    obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp h
    have bound:=List.mem_range.mp mem
    change j < max 768 B.log2+1 at bound
    exact ⟨j,by omega,of_decide_eq_true ok⟩
  · rintro ⟨j,bound,pos,price⟩
    exact List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by omega),decide_eq_true ⟨pos,price⟩⟩

theorem before {B : ℕ} (h : Accepted B=true) : passes B=true :=
  Bool.or_eq_true_iff.mpr (Or.inl h)

theorem pay_pass {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (bot : Bottom B) (below : TriplingAgreementBelowWith W P B)
    (ok : passes B=true) : P B ↔ P (9*B-1) := by
  rcases Bool.or_eq_true_iff.mp ok with old|both
  · exact EvenCoverParentDensity.accepted_pay inv bot below old
  obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
  obtain ⟨i,_,positive,cm⟩:=(arm_iff _ _).mp l
  obtain ⟨j,_,pos,cn⟩:=(arm_iff _ _).mp r
  exact EvenCoverActualParent.pay inv below ⟨i,j,positive,pos,cm,cn⟩

theorem allowance224 (k : ℕ) : 1000*(244+288*k) ≤ W (244+288*k) := by
  have hi:=floor224 k
  have base:=Nat.mul_le_mul_left 1000 ((Nat.le_mul_of_pos_left _ (by decide : 0<81)).trans hi)
  unfold W ThreeLow224RankWindow.W
  split
  · exact Nat.mul_le_mul_right _ (by decide)
  split <;> simpa only [Nat.mul_one] using base

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬passes (244+288*k) →
    TriplingAgreementBelowWith W P (244+288*k) → (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬passes (91+144*i) →
    TriplingAgreementBelowWith W P (91+144*i) → (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
  (∀ h, ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
    (∃ g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) → ¬passes (82+288*h) →
    TriplingAgreementBelowWith W P (82+288*h) → (P (82+288*h) ↔ P (9*(82+288*h)-1)))

theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  rw [ThreeLow224RankWindow.residue_agreement_iff_remaining 1 (by decide) inv]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun k h _ => a k h,fun i h _ => b i h,fun k h _ => c k h⟩
  · rintro ⟨a,b,c⟩
    have cut (B : ℕ) (bot : Bottom B)
        (old : ¬passes B → TriplingAgreementBelowWith W P B → (P B ↔ P (9*B-1)))
        (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
      by_cases h : passes B=true
      · exact pay_pass inv bot below h
      · exact old h below
    exact ⟨fun k h => cut _ (Or.inl (by omega)) (a k h),
      fun i h => cut _ (Or.inr (Or.inl (by omega))) (b i h),
      fun h guard => cut _ (Or.inr (Or.inr (by omega))) (c h guard)⟩

#print axioms pay_pass
#print axioms criterion
#print axioms allowance224
end CollatzConjecture.SeparateWalletCriterion
