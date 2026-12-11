import Collatz.Community.Ledger.ExactEvenGatePrice
import Collatz.Community.Ledger.SeparateWalletStrict

namespace CollatzConjecture.ExactEvenGateCriterion
open Function EvenCoverActualParent TriplingNineStackedThree ExactEvenGatePrice
open private reject from Collatz.Community.Ledger.SeparateWalletStrict

def arm (B n : ℕ) : Bool :=
  (List.range (max 768 B.log2+1)).any fun j =>
    let x:=shortcutStep^[j] n
    decide (0<x ∧ rate*last x<W B)

def accepts (B : ℕ) : Bool := SeparateWalletCriterion.passes B || (arm B B && arm B (9*B-1))

theorem before {B : ℕ} (old : SeparateWalletCriterion.passes B=true) : accepts B=true :=
  Bool.or_eq_true_iff.mpr (Or.inl old)

theorem arm_iff (B n : ℕ) : arm B n=true ↔ ∃ j ≤ max 768 B.log2,
    0<shortcutStep^[j] n ∧ rate*last (shortcutStep^[j] n)<W B := by
  constructor
  · intro yes
    obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp yes
    have lim:=List.mem_range.mp mem
    change j < max 768 B.log2+1 at lim
    exact ⟨j,by omega,of_decide_eq_true ok⟩
  · rintro ⟨j,lim,h⟩
    exact List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by omega),decide_eq_true h⟩

theorem paid {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (bot : Bottom B) (below : TriplingAgreementBelowWith W P B) (ok : accepts B=true) :
    P B ↔ P (9*B-1) := by
  rcases Bool.or_eq_true_iff.mp ok with old|both
  · exact SeparateWalletCriterion.pay_pass inv bot below old
  have endLabel (n : ℕ) (armYes : arm B n=true) : P n ↔ P 1 := by
    obtain ⟨j,_,positive,cash⟩:=(arm_iff B n).mp armYes
    have path (k : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
    exact (path j).trans (wallet inv below positive ((ExactEvenGatePrice.exact positive).mpr cash))
  obtain ⟨lo,hi⟩:=Bool.and_eq_true_iff.mp both
  exact (endLabel _ lo).trans (endLabel _ hi).symm

/-- Every old independently funded clock already passes the exact gate test. -/
theorem arm_before {B n : ℕ} (yes : SeparateWalletCriterion.arm B n=true) : arm B n=true := by
  obtain ⟨j,lim,pos,paid⟩:=(SeparateWalletCriterion.arm_iff _ _).mp yes
  apply (arm_iff B n).mpr
  refine ⟨j,lim,pos,?_⟩
  have lastlt:=Nat.mul_lt_mul_of_pos_left (maximum pos).1 (by decide +kernel : 0<rate)
  rw [←Nat.mul_assoc] at lastlt
  have cheaper : rate*196609≤cost := by decide +kernel
  exact lastlt.trans_le ((Nat.mul_le_mul_right _ cheaper).trans paid)

/-- On an actual Bottom row the new search requires only the contact scan
and the two exact endpoint scans, even though it keeps the old API. -/
theorem normal {B : ℕ} (bot : Bottom B) : accepts B=true ↔
    ((List.range (max 768 B.log2+1)).any (EvenCoverParentDensity.contact B)=true ∨
      (arm B B=true ∧ arm B (9*B-1)=true)) := by
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with old|pair
    · rcases Bool.or_eq_true_iff.mp old with accepted|oldPair
      · rcases Bool.or_eq_true_iff.mp accepted with ready|met
        · obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp ready
          have lim:=List.mem_range.mp mem
          change j < max 768 B.log2+1 at lim
          obtain ⟨lp,rp,lc,rc⟩:=of_decide_eq_true ok
          have eq : cost=CommonRankParentTail.budget := by decide +kernel
          right
          exact ⟨arm_before ((SeparateWalletCriterion.arm_iff _ _).mpr
                    ⟨j,by omega,lp,by rw [eq];exact lc.le.trans (bottom_floor bot)⟩),
                 arm_before ((SeparateWalletCriterion.arm_iff _ _).mpr
                    ⟨j,by omega,rp,by rw [eq];exact rc.le.trans (bottom_floor bot)⟩)⟩
        · exact Or.inl met
      obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp oldPair
      exact Or.inr ⟨arm_before l,arm_before r⟩
    exact Or.inr (Bool.and_eq_true_iff.mp pair)
  · rintro (met|pair)
    · exact before (SeparateWalletCriterion.before (Bool.or_eq_true_iff.mpr (Or.inr met)))
    exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr pair))

/-- A price for the continuous upper endpoint buys the literal last gate. -/
theorem of_receipts {B i j : ℕ} (low : i ≤ max 768 B.log2) (high : j ≤ max 768 B.log2)
    (left : 0<shortcutStep^[i] B ∧
      (CommonRankParentTail.budget/152)*shortcutStep^[i] B≤W B)
    (right : 0<shortcutStep^[j] (9*B-1) ∧
      (CommonRankParentTail.budget/152)*shortcutStep^[j] (9*B-1)≤W B) : accepts B=true := by
  have cash (x : ℕ) (pos : 0<x) (h : (CommonRankParentTail.budget/152)*x≤W B) :
      rate*last x<W B := by
    have strict:=Nat.mul_lt_mul_of_pos_left (maximum pos).1 (by decide +kernel : 0<rate)
    rw [←Nat.mul_assoc,show rate*196609=CommonRankParentTail.budget/152 by decide +kernel] at strict
    exact strict.trans_le h
  exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
    ⟨(arm_iff _ _).mpr ⟨i,low,left.1,cash _ left.1 left.2⟩,
     (arm_iff _ _).mpr ⟨j,high,right.1,cash _ right.1 right.2⟩⟩))

/-- A uniform lower floor throughout the old finite search certifies an actual
strict upgrade when the two trajectories also avoid synchronized contact. -/
theorem old_false {B d : ℕ} (priceB : W B=81000*B) (size : 2*d<B)
    (expensive : 81000*d<cost)
    (floor : ∀ j ≤ max 768 B.log2, B≤d*shortcutStep^[j] B)
    (apart : ∀ j ≤ max 768 B.log2, shortcutStep^[j] B≠shortcutStep^[j] (9*B-1)) :
    SeparateWalletCriterion.passes B=false := by
  have above (j : ℕ) (hi : j ≤ max 768 B.log2) : 2<shortcutStep^[j] B := by
    by_contra! small
    have h:=(floor j hi).trans (Nat.mul_le_mul_left d small)
    omega
  have deny : EvenCoverParentDensity.Accepted B=false := by
    apply reject
    intro j hi
    have dcap : d≤CommonRankParentTail.budget := by
      rw [←show cost=CommonRankParentTail.budget by decide +kernel];omega
    exact ⟨(floor j hi).trans (Nat.mul_le_mul_right _ dcap),above j hi,apart j hi⟩
  apply Bool.eq_false_iff.mpr
  intro accepted
  rcases Bool.or_eq_true_iff.mp accepted with old|pair
  · rw [deny] at old;contradiction
  obtain ⟨j,hi,pos,pay⟩:=(SeparateWalletCriterion.arm_iff _ _).mp (Bool.and_eq_true_iff.mp pair).1
  have base:=Nat.mul_le_mul_left 81000 (floor j hi)
  have more:=Nat.mul_lt_mul_of_pos_right expensive pos
  rw [←Nat.mul_assoc] at base
  rw [priceB] at pay
  exact (Nat.not_lt_of_ge pay) (base.trans_lt more)

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) →
    TriplingAgreementBelowWith W P (244+288*k) → (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith W P (91+144*i) → (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
  (∀ h, ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
    (∃ g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) → ¬accepts (82+288*h) →
    TriplingAgreementBelowWith W P (82+288*h) → (P (82+288*h) ↔ P (9*(82+288*h)-1)))

theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  rw [ThreeLow224RankWindow.residue_agreement_iff_remaining 1 (by decide) inv]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun k h _ => a k h,fun i h _ => b i h,fun k h _ => c k h⟩
  · rintro ⟨a,b,c⟩
    have cut (B : ℕ) (bot : Bottom B)
        (old : ¬accepts B → TriplingAgreementBelowWith W P B → (P B ↔ P (9*B-1)))
        (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
      by_cases h : accepts B=true
      · exact paid inv bot below h
      · exact old h below
    exact ⟨fun k h => cut _ (Or.inl (by omega)) (a k h),
      fun i h => cut _ (Or.inr (Or.inl (by omega))) (b i h),
      fun h guard => cut _ (Or.inr (Or.inr (by omega))) (c h guard)⟩

#print axioms of_receipts
#print axioms old_false
#print axioms paid
#print axioms criterion
end CollatzConjecture.ExactEvenGateCriterion
