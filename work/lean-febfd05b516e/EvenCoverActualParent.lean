import Collatz.Community.Ledger.OneFamilyEvenCoverLow0
import Collatz.Community.Ledger.ThreeLow224RankWindow

namespace CollatzConjecture.EvenCoverActualParent
open Function TriplingNineStackedThree
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree

abbrev W := ThreeLow224RankWindow.W 1
def multiplier : ℕ := 2097152000*152*weight 5
def cost : ℕ := multiplier*196609

/-- Uses the certified even-index comparisons at their actual prices under
an arbitrary caller rank. The caller need only buy the finite initial segment. -/
theorem wallet {R : ℕ→ℕ} {B n : ℕ} {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith R P B) (pos : 0<n)
    (cash : ∀ k, 10+288*k < 196609*n → R (10+288*k)<R B) : P n ↔ P 1 := by
  apply EvenCoverCert.invariant_below_of_low0 inv n _ n pos le_rfl
  exact fun k bound => below (10+288*k) (by omega) (by omega) (cash k bound)

theorem cap (c : ℕ) : W c ≤ multiplier*c := by
  have localCap : rank c ≤ 152*weight 5*c := by
    unfold rank
    split
    · have h:=Nat.mul_le_mul_right c (rank_cap c)
      nlinarith only [h,Nat.zero_le (weight 5*c)]
    · exact le_of_eq (by ring)
  calc
    W c ≤ (2097152000*1)*rank c := cap_rank 1 c (by decide)
    _ ≤ (2097152000*1)*(152*weight 5*c) := Nat.mul_le_mul_left _ localCap
    _ = multiplier*c := by unfold multiplier;ring

set_option maxHeartbeats 1000000 in
theorem bottom_floor {B : ℕ} (bot : Bottom B) : B ≤ W B := by
  have base : B ≤ ThreeExtendedSkipRank.W B := by
    unfold ThreeExtendedSkipRank.W
    split
    · rw [ThreeOriginalPrices.rank_bottom B bot];omega
    split
    · rw [ThreeOriginalPrices.rank_bottom B bot];omega
    rcases bot with row|row|row
    · obtain ⟨k,rfl⟩ : ∃ k, B=244+288*k := ⟨B/288,by omega⟩
      rw [residueRank_224];split <;> omega
    · obtain ⟨k,rfl⟩ : ∃ k, B=91+144*k := ⟨B/144,by omega⟩
      rw [residueRank_303];split <;> omega
    · obtain ⟨k,rfl⟩ : ∃ k, B=82+288*k := ⟨B/288,by omega⟩
      rw [residueRank_314];split <;> omega
  unfold W ThreeLow224RankWindow.W
  split
  · exact Nat.le_mul_of_pos_left _ (by decide : 0 < 60831)
  split
  · exact base.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000))
  · exact base.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000*1))

set_option maxRecDepth 12000 in
theorem small_label {B n : ℕ} {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith W P B) (pos : 0<n) (cash : cost*n ≤ W B) :
    P n ↔ P 1 := by
  apply wallet inv below pos
  intro k bound
  have mulpos : 0 < multiplier := by decide
  calc
    W (10+288*k) ≤ multiplier*(10+288*k) := cap _
    _ < multiplier*(196609*n) := Nat.mul_lt_mul_of_pos_left bound mulpos
    _ = cost*n := (Nat.mul_assoc multiplier 196609 n).symm
    _ ≤ W B := cash

def Good (B : ℕ) : Prop := ∃ i j : ℕ,
  let x:=shortcutStep^[i] B
  let y:=shortcutStep^[j] (9*B-1)
  0<x ∧ 0<y ∧ cost*x ≤ W B ∧ cost*y ≤ W B

theorem pay {B : ℕ} {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith W P B) (good : Good B) : P B ↔ P (9*B-1) := by
  obtain ⟨i,j,l,r,c,d⟩:=good
  have label (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
  have a:=(label i B).trans (small_label inv below l c)
  have b:=(label j (9*B-1)).trans (small_label inv below r d)
  exact a.trans b.symm

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬Good (244+288*k) →
    TriplingAgreementBelowWith W P (244+288*k) → (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬Good (91+144*i) →
    TriplingAgreementBelowWith W P (91+144*i) → (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
  (∀ h, ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
    (∃ g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) → ¬Good (82+288*h) →
    TriplingAgreementBelowWith W P (82+288*h) → (P (82+288*h) ↔ P (9*(82+288*h)-1)))

/-- Same successor rank, same callers and earlier high/seed payments.
Only parents failing the two-endpoint even-index purchase remain. -/
theorem residue_agreement_iff_remaining {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (∀ n : ℕ, 0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  rw [ThreeLow224RankWindow.residue_agreement_iff_remaining 1 (by decide) inv]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun k h _ => a k h,fun i h _ => b i h,fun k h _ => c k h⟩
  · rintro ⟨a,b,c⟩
    have cut (B : ℕ) (old : ¬Good B → TriplingAgreementBelowWith W P B → (P B ↔ P (9*B-1)))
        (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
      by_cases ready : Good B
      · exact pay inv below ready
      · exact old ready below
    exact ⟨fun k h => cut _ (a k h),fun i h => cut _ (b i h),fun h o => cut _ (c h o)⟩

#print axioms wallet
#print axioms cap
#print axioms bottom_floor
#print axioms residue_agreement_iff_remaining
end CollatzConjecture.EvenCoverActualParent
