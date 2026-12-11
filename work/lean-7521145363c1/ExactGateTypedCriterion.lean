import Collatz.Community.Ledger.ExactEvenGateCriterion
import Collatz.Community.Ledger.MixedHeightThreeTypedCriterion

namespace CollatzConjecture.ExactGateTypedCriterion
open Function TriplingNineStackedThree
open EvenCoverActualParent (W)
open MixedThreeHelperRank (R Discount Bundle)
open MixedHeightThreeTypedCriterion (Obligation)
open ExactEvenGateCriterion (accepts)
open private floors dom helper_bottom Paid314 from Collatz.Community.Ledger.MixedHeightThreeRank
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

private theorem lower_floor {B j : ℕ} (disc : Discount B) (scan : j ≤ max 768 B.log2) :
    B ≤ 206*shortcutStep^[j] B := by
  obtain ⟨t,i,lim,kind⟩ := disc.1
  obtain ⟨g,p⟩ := dom t i
  obtain ⟨f1,f2,f3⟩ := floors (MixedBundleHeight.grade t) (1+9*i) j g p lim
  rcases kind with rfl|rfl|rfl
  · exact f1 scan
  · exact f2 scan
  · exact f3 scan

/-- Every acceptance by the exact independent scan occurs where the
common successor keeps the original caller price. -/
theorem accepted_unchanged {B : ℕ} (paid : accepts B=true) : ¬Discount B := by
  intro disc
  rcases Bool.or_eq_true_iff.mp paid with old|both
  · rw [disc.2] at old
    contradiction
  obtain ⟨j,scan,xpos,cash⟩ := (ExactEvenGateCriterion.arm_iff B B).mp
    (Bool.and_eq_true_iff.mp both).1
  let x:=shortcutStep^[j] B
  have floor : B ≤ 206*x := lower_floor disc scan
  have gate : x ≤ ExactEvenGatePrice.last x := by
    unfold ExactEvenGatePrice.last
    omega
  have cap:=cap_rank 1 B (by decide)
  rw [ThreeOriginalPrices.rank_bottom B (helper_bottom disc.1)] at cap
  change W B ≤ 2097152000*B at cap
  have comparison : W B ≤ ExactEvenGatePrice.rate*ExactEvenGatePrice.last x := calc
    _ ≤ 2097152000*B := cap
    _ ≤ 2097152000*(206*x) := Nat.mul_le_mul_left _ floor
    _ = (2097152000*206)*x := by ring
    _ ≤ ExactEvenGatePrice.rate*x := Nat.mul_le_mul_right _ (by decide +kernel)
    _ ≤ _ := Nat.mul_le_mul_left _ gate
  exact (Nat.not_lt_of_ge comparison) cash

theorem paid {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {B : ℕ}
    (bot : Bottom B) (yes : accepts B=true) (below : TriplingAgreementBelowWith R P B) :
    P B ↔ P (9*B-1) :=
  ExactEvenGateCriterion.paid inv bot
    (MixedThreeHelperRank.below_at_unchanged (accepted_unchanged yes) below) yes

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) →
    ¬HeightThreeTernaryTrade.Bought (244+288*k) → ¬Bundle (244+288*k) →
    TriplingAgreementBelowWith R P (244+288*k) → Obligation P (244+288*k)) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith R P (91+144*i) → Obligation P (91+144*i)) ∧
  (∀ h, ¬Paid314 h → ¬accepts (82+288*h) →
    TriplingAgreementBelowWith R P (82+288*h) → Obligation P (82+288*h))

/-- The exact independent payments, the typed finite gate payments, and
the mixed height-three transfer hold in a single common-rank criterion. -/
theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  constructor
  · intro all
    obtain ⟨p224,p303,p314⟩ := (MixedHeightThreeTypedCriterion.criterion inv).mp all
    have old_absent (B : ℕ) (no : ¬accepts B) : ¬SeparateWalletCriterion.passes B :=
      fun yes => no (ExactEvenGateCriterion.before yes)
    exact ⟨fun k h no => p224 k h (old_absent _ no),
      fun i h no => p303 i h (old_absent _ no),
      fun h g no => p314 h g (old_absent _ no)⟩
  intro ⟨p224,p303,p314⟩
  apply (MixedThreeHelperRank.criterion inv).mpr
  have discharge {B : ℕ} (bot : Bottom B)
      (next : ¬accepts B → TriplingAgreementBelowWith R P B → Obligation P B)
      (below : TriplingAgreementBelowWith R P B) : P B ↔ P (9*B-1) := by
    by_cases yes : accepts B=true
    · exact paid inv bot yes below
    have rest := next yes below
    by_cases disc : Discount B
    · exact rest.1 disc
    exact MixedHeightThreeTypedCriterion.buy_frontier inv bot
      (MixedThreeHelperRank.below_at_unchanged disc below) (rest.2 disc)
  exact ⟨fun k h _ tb mix => discharge (Or.inl (by omega))
      (fun no => p224 k h no tb mix),
    fun i h _ => discharge (Or.inr (Or.inl (by omega))) (p303 i h),
    fun h g _ => discharge (Or.inr (Or.inr (by omega))) (p314 h g)⟩

#print axioms accepted_unchanged
#print axioms paid
#print axioms criterion
end CollatzConjecture.ExactGateTypedCriterion
