import Collatz.Community.Ledger.ExactGateTypedCriterion
import Collatz.Community.Ledger.ExactGateLowCylinders
import Collatz.Community.Ledger.IndependentParentFrontier
import Collatz.Community.Ledger.ThirdTypedPurchase

namespace CollatzConjecture.ExactGateIndependentCriterion
open Function Finset TriplingNineStackedThree
open EvenCoverActualParent (W)
open MixedThreeHelperRank (R Discount Bundle)
open ExactEvenGateCriterion (accepts)
open IndependentParentFrontier (Menu Refines)
open MixedNamedEvenHelper (a c)
open ExactGateLowCylindersOrbit
open private Paid314 shapes dom helper_bottom from Collatz.Community.Ledger.MixedHeightThreeRank
open private lower_floor from Collatz.Community.Ledger.ExactGateTypedCriterion
open private gate_member expensive from Collatz.Community.Ledger.MixedHeightThreeTypedCriterion
open private named_price from Collatz.Community.Ledger.EightGateOuterPurchase
open private continuous from Collatz.Community.Ledger.ExactGateLowCylinders

set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 4096

private theorem typed_step (F : Menu) (gain : ℕ→ℕ)
    (spend : ∀ {P : ℕ→Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
      ∀ {B q : ℕ}, W (EightGateMixedRow.source q) ≤ gain q*W B →
      TriplingAgreementBelowWith W P B →
      (P (EightGateMixedRow.source q) ↔ P (9*EightGateMixedRow.source q-1))) :
    Refines F (fun B => (F B).filter fun d => ¬(d%3456=298 ∧ W d ≤ gain (d/3456)*W B)) := by
  apply IndependentParentFrontier.filter_paid F (fun B d => d%3456=298 ∧ W d ≤ gain (d/3456)*W B)
  intro P inv B below d fit
  let q := d/3456
  have shape : d=EightGateMixedRow.source q := by dsimp [q,EightGateMixedRow.source];omega
  have ok : W (EightGateMixedRow.source q) ≤ gain q*W B := shape ▸ fit.2
  rw [shape]
  exact spend inv ok below

theorem refines : Refines ScaledResidualRecursion.frontier ThirdTypedPurchase.frontier :=
  IndependentParentFrontier.trans
    (typed_step _ (fun _ => 128) (by
      intro P inv B q h below
      exact EightGateOuterPurchase.pay inv (B:=B) (q:=q) h below))
    (IndependentParentFrontier.trans
      (typed_step _ DeepTypedWords.gain (by
        intro P inv B q h below
        exact DeepTypedPurchase.pay inv (B:=B) (q:=q) h below))
      (typed_step _ ThirdTypedWords.gain (by
        intro P inv B q h below
        exact ThirdTypedPurchase.pay inv (B:=B) (q:=q) h below)))

abbrev frontier := IndependentParentFrontier.frontier ThirdTypedPurchase.frontier

/-- Fixed original price receipts at any two allowed clocks empty the
independently minimized even gate frontier. -/
theorem empty_of_receipts {B i j : ℕ} (li : i ≤ IndependentParentEndpoints.horizon B)
    (lj : j ≤ IndependentParentEndpoints.horizon B)
    (l : (CommonRankParentTail.budget/152)*shortcutStep^[i] B ≤ W B)
    (r : (CommonRankParentTail.budget/152)*shortcutStep^[j] (9*B-1) ≤ W B) :
    frontier B=∅ := by
  let x := max (shortcutStep^[i] B) (shortcutStep^[j] (9*B-1))
  have limit : IndependentParentEndpoints.cap B ≤ x := IndependentParentEndpoints.optimal li lj
  have wallet : (CommonRankParentTail.budget/152)*x ≤ W B := by
    dsimp [x]
    rcases le_total (shortcutStep^[i] B) (shortcutStep^[j] (9*B-1)) with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d mem
  have facts := mem_filter.mp mem
  have core := refines.1 B facts.1
  obtain ⟨_,phase,dear,_⟩ := mem_filter.mp (mem_filter.mp core).1
  have small := facts.2.trans_le (Nat.mul_le_mul_left 196609 limit)
  have shape : d=10+288*(d/288) := by omega
  have fee : W d=ExactEvenGatePrice.rate*d := by
    conv_lhs => rw [shape,ExactEvenGatePrice.price]
    rw [←shape]
  have compare : W d < W B := calc
    _ = ExactEvenGatePrice.rate*d := fee
    _ < ExactEvenGatePrice.rate*(196609*x) :=
      Nat.mul_lt_mul_of_pos_left small (by decide +kernel)
    _ = (CommonRankParentTail.budget/152)*x := by
      rw [←Nat.mul_assoc,show ExactEvenGatePrice.rate*196609=CommonRankParentTail.budget/152 by decide +kernel]
    _ ≤ _ := wallet
  exact (Nat.not_lt_of_ge dear) compare

theorem empty303 {z : ℕ} (res : z%9=4) : frontier (cylinder303 z)=∅ := by
  have pos : 0 < z := by omega
  obtain ⟨e1,e2⟩ := cylinder303_endpoints pos
  apply empty_of_receipts (i:=347) (j:=484)
    (by unfold IndependentParentEndpoints.horizon;omega)
    (by unfold IndependentParentEndpoints.horizon;omega)
  · rw [e1]
    exact (continuous (s:=3^160*2^137) (m:=44) pos (by decide +kernel)
      (ExactGateLowCylinders.original_price303 res) (by decide +kernel)).2
  · rw [e2]
    exact (continuous (s:=9*3^244) (m:=28) pos (by decide +kernel)
      (ExactGateLowCylinders.original_price303 res) (by decide +kernel)).2

theorem empty314 {z : ℕ} (res : z%9=4) : frontier (cylinder314 z)=∅ := by
  have pos : 0 < z := by omega
  obtain ⟨e1,e2⟩ := cylinder314_endpoints pos
  apply empty_of_receipts (i:=484) (j:=347)
    (by unfold IndependentParentEndpoints.horizon;omega)
    (by unfold IndependentParentEndpoints.horizon;omega)
  · rw [e1]
    exact (continuous (s:=3^247) (m:=28) pos (by decide +kernel)
      (ExactGateLowCylinders.original_price314 res) (by decide +kernel)).2
  · rw [e2]
    exact (continuous (s:=9*3^159*2^137) (m:=44) pos (by decide +kernel)
      (ExactGateLowCylinders.original_price314 res) (by decide +kernel)).2

private theorem helper_size {B : ℕ} (disc : Discount B) : (2:ℕ)^816 ≤ B := by
  obtain ⟨t,i,_,cases⟩ := disc.1
  let k := MixedBundleHeight.grade t
  let v := 1+9*i
  obtain ⟨g,p⟩ := dom t i
  have low : (2:ℕ)^803 ≤ 2^(11*k)*v :=
    (Nat.pow_le_pow_right (by decide) (by dsimp [k] at *;omega)).trans
      (Nat.le_mul_of_pos_right _ p)
  have base : 0 < (2:ℕ)^803 := Nat.two_pow_pos _
  obtain ⟨_,h1,h2,h3⟩ := shapes k v
  have r : (2:ℕ)^816=8192*2^803 := by rw [show (816:ℕ)=13+803 by decide,pow_add];rfl
  change B=MixedThreeHelperTrajectory.c1 k v ∨ B=MixedThreeHelperTrajectory.c2 k v ∨
    B=MixedThreeHelperTrajectory.c3 k v at cases
  rcases cases with rfl|rfl|rfl
  · rw [r,h1];omega
  · rw [r,h2];omega
  · rw [r,h3];omega

private theorem inside_gate {B : ℕ} (size : (2:ℕ)^816 ≤ B) :
    ∃ t, 206*c t < 196609*B ∧ 0 < c t ∧ B ≤ 64*c t := by
  by_cases large : (2:ℕ)^830 ≤ B
  · have pos : 0 < B := (Nat.two_pow_pos 816).trans_le size
    let t := (B.log2-830)/6+10
    have lg := (Nat.le_log2 pos.ne').mpr large
    have low : a t ≤ B.log2 := by dsimp [t,a];omega
    have high : B.log2+1 ≤ a t+6 := by dsimp [t,a];omega
    have fit : 2^(a t) ≤ B := (Nat.le_log2 pos.ne').mp low
    have lower_pow : (2:ℕ)^10 ≤ 2^(a t) := Nat.pow_le_pow_right (by decide)
      (by unfold a;omega)
    have grow : B < 64*2^(a t) := by
      have e : B < 2^(a t+6) := Nat.lt_log2_self.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) high)
      rw [pow_add (2:ℕ) (a t) 6] at e
      change B < 2^(a t)*64 at e
      omega
    have lo : 64*2^(a t) ≤ c t := by unfold c;omega
    have hi : 206*c t < 196609*B := by unfold c;omega
    exact ⟨t,hi,by omega,by omega⟩
  · have low : (2:ℕ)^824 ≤ c 8 := by
      change (2:ℕ)^824 ≤ 72*2^818-854
      rw [show (824:ℕ)=818+6 by decide,pow_add (2:ℕ) 818 6]
      have h : (2:ℕ)^10 ≤ 2^818 := Nat.pow_le_pow_right (by decide) (by decide)
      change (2:ℕ)^818*64 ≤ 72*2^818-854
      omega
    have high : c 8 ≤ (2:ℕ)^825 := by
      change 72*(2:ℕ)^818-854 ≤ 2^825
      rw [show (825:ℕ)=818+7 by decide,pow_add (2:ℕ) 818 7]
      change 72*(2:ℕ)^818-854 ≤ 2^818*128
      omega
    have bound : B ≤ 64*c 8 := calc
      _ ≤ (2:ℕ)^830 := by omega
      _ = 64*2^824 := by rw [show (830:ℕ)=6+824 by decide,pow_add];rfl
      _ ≤ _ := Nat.mul_le_mul_left _ low
    have inside : 206*c 8 < 196609*B := calc
      _ ≤ 206*2^825 := Nat.mul_le_mul_left _ high
      _ = 105472*2^816 := by rw [show (825:ℕ)=9+816 by decide,pow_add];ring
      _ < 196609*2^816 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
      _ ≤ _ := Nat.mul_le_mul_left _ size
    exact ⟨8,inside,(Nat.two_pow_pos _).trans_le low,bound⟩

theorem discounted_frontier {B : ℕ} (disc : Discount B) : (frontier B).Nonempty := by
  have bot := helper_bottom disc.1
  obtain ⟨t,lim,pos,compare⟩ := inside_gate (helper_size disc)
  obtain ⟨i,hi,_,_,endpoint,_⟩ := IndependentParentEndpoints.clocks B
  have lo := (lower_floor disc hi).trans (Nat.mul_le_mul_left 206 endpoint)
  have bp : 0 < B := (ScaledOuterTrajectories.compact bot).1
  have earlier := gate_member bot t (by omega) pos compare
  have dear := expensive bot pos compare (named_price t)
  have gain : ThirdTypedWords.gain (c t/3456) ≤ 5120 := by
    unfold ThirdTypedWords.gain
    split <;> decide
  have later : c t∈ThirdTypedPurchase.frontier B := mem_filter.mpr
    ⟨earlier,fun h => Nat.not_lt_of_ge (h.2.trans (Nat.mul_le_mul_right _ gain)) dear⟩
  exact ⟨c t,mem_filter.mpr ⟨later,by omega⟩⟩

/-- The remaining actual callers use either their direct discounted
callback or the newest independently minimized typed gate frontier. -/
def Obligation (P : ℕ→Prop) (B : ℕ) : Prop :=
  (Discount B → (P B ↔ P (9*B-1))) ∧
  (¬Discount B → ∀ d∈frontier B, P d ↔ P (9*d-1))

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) →
    ¬HeightThreeTernaryTrade.Bought (244+288*k) → ¬Bundle (244+288*k) →
    TriplingAgreementBelowWith R P (244+288*k) → Obligation P (244+288*k)) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith R P (91+144*i) → Obligation P (91+144*i)) ∧
  (∀ h, ¬Paid314 h → ¬accepts (82+288*h) →
    TriplingAgreementBelowWith R P (82+288*h) → Obligation P (82+288*h))

theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  constructor
  · intro all
    have each {B : ℕ} (bot : Bottom B) (pos : 0 < B) (unit : B%9=1)
        (below : TriplingAgreementBelowWith R P B) : Obligation P B :=
      ⟨fun _ => all B pos unit,fun unchanged =>
        (IndependentParentFrontier.criterion refines inv).mp all B bot
          (MixedThreeHelperRank.below_at_unchanged unchanged below)⟩
    exact ⟨fun _ _ _ _ _ => each (Or.inl (by omega)) (by omega) (by omega),
      fun _ _ _ => each (Or.inr (Or.inl (by omega))) (by omega) (by omega),
      fun _ _ _ => each (Or.inr (Or.inr (by omega))) (by omega) (by omega)⟩
  intro ⟨p224,p303,p314⟩
  apply (MixedThreeHelperRank.criterion inv).mpr
  have discharge {B : ℕ} (bot : Bottom B)
      (next : ¬accepts B → TriplingAgreementBelowWith R P B → Obligation P B)
      (below : TriplingAgreementBelowWith R P B) : P B ↔ P (9*B-1) := by
    by_cases yes : accepts B=true
    · exact ExactGateTypedCriterion.paid inv bot yes below
    have rest := next yes below
    by_cases disc : Discount B
    · exact rest.1 disc
    exact IndependentParentFrontier.bottom refines inv bot
      (MixedThreeHelperRank.below_at_unchanged disc below) (rest.2 disc)
  exact ⟨fun k h _ tb mix => discharge (Or.inl (by omega))
      (fun no => p224 k h no tb mix),
    fun i h _ => discharge (Or.inr (Or.inl (by omega))) (p303 i h),
    fun h g _ => discharge (Or.inr (Or.inr (by omega))) (p314 h g)⟩

#print axioms refines
#print axioms empty303
#print axioms empty314
#print axioms discounted_frontier
#print axioms criterion
end CollatzConjecture.ExactGateIndependentCriterion
