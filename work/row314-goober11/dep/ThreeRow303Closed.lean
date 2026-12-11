import Collatz.Community.Ledger.ThreeLowPairRank
import Collatz.Community.Ledger.ThreeHeightFourFullCoverage
import Collatz.Community.Ledger.Row303HeightFiveFullCover
import Collatz.Community.Ledger.OneFamilyEvenCoverLow0

namespace CollatzConjecture.ThreeRow303Closed
open TriplingNineStackedThree
open ThreeLowPairRank (Q)
open private retained from Collatz.Community.Ledger.ThreeLowPairRank

abbrev budget : ℕ := 2^34
noncomputable abbrev weight := ThreeLowPairRank.W budget

theorem four {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith weight P (91+288*t)) : Q P (91+288*t) :=
  ThreeHeightFourFullCoverage.pay_all inv t (ThreeLowPairRank.buy4 (by omega) below)

theorem five {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith weight P (523+576*k)) : Q P (523+576*k) :=
  Row303HeightFiveFullCover.pay inv k (ThreeLowPairRank.buy5 (by omega) below)

/-- Every positive physical row-303 caller buys its comparison at the same rank. -/
theorem row303 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i : ℕ)
    (below : TriplingAgreementBelowWith weight P (91+144*i)) : Q P (91+144*i) := by
  by_cases high : 64 ∣ 272+432*i
  · apply retained inv (Or.inr (Or.inl (by omega))) ?_ below
    rintro (⟨k,eq,_⟩ | ⟨j,eq,low,_⟩ | ⟨h,eq,_⟩)
    · omega
    · change ¬64 ∣ 272+432*j at low
      omega
    · omega
  · by_cases even : i%2=0
    · have shape : 91+144*i=91+288*(i/2) := by omega
      rw [shape] at below ⊢
      exact four inv _ below
    · have shape : 91+144*i=523+576*(i/4) := by omega
      rw [shape] at below ⊢
      exact five inv _ below

/-- The original low guards of rows 224 and 314, at the new common rank. -/
def Remaining (P : ℕ → Prop) : Prop :=
  (∀ k, ¬2^8∣56+72*k → TriplingAgreementBelowWith weight P (244+288*k) →
    Q P (244+288*k)) ∧
  (∀ h, ¬(2^6∣46+162*h ∨ 2^7∣56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
    TriplingAgreementBelowWith weight P (82+288*h) → Q P (82+288*h))

theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ Remaining P := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega), fun h _ _ => all _ (by omega) (by omega)⟩
  rintro ⟨r224,r314⟩
  have paid (b : ℕ) (_ : ThreeLowPairRank.Open b) (row : b%144=91)
      (below : TriplingAgreementBelowWith weight P b) : Q P b := by
    obtain ⟨i,rfl⟩ : ∃ i, b=91+144*i := ⟨b/144,by omega⟩
    exact row303 inv i below
  apply (ThreeLowPairRank.criterion budget (fun b => b%144=91) inv paid).mpr
  intro b live outside below
  rcases live with ⟨k,rfl,need⟩ | ⟨i,rfl,_⟩ | ⟨h,rfl,need⟩
  · exact r224 k need below
  · exact (outside (by omega)).elim
  · exact r314 h need below

private theorem invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) :=
  (reachesOne_iff_shortcut n).trans
    ((shortcutReachesOne_step_iff n).symm.trans (reachesOne_iff_shortcut _).symm)

theorem collatz_iff_remaining : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining ReachesOne :=
  ⟨fun all => (residue_agreement_iff_remaining invariant).mp
    (fun n pos _ => ⟨fun _ => all (9*n-1) (by omega), fun _ => all n pos⟩),
   fun h => EvenCoverCert.collatz_iff_low0.mpr fun k =>
    (residue_agreement_iff_remaining invariant).mpr h (10+288*k) (by omega) (by omega)⟩

theorem open_steps_iff_remaining : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  ⟨fun h => collatz_iff_remaining.mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz (collatz_iff_remaining.mpr h)⟩

#print axioms four
#print axioms five
#print axioms row303
#print axioms residue_agreement_iff_remaining
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.ThreeRow303Closed
