import Collatz.Community.Ledger.MixedPhaseSixWide

namespace CollatzConjecture.PhaseSixFullCoveredRank
open Function Finset TriplingNineStackedThree
open EvenCoverActualParent (W)
open MixedThreeHelperRank (R Discount Bundle)
open ExactEvenGateCriterion (accepts)
open MixedPhaseSixContacts (exponent sourceParameter cell)
open MixedPhaseSixWide (source donor)
open private Paid314 helper_open from Collatz.Community.Ledger.MixedHeightThreeRank

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

/-!
# The full unrestricted phase-six affine family at the common rank `R`

Implements n-ff7c61dfe7 (@ryansandford) at `ExactGateIndependentCriterion.criterion`.
`FullCovered B`: some phase-six cell `i : Fin 17` and period `t` give
`a = 806+54*(seed+180224*t)` and `B = 2^a*u-12` with `u > 0`, `u ≡ 1 mod 9*2^17`.
The payment reuses the lifted orbit contacts and rank receipt of
`MixedPhaseSixWide` (lean-5a5bf2ebf8de); it uses only these congruences and
positivity (no width, lower floor, scan failure or frontier hypothesis).
Takes over the lapsed attempt of @deusalter (check c4d7b029).

* `fullCovered_iff_wide`: `FullCovered = MixedPhaseSixWide.Wide`.
* `donor_rank_receipt`: `D = 2^a*u-21` has `0 < D`, `D%9=1`,
  `R D ≤ 81000*D < 81000*B = R B`.
* `positive_contacts`: the two lifted orbit contacts.
* `pay_fullCovered`: `P B ↔ P (9*B-1)` from agreement below `B` at rank `R`.
* `criterion`: `ExactGateIndependentCriterion.criterion` with `FullCovered`
  removed from the 224 callback; `strengthens`: every older remaining
  obligation implies the new one (all older branches preserved).
* `strict_old_callback_survival`: in every cell, above every bound, a
  `FullCovered` source survives all hypotheses of the old 224 callback
  (not discounted, nonempty frontier), so the reduction is strict.
-/

/-- The full unrestricted phase-six affine family. -/
def FullCovered (B : ℕ) : Prop := ∃ i : Fin 17, ∃ t u : ℕ, 0 < u ∧ u%(9*2^17)=1 ∧
  B=2^(806+54*((cell i).seed+180224*t))*u-12

private theorem modulus : (9*2^17:ℕ)=1179648 := by norm_num

theorem fullCovered_iff_wide {B : ℕ} : FullCovered B ↔ MixedPhaseSixWide.Wide B := by
  constructor
  · rintro ⟨i,t,u,pu,hu,eq⟩
    rw [modulus] at hu
    exact ⟨i,t,u,pu,hu,eq.symm⟩
  · rintro ⟨i,t,u,pu,hu,eq⟩
    refine ⟨i,t,u,pu,?_,eq.symm⟩
    rw [modulus]
    exact hu

private theorem not_discount {B : ℕ} (row : B%576=244) : ¬Discount B := by
  intro h
  rcases helper_open h.1 with ⟨k,hk,_⟩|⟨k,hk,_⟩ <;> omega

/-- The donor `D = 2^a*u-21` and its actual rank receipt. -/
theorem donor_rank_receipt (i : Fin 17) (t u : ℕ) (pu : 0 < u) (hu : u%(9*2^17)=1) :
    0 < 2^(exponent (sourceParameter i t))*u-21 ∧
    (2^(exponent (sourceParameter i t))*u-21)%9=1 ∧
    R (2^(exponent (sourceParameter i t))*u-21) ≤
      81000*(2^(exponent (sourceParameter i t))*u-21) ∧
    81000*(2^(exponent (sourceParameter i t))*u-21) <
      81000*(2^(exponent (sourceParameter i t))*u-12) ∧
    81000*(2^(exponent (sourceParameter i t))*u-12) =
      R (2^(exponent (sourceParameter i t))*u-12) := by
  rw [modulus] at hu
  show 0 < donor (exponent (sourceParameter i t)) u ∧
    donor (exponent (sourceParameter i t)) u%9=1 ∧
    R (donor (exponent (sourceParameter i t)) u) ≤ 81000*donor (exponent (sourceParameter i t)) u ∧
    81000*donor (exponent (sourceParameter i t)) u < 81000*source (exponent (sourceParameter i t)) u ∧
    81000*source (exponent (sourceParameter i t)) u = R (source (exponent (sourceParameter i t)) u)
  obtain ⟨pos,res,smaller⟩ := MixedPhaseSixWide.donor_receipt (sourceParameter i t) u pu (by omega)
  obtain ⟨rs,rd⟩ := MixedPhaseSixWide.phase (sourceParameter i t) u (by omega)
  have wd := MixedPhaseSixWide.donor_price_of_row rd
  have ws := MixedPhaseSixWide.price_of_row rs
  refine ⟨pos,res,?_,?_,?_⟩
  · exact (MixedThreeHelperRank.domination _).trans_eq wd
  · rw [← wd, ← ws]
    exact smaller
  · rw [MixedThreeHelperRank.unchanged (not_discount rs), ws]

/-- Both positive lifted contacts (from `MixedPhaseSixWide.contacts`). -/
theorem positive_contacts (i : Fin 17) (t u : ℕ) (hu : u%(9*2^17)=1) :
    let a:=exponent (sourceParameter i t)
    let g:=(a-9)/11
    let r:=(a-9)%11
    let ce:=cell i
    shortcutStep^[ce.mersenneClock] (3^(a-5)*u-1)=shortcutStep^[ce.mersenneClock] (3^(a-8)*u-1) ∧
    shortcutStep^[ce.terminalClock+4] (16*(MixedPhaseSixOrbit.v g r*u)-17)=
      shortcutStep^[ce.terminalClock] (27*(MixedPhaseSixOrbit.v g r*u)-17) := by
  rw [modulus] at hu
  exact MixedPhaseSixWide.contacts i t u (by omega)

/-- Every `FullCovered` source is paid from agreement below it at rank `R`. -/
theorem pay_fullCovered {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (cov : FullCovered B) (below : TriplingAgreementBelowWith R P B) : P B ↔ P (9*B-1) := by
  obtain ⟨i,t,u,pu,hu,eq⟩ := (fullCovered_iff_wide).mp cov
  subst eq
  exact MixedPhaseSixWide.family inv i t u pu hu below

/-- The remaining callbacks with the full phase-six family removed. -/
def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) →
    ¬HeightThreeTernaryTrade.Bought (244+288*k) → ¬Bundle (244+288*k) →
    ¬FullCovered (244+288*k) →
    TriplingAgreementBelowWith R P (244+288*k) →
      ExactGateIndependentCriterion.Obligation P (244+288*k)) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith R P (91+144*i) →
      ExactGateIndependentCriterion.Obligation P (91+144*i)) ∧
  (∀ h, ¬Paid314 h → ¬accepts (82+288*h) →
    TriplingAgreementBelowWith R P (82+288*h) →
      ExactGateIndependentCriterion.Obligation P (82+288*h))

/-- Every older remaining obligation implies the new one. -/
theorem strengthens {P : ℕ→Prop} (old : ExactGateIndependentCriterion.Remaining P) :
    Remaining P :=
  ⟨fun k h1 h2 h3 h4 _ => old.1 k h1 h2 h3 h4,old.2.1,old.2.2⟩

/-- The strengthened common-rank criterion. -/
theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  constructor
  · intro all
    exact strengthens ((ExactGateIndependentCriterion.criterion inv).mp all)
  intro ⟨p224,p303,p314⟩
  apply (MixedThreeHelperRank.criterion inv).mpr
  have discharge {B : ℕ} (bot : Bottom B)
      (next : ¬accepts B → TriplingAgreementBelowWith R P B →
        ExactGateIndependentCriterion.Obligation P B)
      (below : TriplingAgreementBelowWith R P B) : P B ↔ P (9*B-1) := by
    by_cases yes : accepts B=true
    · exact ExactGateTypedCriterion.paid inv bot yes below
    have rest := next yes below
    by_cases disc : Discount B
    · exact rest.1 disc
    exact IndependentParentFrontier.bottom ExactGateIndependentCriterion.refines inv bot
      (MixedThreeHelperRank.below_at_unchanged disc below) (rest.2 disc)
  refine ⟨fun k h _ tb mix below => ?_,
    fun i h _ => discharge (Or.inr (Or.inl (by omega))) (p303 i h),
    fun h g _ => discharge (Or.inr (Or.inr (by omega))) (p314 h g)⟩
  by_cases cov : FullCovered (244+288*k)
  · exact pay_fullCovered inv cov below
  exact discharge (Or.inl (by omega)) (fun no => p224 k h no tb mix cov) below

/-- Strictness: in each of the 17 cells and above every bound, a `FullCovered`
source survives every hypothesis of the old 224 callback, is not discounted,
and has a nonempty independent frontier. -/
theorem strict_old_callback_survival (i : Fin 17) (X : ℕ) : ∃ k, X < 244+288*k ∧
    FullCovered (244+288*k) ∧ ¬2^19 ∣ 56+72*k ∧ ¬accepts (244+288*k) ∧
    ¬HeightThreeTernaryTrade.Bought (244+288*k) ∧ ¬Bundle (244+288*k) ∧
    ¬Discount (244+288*k) ∧ (ExactGateIndependentCriterion.frontier (244+288*k)).Nonempty := by
  obtain ⟨B,hX,⟨j,t,u,lo,hi,hu,eq⟩,nb,acc,nbought,fr⟩ := MixedPhaseSixWide.cofinal i X
  have ro := MixedPhaseSixWide.range_open j t u lo hi hu
  have rs := (MixedPhaseSixWide.phase (sourceParameter j t) u (by omega)).1
  rw [eq] at rs
  obtain ⟨k,hk⟩ : ∃ k, B=244+288*k := ⟨B/288,by omega⟩
  subst hk
  refine ⟨k,hX,(fullCovered_iff_wide).mpr ⟨j,t,u,by omega,hu,eq⟩,ro.1 k eq,?_,nbought,nb,
    not_discount rs,fr⟩
  rw [acc]
  decide

#print axioms fullCovered_iff_wide
#print axioms donor_rank_receipt
#print axioms positive_contacts
#print axioms pay_fullCovered
#print axioms strengthens
#print axioms criterion
#print axioms strict_old_callback_survival
end CollatzConjecture.PhaseSixFullCoveredRank
