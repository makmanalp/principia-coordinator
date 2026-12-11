import Collatz.Ledger.Row314CircuitPayments
import Collatz.Ledger.Row314DemandedFloorChains

namespace CollatzConjecture.Row314CircuitFrontier

open Row314TariffBottom (parent Goal)
open Row314BuyerFootprints (weight)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OrientedTransfers (Sources)
open Row314TransferComponents (Representative)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def Outstanding (L h : ℕ) : Prop :=
  ¬Row314CircuitPayments.Covered L h ∧ ¬Row314DemandedFloorChains.Covered h

def HeightOne (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, h%2=0 → Shield (parent h) → Row314BuyerTransfers.Guard L h → Representative L (parent h) →
    ¬Row314Cell28ThreeGates.Whole h → Outstanding L h → Goal (weight L) P h

def HeightTwo (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, h%8=7 → Sources L h → Row314BuyerTransfers.Guard L h → Representative L (parent h) →
    ¬Row314H2Port.Replayed h → ¬Row314Cell28FloorCover.Covered h → Outstanding L h →
    Goal (weight L) P h

private theorem discharge {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h}
    (rest : Outstanding L h → Goal (weight L) P h) : Goal (weight L) P h := by
  by_cases circuit : Row314CircuitPayments.Covered L h
  · exact Row314CircuitPayments.covered_pay inv circuit
  by_cases floor : Row314DemandedFloorChains.Covered h
  · exact Row314DemandedFloorChains.covered_pay inv floor
  exact rest ⟨circuit, floor⟩

theorem callbacks {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    (Row314TransferComponents.HeightOne L P ∧ Row314TransferComponents.HeightTwo L P) ↔
      HeightOne L P ∧ HeightTwo L P := by
  constructor
  · rintro ⟨one,two⟩
    constructor
    · intro h even shield guard rep cut rest
      exact one h even shield guard rep cut (fun c => rest.1 (Row314CircuitPayments.previously_closed c))
    · intro h five sources guard rep replay cut rest
      exact two h five sources guard rep replay cut (fun c => rest.1 (Row314CircuitPayments.previously_closed c))
  rintro ⟨one,two⟩
  exact ⟨fun h even sh g r c _ => discharge inv (one h even sh g r c),
    fun h five s g r p c _ => discharge inv (two h five s g r p c)⟩

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ HeightOne L ReachesOne ∧ HeightTwo L ReachesOne :=
  (Row314TransferComponents.open_steps_iff_representatives big).trans (callbacks invariant L)

theorem collatz_of_remaining {L : ℕ} (big : 2^77<L) (one : HeightOne L ReachesOne)
    (two : HeightTwo L ReachesOne) : ∀ n : ℕ, 0<n → ∃ m, collatzStep^[m] n = 1 := by
  obtain ⟨cycles,bounded⟩ := (open_steps_iff_remaining big).2 ⟨one,two⟩
  exact collatz_of_open_steps cycles bounded

/-- Two actual demanded families that the new callbacks never request. -/
theorem two_demanded_rays (L z : ℕ) :
    (Row314BuyerFootprints.Explicit L (Row314DemandedFloorChains.Ray101.ix z) ∧
      ¬Outstanding L (Row314DemandedFloorChains.Ray101.ix z)) ∧
    (Row314BuyerFootprints.Explicit L (Row314DemandedFloorChains.Ray188.ix z) ∧
      ¬Outstanding L (Row314DemandedFloorChains.Ray188.ix z)) :=
  ⟨⟨Row314DemandedFloorChains.Ray101.explicit L z, fun o => o.2 (Row314DemandedFloorChains.Ray101.covered z)⟩,
   ⟨Row314DemandedFloorChains.Ray188.explicit L z, fun o => o.2 (Row314DemandedFloorChains.Ray188.covered z)⟩⟩

#print axioms open_steps_iff_remaining
#print axioms collatz_of_remaining
#print axioms two_demanded_rays
end CollatzConjecture.Row314CircuitFrontier
