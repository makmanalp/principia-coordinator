import Collatz.Community.Ledger.Row314Cell28FloorCover
import Collatz.Community.Ledger.row314_h2_port_overlap

namespace CollatzConjecture.Row314BuyerTransfers

open Row314TariffBottom (parent Goal)
open Row314BuyerFootprints (weight Kept)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 2048

/-- The exclusions shared by both families at the same physical caller. -/
def Guard (L h : ℕ) : Prop :=
  h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h ∧
  ¬Row314CommonRank.Paid (weight L) h ∧ ¬Row314TwoDonorCuts.Cut h

def HeightOne (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, h%2=0 → Shield (parent h) → Guard L h → Goal (weight L) P h

def HeightTwo (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, h%8=7 → Kept L (parent h) → Guard L h → ¬Row314H2Port.Replayed h →
    ¬Row314Cell28FloorCover.Covered h →
    Goal (weight L) P h

/-- An invariant comparison buys the entire intermediate book at the original height-two caller. -/
theorem callbacks {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TwoDonorCuts.BuyerRemaining L P ↔ HeightOne L P ∧ HeightTwo L P := by
  constructor
  · intro old
    constructor
    · rintro h even shield ⟨sp,six,checked,paid,cut⟩
      exact old h ⟨Or.inl ⟨even,shield⟩,sp,six,checked⟩ paid cut
    · rintro h five kept ⟨sp,six,checked,paid,cut⟩ _ _
      exact old h ⟨Or.inr ⟨five,kept⟩,sp,six,checked⟩ paid cut
  rintro ⟨one,two⟩ h ⟨tight,sp,six,checked⟩ paid cut
  have guard : Guard L h := ⟨sp,six,checked,paid,cut⟩
  rcases tight with ⟨even,shield⟩ | ⟨five,kept⟩
  · exact one h even shield guard
  by_cases book : Row314H2Port.Replayed h
  · exact Row314H2Port.pay_replayed inv book
  by_cases floorBook : Row314Cell28FloorCover.Covered h
  · exact Row314Cell28FloorCover.covered_pay inv floorBook
  exact two h five kept guard book floorBook

theorem open_steps_iff_callbacks {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ HeightOne L ReachesOne ∧ HeightTwo L ReachesOne :=
  (Row314TwoDonorCuts.open_steps_iff_buyer_remaining big).trans (callbacks invariant)

/-- The substitution removes a whole family from the preceding explicit frontier,
even after all nine two-donor charts have been removed. -/
theorem additional_family (L z : ℕ) :
    Row314BuyerFootprints.Explicit L (Row314H2PortOverlap.h z) ∧
    ¬Row314TwoDonorCuts.Cut (Row314H2PortOverlap.h z) ∧
    Row314H2Port.Replayed (Row314H2PortOverlap.h z) := by
  obtain ⟨explicit,book⟩ := Row314H2PortOverlap.explicit_and_replayed L z
  refine ⟨explicit,?_,book⟩
  rintro ⟨i,_,t,eq⟩
  have sep : ∀ j : Fin 10, RebookedCrossedCuts.separated
      Row314H2PortOverlap.base Row314H2PortOverlap.stride
      (TwoHelperCatalog.baseB j) (TwoHelperCatalog.stepB j) := by decide +kernel
  apply TwoHelperLedgerCuts.different (sep i) z t
  calc
    Row314H2PortOverlap.base + Row314H2PortOverlap.stride*z =
      parent (Row314H2PortOverlap.h z) := by
        unfold parent Row314H2PortOverlap.h Row314H2PortOverlap.k
          Row314H2PortOverlap.base Row314H2PortOverlap.stride
        omega
    _ = _ := eq

theorem collatz_of_callbacks {L : ℕ} (big : 2^77<L)
    (one : HeightOne L ReachesOne) (two : HeightTwo L ReachesOne) :
    ∀ n : ℕ, 0<n → ∃ m, collatzStep^[m] n = 1 := by
  obtain ⟨cycles,bounded⟩ := (open_steps_iff_callbacks big).2 ⟨one,two⟩
  exact collatz_of_open_steps cycles bounded

#print axioms open_steps_iff_callbacks
#print axioms additional_family
#print axioms collatz_of_callbacks
end CollatzConjecture.Row314BuyerTransfers
