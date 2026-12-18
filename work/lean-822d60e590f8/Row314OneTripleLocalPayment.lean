import Collatz.Community.Ledger.Row314FloorSourceJointFrontier

namespace CollatzConjecture.Row314OneTripleLocalPayment

open ThreeHeightSixGateCertificates (value)
open Row314CommonRank (Below)
open Row314FloorSourceJointFrontier (Local SourceLeaf)
open Row314NestedSiblingRule (Mark price)
open ThreeLowPairRank (Q)

/-- A single actual source occurrence with a local chain pays a marked caller.
The chain's helpers inherit that occurrence's owner and have unit tariff. -/
theorem pay_of_local {extra P : ℕ → Prop}
    (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {h j v c : ℕ}
    (mark : Mark extra c) (source : SourceLeaf extra h j v c)
    (cut : Local h j v c) (below : Below (price extra) P c) : Q P c := by
  classical
  have callerPrice : price extra c = c := Row314CostlyTerminalLift.at_discount mark
  obtain ⟨i,d,z,⟨guard,residual,five,chosen⟩,_,_,carry⟩ := source
  obtain ⟨C,t,rfl,valid,small,cert⟩ := cut
  apply C.pay inv valid t _ below
  intro g mem
  obtain ⟨branch,eligible⟩ := cert g mem
  have sibling := carry _ branch
  have tagged : Mark extra (value g.form t) := by
    rcases eligible with floor | outside
    · exact Row314OwnerFloorDiscount.floor_mark guard residual five floor chosen sibling
    · exact Row314OwnerFloorDiscount.unshielded_mark inc guard residual five chosen sibling outside
  have helperPrice : price extra (value g.form t) = value g.form t :=
    Row314CostlyTerminalLift.at_discount tagged
  obtain ⟨positive,smaller,residue⟩ := C.small_values small t g mem
  exact ⟨positive,residue,(helperPrice.trans_lt smaller).trans_eq callerPrice.symm⟩

#print axioms pay_of_local

end CollatzConjecture.Row314OneTripleLocalPayment
