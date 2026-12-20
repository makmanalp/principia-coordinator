-- Community port of Collatz/Ledger/Row314FloorSourceJointFrontier.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314FloorTerminalPayment

namespace CollatzConjecture.Row314FloorSourceJointFrontier
open ThreeHeightSixGateCertificates (value)
open AffineHelperChain (Chain)
open Row314CommonRank (Below Guard parent)
open Row314OwnTwoLift (OwnOne)
open Row314FootRank (Foot)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314NestedSiblingRule (Owner Mark price)
open Row314OwnerFloorDiscount (Floor)
open Row314PrimitiveLeafCriterion (Primitive Unsupported)
open Row314CompFiveGraph (Used)
open Row314CrossedFloorBatchCriterion (weight)
open ThreeLowPairRank (Q)
open private Extra Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

/-- Keep the original physical owner of a primitive occurrence and the proof
that every terminal at that occurrence lifts back to it. -/
def SourceLeaf (extra : ℕ → Prop) (h j v c : ℕ) : Prop :=
  ∃ i d z, Owner extra i d h z ∧ Used i z c ∧ Primitive j v c ∧
    ∀ w, Used j v w → Used i z w

/-- A Floor owner admits every local helper. At any other owner, an
unshielded helper is admitted. All helpers must still be physically smaller. -/
def Local (h j v c : ℕ) : Prop :=
  ∃ C : Chain, ∃ t : ℕ, c=value C.caller t ∧ C.Valid ∧ C.Small ∧
    ∀ g∈C.hops, Used j v (value g.form t) ∧ (Floor (parent h) ∨ ¬Shield (value g.form t))

def Stalled (extra : ℕ → Prop) (c : ℕ) : Prop :=
  (¬Mark extra c ∧ Shield c) ∨
    (Mark extra c ∧ ∃ h j v, SourceLeaf extra h j v c ∧ ¬Local h j v c)

theorem middle_of_not_floor {extra h j v c} (actual : SourceLeaf extra h j v c)
    (off : ¬Floor (parent h)) : Row314StratifiedPrice.Middle (parent h) := by
  obtain ⟨_,_,_,⟨_,res,five,_⟩,_,_,_⟩ := actual
  have keep : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩ | ⟨_,k⟩
    · omega
    · exact k
  exact ((Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep).resolve_left off

theorem implies_prior {extra c} (stuck : Stalled extra c) : Foot c ∨ Unsupported c := by
  rcases stuck with ⟨_,shield⟩ | ⟨_,h,j,v,⟨i,d,z,_,_,primitive,_⟩,noLocal⟩
  · exact Or.inl (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset shield))
  · refine Or.inr ⟨j,v,primitive,?_⟩
    rintro ⟨C,t,eq,valid,small,pairs⟩
    apply noLocal
    refine ⟨C,t,eq,valid,small,?_⟩
    intro g mem
    obtain ⟨off,used⟩ := pairs g mem
    exact ⟨used,Or.inr (fun s => off (Row314RebookedFootprints.shield_foot
      (Row314CarrySixShield.subset s)))⟩

theorem pay {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {c : ℕ} (own : OwnOne c)
    (ok : ¬Stalled extra c) (below : Below (price extra) P c) : Q P c := by
  classical
  by_cases mark : Mark extra c
  · have callerPrice : price extra c=c := Row314CostlyTerminalLift.at_discount mark
    have active := mark
    obtain ⟨_,h,gd,res,five,⟨⟨i,d,z⟩,chosen,used,_⟩,_⟩ := mark
    obtain ⟨j,v,primitive,carry⟩ := Row314PrimitiveLeafCriterion.leaf used
    have source : SourceLeaf extra h j v c := ⟨i,d,z,⟨gd,res,five,chosen⟩,used,primitive,carry⟩
    have localCut : Local h j v c := by
      by_contra no
      exact ok (Or.inr ⟨active,h,j,v,source,no⟩)
    obtain ⟨C,t,rfl,valid,small,cert⟩ := localCut
    apply C.pay inv valid t _ below
    intro g mem
    obtain ⟨branch,eligible⟩ := cert g mem
    have sibling := carry _ branch
    have tagged : Mark extra (value g.form t) := by
      rcases eligible with floor | outside
      · exact Row314OwnerFloorDiscount.floor_mark gd res five floor chosen sibling
      · exact Row314OwnerFloorDiscount.unshielded_mark inc gd res five chosen sibling outside
    have unit : price extra (value g.form t)=value g.form t := Row314CostlyTerminalLift.at_discount tagged
    obtain ⟨pos,smaller,mod⟩ := C.small_values small t g mem
    exact ⟨pos,mod,(unit.trans_lt smaller).trans_eq callerPrice.symm⟩
  · exact Row314OwnerFloorDiscount.unmarked_unshielded inv own (fun s => ok (Or.inl ⟨mark,s⟩)) mark below

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314BatchFloorRay16.Cut (parent h) →
    ¬((parent h)%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r) →
    ¬((parent h)%576=82 ∧ Row314BatchMixedPrice.Covered (parent h)) →
    ¬Row314BatchJointFrontier.Quarter (parent h) → ¬Row314NestedPhysicalFamilies.Whole (parent h) →
    Stalled Extra (parent h) → (¬∃ t, parent h=value Row314FloorTerminalAudit.caller t) →
    Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314PrimitiveJointFrontier.Remaining P ↔ Remaining P := by
  constructor
  · intro old h gd cb paid seed ray scale mixed quarter prior stuck _ below
    exact old h gd cb paid seed ray scale mixed quarter prior (implies_prior stuck) below
  · intro next h gd cb paid seed ray scale mixed quarter prior _ below
    by_cases hit : ∃ t, parent h=value Row314FloorTerminalAudit.caller t
    · obtain ⟨t,eq⟩ := hit
      rw [eq] at below ⊢
      exact Row314FloorTerminalPayment.physical_pay inv t below
    by_cases stuck : Stalled Extra (parent h)
    · exact next h gd cb paid seed ray scale mixed quarter prior stuck hit below
    exact pay (extra:=Extra) (fun _ p => Or.inl p) inv (Row314CostedPointed.only_height_one cb) stuck below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314PrimitiveJointFrontier.open_steps_iff.trans (remaining_iff invariant)

#print axioms implies_prior
#print axioms middle_of_not_floor
#print axioms pay
#print axioms remaining_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314FloorSourceJointFrontier
