import Collatz.Community.Ledger.Row314PrimitiveJointFrontier

namespace CollatzConjecture.Row314OwnerFloorDiscount
open ThreeHeightSixGateCertificates (value)
open Row314CommonRank (Guard Below parent)
open Row314NestedSiblingRule (Base Mark price)
open Row314FootRank (Foot)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OwnTwoLift (OwnOne)
open Row314BatchSiblingCircuits (stock)
open Row314EnvelopePaths (Claim)
open Row314CompFiveGraph (Used)
open Row314GradedTerminalAudit (bounds_safe)
open ThreeLowPairRank (Q)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private live_of_guard ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private extended_purchases from Collatz.Community.Ledger.Row314BatchPointed
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

abbrev Floor := Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors

/-- A Floor owner can discount every single one of its recursive terminals,
including terminals on the old Shield. -/
theorem floor_mark {extra : ℕ → Prop} {h i z c : ℕ} {d : Claim}
    (gd : Guard h) (res : Base extra h) (five : h%8=7) (floor : Floor (parent h))
    (chosen : Row314CompFiveLocate.pick (h/8)=some ⟨i,d,z⟩) (used : Used i z c) : Mark extra c := by
  obtain ⟨_,selected,hdr,addr,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  obtain ⟨own,budget,size⟩ := Row314ActualTerminalBounds.bounds bounds_safe used hdr
  have phys : value d.form z=parent h := addr.trans (by unfold parent; omega)
  rw [phys] at budget size
  have phase : parent h%2304=2098 := by unfold parent; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (parent h) := by
    have ns := res.2.1
    unfold Row314OwnThreeFourFive.Raised parent
    omega
  have unit : stock (parent h)=parent h := stock_floor phase nr floor
  have high := oneLower c own.1
  refine ⟨own,h,gd,res,five,⟨⟨i,d,z⟩,chosen,used,budget⟩,?_⟩
  change stock (parent h) ≤ stock c
  rw [unit]
  omega

theorem unshielded_stock {c : ℕ} (own : OwnOne c) (off : ¬Shield c) : 2^128*c ≤ stock c := by
  obtain ⟨h,addr,gd⟩ := ownOne_admissible c own
  have live : ThreeRow224Price.Live c := by rw [addr]; exact live_of_guard gd
  have row := own.1
  change _ ≤ ThreeRow314Price.weight ThreeRow224Closed.scale _ _ c
  rw [ThreeRow314Price.at_open314 live (by omega),Row314TwoFamilyPrice.off_six _ (by omega),
    Row314FlexiblePrice.at_grade _ row off]
  have grade := Row314OwnOneFullGradeTable.positive (Row314FootRank.idx c)
  exact Nat.mul_le_mul_right c (Row314FootRank.factor_mono (a:=1) grade)

theorem unshielded_mark {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    {h i z c : ℕ} {d : Claim} (gd : Guard h) (res : Base extra h) (five : h%8=7)
    (chosen : Row314CompFiveLocate.pick (h/8)=some ⟨i,d,z⟩) (used : Used i z c)
    (off : ¬Shield c) : Mark extra c := by
  obtain ⟨_,selected,hdr,addr,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  obtain ⟨own,budget,size⟩ := Row314ActualTerminalBounds.bounds bounds_safe used hdr
  have phys : value d.form z=parent h := addr.trans (by unfold parent; omega)
  rw [phys] at budget size
  have old : Row314BatchPointed.Residual h :=
    ⟨res.1,res.2.1,res.2.2.1,res.2.2.2.1,fun p => res.2.2.2.2 (inc h p)⟩
  have upper := Row314BatchSiblingCircuits.fiveUpper gd old five
  have lower := unshielded_stock own off
  refine ⟨own,h,gd,res,five,⟨⟨i,d,z⟩,chosen,used,budget⟩,?_⟩
  change stock (parent h) ≤ stock c
  omega

theorem unmarked_unshielded {extra P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {c : ℕ} (own : OwnOne c) (off : ¬Shield c) (keep : ¬Mark extra c)
    (below : Below (price extra) P c) : Q P c := by
  classical
  have old : Below stock P c := Row314OwnTwoLift.subset_old_below
    Row314CostlyTerminalLift.admissible (Nat.succ_pos _) (fun _ _ => positive _) keep below
  obtain ⟨h,rfl,guard⟩ := ownOne_admissible c own
  have row : (82+288*h)%576=82 := own.1
  exact (extended_purchases inv).one h (by omega) off (live_of_guard guard) old

#print axioms floor_mark
#print axioms unshielded_stock
#print axioms unshielded_mark
#print axioms unmarked_unshielded
end CollatzConjecture.Row314OwnerFloorDiscount
