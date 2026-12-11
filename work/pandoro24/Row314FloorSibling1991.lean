import Collatz.Community.Ledger.Row314BatchSiblingCircuits

/-! # Two selected node1991 Floor siblings paid at their original Batch callers

Task by @kolpakovalexander. The callers are the primitive gates 8 and 10 of node 1991 of
`Row314CompFiveGraph`; each is paid by a single-hop affine chain through the next primitive
gate of the same node (clocks 39/40 and 45/39). At a Floor owner the stock price is `1`, so
the stock weight of the parent is at most the parent itself, and every sibling above the
parent is Discounted (weight equal to its value) under the unchanged `Row314BatchPointed.weight`. -/

namespace CollatzConjecture.Row314FloorSibling1991

open AffineHelperChain (Chain Hop)
open ThreeHeightSixGateCertificates (Form value)
open Row314BatchPointed (Residual Discounted weight)
open Row314CommonRank (parent Below Guard)
open Row314OwnTwoLift (OwnOne)
open ThreeLowPairRank (Q)
open ThreeRow224Closed (scale)
open Row314EnvelopePaths (Claim)
open Row314CompFiveLocate (pick)
open Row314BatchSiblingCircuits (stock Listed)
open private oneLower lower listed_used from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

/-- At a selected Floor owner the stock price is one. -/
theorem floorUpper {h : ℕ} (gd : Guard h) (res : Residual h) (five : h%8=7)
    (floor : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (82+288*h)) :
    stock (parent h) ≤ parent h := by
  have keep : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨one,_⟩ | ⟨_,k⟩
    · omega
    · exact k
  have phase : parent h % 2304=2098 := by unfold parent; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (parent h) := by
    have ns := res.2.1
    unfold Row314OwnThreeFourFive.Raised parent
    omega
  change ThreeRow314Price.weight scale _ _ _ ≤ _
  rw [ThreeRow314Price.at_open314 (live_of_guard gd) (by omega),
    Row314TwoFamilyPrice.off_six _ (by omega),Row314FlexiblePrice.at_not_one _ (by omega),
    Row314StratifiedPrice.at_floor _ phase nr keep floor]
  simp

theorem floor_unit {h d : ℕ} (gd : Guard h) (res : Residual h) (five : h%8=7)
    (floor : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (82+288*h))
    (own : OwnOne d) (used : Row314CostedPointed.terminal h d)
    (large : parent h ≤ d) : weight d = d := by
  classical
  have expensive : stock (parent h) ≤ stock d := calc
    _ ≤ parent h := floorUpper gd res five floor
    _ ≤ d := large
    _ ≤ 2^30*d := Nat.le_mul_of_pos_left d (by decide)
    _ ≤ _ := oneLower d own.1
  have discount : Discounted d := ⟨own,h,gd,res,five,used,expensive⟩
  exact Row314CostlyTerminalLift.at_discount discount

def FloorBounds (d : Claim) (f : Form) : Prop :=
  OwnOne f.constant ∧ f.slope%147456=0 ∧
  d.form.constant ≤ f.constant ∧ d.form.slope ≤ f.slope ∧
  f.constant ≤ d.fee*d.form.constant ∧ f.slope ≤ d.fee*d.form.slope
instance (d : Claim) (f : Form) : Decidable (FloorBounds d f) := by
  unfold FloorBounds; infer_instance

def FloorCertified (C : Chain) (i : ℕ) (d : Claim) : Prop :=
  C.Valid ∧ C.Small ∧ C.caller.constant%576=82 ∧ C.caller.slope%576=0 ∧
  C.hops.all (fun g => Listed i g.form && decide (FloorBounds d g.form)) = true
instance (C : Chain) (i : ℕ) (d : Claim) : Decidable (FloorCertified C i d) := by
  unfold FloorCertified; infer_instance

/-- Each sibling comparison is charged at the actual selected Floor owner. -/
theorem floor_pay {C : Chain} {i : ℕ} {d : Claim} (cert : FloorCertified C i d)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {h z : ℕ}
    (gd : Guard h) (res : Residual h) (five : h%8=7) (sel : pick (h/8)=some ⟨i,d,z⟩)
    (floor : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (82+288*h))
    (below : Below weight P (value C.caller z)) : Q P (value C.caller z) := by
  obtain ⟨valid,small,base,step,all⟩ := cert
  obtain ⟨contact,selected,_,address,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [sel] at selected
  cases Option.some.inj selected
  have physical : value d.form z=parent h := address.trans (by unfold parent; omega)
  have one : value C.caller z%576=82 := by
    unfold value
    simp [Nat.add_mod,Nat.mul_mod,base,step]
  apply C.pay inv valid z _ below
  intro g mem
  obtain ⟨pos,lt,mod⟩ := C.small_values small z g mem
  obtain ⟨listed,good⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all g mem)
  obtain ⟨own,flat,ca,sa,cc,sc⟩ : FloorBounds d g.form := of_decide_eq_true good
  have phase : value g.form z%147456=g.form.constant%147456 := by
    unfold value; simp [Nat.add_mod,Nat.mul_mod,flat]
  have safe : OwnOne (value g.form z) := by
    obtain ⟨r,p⟩ := own
    constructor <;> omega
  have smallCost : value g.form z ≤ d.fee*parent h := by
    rw [←physical]; unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add cc (Nat.mul_le_mul_right z sc)
  have large : parent h ≤ value g.form z := by
    rw [←physical]; unfold value
    exact Nat.add_le_add ca (Nat.mul_le_mul_right z sa)
  refine ⟨pos,mod,?_⟩
  rw [floor_unit gd res five floor safe ⟨⟨i,d,z⟩,sel,listed_used listed z,smallCost⟩ large]
  exact lt.trans_le (lower one)

#print axioms floor_pay

def owner1991 : Claim := ⟨⟨326962,746496⟩,733008237255⟩

def circuit8 : Chain :=
  ⟨⟨19504057363858,44530220924928⟩,39,[⟨⟨4334234969746,9895604649984⟩,false,40,40⟩],39⟩
theorem certified8 : FloorCertified circuit8 1991 owner1991 := by decide +kernel

def circuit10 : Chain :=
  ⟨⟨416086557111442,949978046398464⟩,45,[⟨⟨6501352454866,14843406974976⟩,false,39,39⟩],45⟩
theorem certified10 : FloorCertified circuit10 1991 owner1991 := by decide +kernel

theorem gate8_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h z : ℕ)
    (gd : Row314CommonRank.Guard h) (res : Row314BatchPointed.Residual h) (five : h%8=7)
    (selected : Row314CompFiveLocate.pick (h/8)=some ⟨1991,⟨⟨326962,746496⟩,733008237255⟩,z⟩)
    (floor : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (82+288*h))
    (below : Row314CommonRank.Below Row314BatchPointed.weight P (19504057363858+44530220924928*z)) :
    ThreeLowPairRank.Q P (19504057363858+44530220924928*z) :=
  floor_pay certified8 inv gd res five selected floor below

theorem gate10_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h z : ℕ)
    (gd : Row314CommonRank.Guard h) (res : Row314BatchPointed.Residual h) (five : h%8=7)
    (selected : Row314CompFiveLocate.pick (h/8)=some ⟨1991,⟨⟨326962,746496⟩,733008237255⟩,z⟩)
    (floor : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (82+288*h))
    (below : Row314CommonRank.Below Row314BatchPointed.weight P (416086557111442+949978046398464*z)) :
    ThreeLowPairRank.Q P (416086557111442+949978046398464*z) :=
  floor_pay certified10 inv gd res five selected floor below

#print axioms certified8
#print axioms certified10
#print axioms gate8_paid
#print axioms gate10_paid

end CollatzConjecture.Row314FloorSibling1991
