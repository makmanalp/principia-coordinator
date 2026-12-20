import Collatz.Community.Ledger.Row314Owner2815Labels
import Collatz.Community.Ledger.Row314OneTripleLocalPayment
import Collatz.Community.Ledger.Row314TransferLaneShield

/-!
# Owner-2815 terminal lane: the unmarked half at the actual rank `price extra`

For the owner-2815 terminal `terminal u = 362313774226 + 1391569403904 * u`
(`Row314Owner2815Labels`, n-95b4cc65d9, n-f5a6572e92):

* `terminal_not_shield`: no point of the lane lies in the current
  `Row314TwoFamilyIndependentFootprints.Shield`. The lane misses every gate of all 787
  `Row314FootRank.CompanionBook` catalogues by gcd, so it is outside `Foot ⊇ Shield`.
* `unmarked`: at every unmarked point of the lane, the actual `price extra` Below hypothesis
  gives `Q` (via `Row314OwnerFloorDiscount.unmarked_unshielded`; `OwnOne` holds on the lane).
* `classPaid_of_marked`: hence `ClassPaid (price extra) a d` for any dyadic class of the lane
  reduces to its marked points. This applies to every one of the 62 labels of
  n-95b4cc65d9 / n-b17e2b58fe, including the Keep-absent children; `classPaid_of_unmarked`
  pays a class with no marked point outright.
* `local_child`: a Local child (a Valid/Small receipt chain) pays its class at `price extra`
  once its helpers are off Shield and, at marked points, an actual SourceLeaf triple uses all
  helpers (`MarkedSource`). The helper line `128968133266 + 495338913792 u` also misses
  `Foot`, so for the ten Local receipts whose helpers all lie on it the off-Shield condition is
  proved here and only `MarkedSource` remains.
-/

namespace CollatzConjecture.Row314Owner2815Unmarked
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314Owner2815Labels (terminal ClassPaid terminal_eq)
open Row314FootRank (Foot CompanionBook)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314NestedSiblingRule (Mark price)
open Row314FloorSourceJointFrontier (SourceLeaf Local)
open AffineHelperChain (Chain)

private def avoids (m r : ℕ) (gs : List Gate) : Bool := gs.all fun g =>
  decide (r % Nat.gcd m g.form.slope ≠ g.form.constant % Nat.gcd m g.form.slope)

/-- A residue class `b ≡ r (mod m)` that misses every CompanionBook gate is outside `Foot`. -/
theorem not_foot_of {m r : ℕ} (ok : ∀ gs, CompanionBook gs → avoids m r gs = true)
    {b : ℕ} (phase : b % m = r) : ¬Foot b := by
  rintro ⟨gs,known,g,mem,hit⟩
  have apart := of_decide_eq_true (List.all_eq_true.mp (ok gs known) g mem)
  have eq₁ : b % Nat.gcd m g.form.slope = r % Nat.gcd m g.form.slope := by
    have e := congrArg (fun x => x % Nat.gcd m g.form.slope) phase
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _)] at e
    exact e
  have eq₂ : b % Nat.gcd m g.form.slope = g.form.constant % Nat.gcd m g.form.slope := by
    have e := congrArg (fun x => x % Nat.gcd m g.form.slope) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _),
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)] at e
    exact e
  exact apart (eq₁.symm.trans eq₂)

/-- Every point of a form on the class `r mod m` is outside Shield, if that class misses Foot. -/
theorem off_of_line {m r : ℕ} (ok : ∀ gs, CompanionBook gs → avoids m r gs = true)
    {f : Form} (hc : f.constant % m = r) (hs : f.slope % m = 0) (z : ℕ) :
    ¬Shield (value f z) := by
  intro held
  refine not_foot_of ok ?_ (Row314RebookedFootprints.shield_foot
    (Row314TwoFamilyIndependentFootprints.previous_shield held))
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hs
  show (f.constant + f.slope * z) % m = r
  rw [hk, mul_assoc, Nat.add_mul_mod_self_left, hc]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem lane_checks {gs : List Gate} (known : CompanionBook gs) :
    avoids 1391569403904 362313774226 gs = true := by
  cases known <;> decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem lineB_checks {gs : List Gate} (known : CompanionBook gs) :
    avoids 495338913792 128968133266 gs = true := by
  cases known <;> decide +kernel

/-- The owner-2815 terminal lane is outside the current Shield. -/
theorem terminal_not_shield (u : ℕ) : ¬Shield (terminal u) :=
  off_of_line (f := ⟨362313774226,1391569403904⟩) (fun _ k => lane_checks k)
    (by decide) (by decide) u

/-- The helper line `128968133266 + 495338913792 u` is outside the current Shield. -/
theorem lineB_not_shield {f : Form} (hc : f.constant % 495338913792 = 128968133266)
    (hs : f.slope % 495338913792 = 0) (z : ℕ) : ¬Shield (value f z) :=
  off_of_line (fun _ k => lineB_checks k) hc hs z

theorem own (u : ℕ) : Row314OwnTwoLift.OwnOne (terminal u) := by
  refine ⟨?_,?_⟩ <;> unfold terminal <;> omega

/-- The unmarked half of the row-314 comparison on the whole owner-2815 lane, at the actual
rank `price extra`. -/
theorem unmarked {extra P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ)
    (keep : ¬Mark extra (terminal u))
    (below : Row314CommonRank.Below (price extra) P (terminal u)) :
    ThreeLowPairRank.Q P (terminal u) :=
  Row314OwnerFloorDiscount.unmarked_unshielded inv (own u) (terminal_not_shield u) keep below

/-- Any dyadic class of the lane is paid at `price extra` once its marked points are. -/
theorem classPaid_of_marked {extra : ℕ → Prop} {a d : ℕ}
    (marked : ∀ z (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
      Mark extra (terminal (a + 2 ^ d * z)) →
      Row314CommonRank.Below (price extra) P (terminal (a + 2 ^ d * z)) →
      ThreeLowPairRank.Q P (terminal (a + 2 ^ d * z))) :
    ClassPaid (price extra) a d := by
  classical
  intro z P inv below
  by_cases m : Mark extra (terminal (a + 2 ^ d * z))
  · exact marked z P inv m below
  · exact unmarked inv _ m below

/-- A class of the lane with no marked point (for example a Keep-absent child, where no owner
has a `Base`) is paid at `price extra`. -/
theorem classPaid_of_unmarked {extra : ℕ → Prop} {a d : ℕ}
    (keep : ∀ z, ¬Mark extra (terminal (a + 2 ^ d * z))) : ClassPaid (price extra) a d :=
  classPaid_of_marked fun z _ _ m _ => absurd m (keep z)

/-- At every marked point of the class, some actual SourceLeaf triple uses all helpers of `C`
(n-f5a6572e92: the triple is node 2815 at parameter `2+9u`). -/
def MarkedSource (extra : ℕ → Prop) (C : Chain) (a d : ℕ) : Prop :=
  ∀ z, Mark extra (terminal (a + 2 ^ d * z)) →
    ∃ h j v, SourceLeaf extra h j v (terminal (a + 2 ^ d * z)) ∧
      ∀ g ∈ C.hops, Row314CompFiveGraph.Used j v (value g.form z)

/-- A Local child pays its class at `price extra`: unmarked points by `unmarked`, marked
points by `Row314OneTripleLocalPayment.pay_of_local` with the receipt chain as Local witness. -/
theorem local_child {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    {a d : ℕ} (C : Chain) (valid : C.Valid) (small : C.Small)
    (hc : C.caller.constant = 362313774226 + 1391569403904 * a)
    (hs : C.caller.slope = 1391569403904 * 2 ^ d)
    (off : ∀ z, ∀ g ∈ C.hops, ¬Shield (value g.form z))
    (source : MarkedSource extra C a d) : ClassPaid (price extra) a d := by
  apply classPaid_of_marked
  intro z P inv mark below
  obtain ⟨h,j,v,leaf,used⟩ := source z mark
  have cut : Local h j v (terminal (a + 2 ^ d * z)) :=
    ⟨C,z,terminal_eq hc hs z,valid,small,fun g mem => ⟨used g mem,Or.inr (off z g mem)⟩⟩
  exact Row314OneTripleLocalPayment.pay_of_local inc inv mark leaf cut below

/-- Helpers all on the line `128968133266 + 495338913792 u` are off Shield. -/
theorem hops_off_B {C : Chain}
    (ok : C.hops.all (fun g => decide (g.form.constant % 495338913792 = 128968133266 ∧
      g.form.slope % 495338913792 = 0)) = true) :
    ∀ z, ∀ g ∈ C.hops, ¬Shield (value g.form z) := by
  intro z g mem
  obtain ⟨hc,hs⟩ := of_decide_eq_true (List.all_eq_true.mp ok g mem)
  exact lineB_not_shield hc hs z

/-! ## The ten Local receipts whose helpers lie on the line `128968133266 + 495338913792 u` -/

theorem d22_local_2152884 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (source : MarkedSource extra Row314RefinedLocalDepth22.case_2815_0 2152884 22) :
    ClassPaid (price extra) 2152884 22 :=
  local_child inc _ Row314RefinedLocalDepth22.case_2815_0_valid
    Row314RefinedLocalDepth22.case_2815_0_small (by decide +kernel) (by decide +kernel)
    (hops_off_B (by decide +kernel)) source

theorem d22_local_2162100 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (source : MarkedSource extra Row314RefinedLocalDepth22.case_2815_1 2162100 22) :
    ClassPaid (price extra) 2162100 22 :=
  local_child inc _ Row314RefinedLocalDepth22.case_2815_1_valid
    Row314RefinedLocalDepth22.case_2815_1_small (by decide +kernel) (by decide +kernel)
    (hops_off_B (by decide +kernel)) source

theorem d22_local_73652 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (source : MarkedSource extra Row314RefinedLocalDepth22.case_2815_2 73652 22) :
    ClassPaid (price extra) 73652 22 :=
  local_child inc _ Row314RefinedLocalDepth22.case_2815_2_valid
    Row314RefinedLocalDepth22.case_2815_2_small (by decide +kernel) (by decide +kernel)
    (hops_off_B (by decide +kernel)) source

theorem d22_local_3424820 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (source : MarkedSource extra Row314RefinedLocalDepth22.case_2815_4 3424820 22) :
    ClassPaid (price extra) 3424820 22 :=
  local_child inc _ Row314RefinedLocalDepth22.case_2815_4_valid
    Row314RefinedLocalDepth22.case_2815_4_small (by decide +kernel) (by decide +kernel)
    (hops_off_B (by decide +kernel)) source

theorem d22_local_2424756 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (source : MarkedSource extra Row314RefinedLocalDepth22.case_2815_5 2424756 22) :
    ClassPaid (price extra) 2424756 22 :=
  local_child inc _ Row314RefinedLocalDepth22.case_2815_5_valid
    Row314RefinedLocalDepth22.case_2815_5_small (by decide +kernel) (by decide +kernel)
    (hops_off_B (by decide +kernel)) source

theorem d22_local_1637812 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (source : MarkedSource extra Row314RefinedLocalDepth22.case_2815_13 1637812 22) :
    ClassPaid (price extra) 1637812 22 :=
  local_child inc _ Row314RefinedLocalDepth22.case_2815_13_valid
    Row314RefinedLocalDepth22.case_2815_13_small (by decide +kernel) (by decide +kernel)
    (hops_off_B (by decide +kernel)) source

theorem ad_local_3245748 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (source : MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_0 3245748 23) :
    ClassPaid (price extra) 3245748 23 :=
  local_child inc _ Row314AdaptiveLocalReceipts.case_2815_0_valid
    Row314AdaptiveLocalReceipts.case_2815_0_small (by decide +kernel) (by decide +kernel)
    (hops_off_B (by decide +kernel)) source

theorem ad_local_3731380 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (source : MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_18 3731380 23) :
    ClassPaid (price extra) 3731380 23 :=
  local_child inc _ Row314AdaptiveLocalReceipts.case_2815_18_valid
    Row314AdaptiveLocalReceipts.case_2815_18_small (by decide +kernel) (by decide +kernel)
    (hops_off_B (by decide +kernel)) source

theorem ad_local_30234164 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (source : MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_23 30234164 25) :
    ClassPaid (price extra) 30234164 25 :=
  local_child inc _ Row314AdaptiveLocalReceipts.case_2815_23_valid
    Row314AdaptiveLocalReceipts.case_2815_23_small (by decide +kernel) (by decide +kernel)
    (hops_off_B (by decide +kernel)) source

theorem ad_local_6282932 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (source : MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_33 6282932 23) :
    ClassPaid (price extra) 6282932 23 :=
  local_child inc _ Row314AdaptiveLocalReceipts.case_2815_33_valid
    Row314AdaptiveLocalReceipts.case_2815_33_small (by decide +kernel) (by decide +kernel)
    (hops_off_B (by decide +kernel)) source

#print axioms terminal_not_shield
#print axioms unmarked
#print axioms classPaid_of_marked
#print axioms local_child
#print axioms d22_local_73652

end CollatzConjecture.Row314Owner2815Unmarked
