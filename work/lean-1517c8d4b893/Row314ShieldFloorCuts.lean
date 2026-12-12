import Collatz.Community.Ledger.Row314D22AtCaller
import Collatz.Community.Ledger.Row314B729CrossedClass23AtMiddle
import Collatz.Community.Ledger.Row314MiddleThreeFloorCuts
import Collatz.Community.Ledger.Row314MiddleCombinedCuts2
import Collatz.Community.Ledger.Row314GradedTransport
import Collatz.Community.Ledger.Row314ShieldFloor
import Collatz.Community.Ledger.Row314MiddleMeetings

/-!
# Exact transport from the Middle rank to the Shield-conditioned Floor

The old middle-to-high multiplier no longer describes all raised points
relative to the independent tariff. Compare to Middle itself instead.
Only removed callers change weight, from their physical value to that
value times the high charge. The order lemma below checks a proposed
purchase at the actual buyer. It suffices to reprice removed helpers.

This adapts Row314MiddleTransport and @svenullrich's Row314MiddleMeetings
using the promotion audit of @kelvinleung and @mali's successor.
-/
namespace CollatzConjecture.Row314ShieldFloor

open Row314Floor127PromotionAudit (caller buyer Retained caller_chart old_weight caller_residues)
open Row314MiddleFootprints (Allowed)
open Row314TariffBottom (parent)
open Row314StratifiedPrice (highCharge)
open Row314CommonRank (Paid)
open private live from Collatz.Community.Ledger.Row314Floor127PromotionAudit
set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

noncomputable abbrev prior := Row314MiddleFootprints.weight

def Removed (c : ℕ) : Prop := Row314MiddleFootprints.Kept c ∧ ¬Kept' c

theorem removed_prices {c : ℕ} (removed : Removed c) (L : ℕ) :
    36658 ≤ c ∧ prior L c = c ∧ joint L c = highCharge*c := by
  obtain ⟨t,rfl,foot,miss⟩ := kept_removed_iff.mp removed
  have promoted : Promoted' Allowed (caller t) :=
    (Row314Floor127PromotionAudit.promoted_iff foot).mpr miss
  refine ⟨by rw [caller_chart]; omega,old_weight foot L,?_⟩
  change ThreeRow314Price.weight L (price' Allowed)
    (Row314TariffBottom.ceiling Row314FootRank.high) (caller t) = _
  rw [ThreeRow314Price.at_open314 (live t) (caller_residues t).1,on promoted]

theorem unchanged {c : ℕ} (same : ¬Removed c) (L : ℕ) : joint L c = prior L c := by
  by_cases old : Row314MiddleFootprints.Promoted c
  · have eq : price' Allowed c = Row314MiddleRaise.price Allowed c :=
      (on (promotion_preserved old)).trans (Row314MiddleRaise.on old).symm
    by_cases active : ThreeRow224Price.Live c ∧ c%288=82
    · simp only [joint,weight',prior,Row314MiddleFootprints.weight,Row314MiddleRaise.weight,
        Row314TariffBottom.weight,ThreeRow314Price.at_open314 active.1 active.2,eq]
    simp only [joint,weight',prior,Row314MiddleFootprints.weight,Row314MiddleRaise.weight,
      Row314TariffBottom.weight,ThreeRow314Price.at_protected active]
  have no : ¬Promoted' Allowed c := fun promoted =>
    same ⟨⟨promoted.2.2.1,old⟩,fun k => k.2 promoted⟩
  exact (weight_eq no L).trans (Row314MiddleRaise.weight_eq old L).symm

theorem joint_mono (L c : ℕ) : prior L c ≤ joint L c := by
  by_cases hit : Removed c
  · obtain ⟨_,a,b⟩ := removed_prices hit L
    rw [a,b]
    exact Nat.le_mul_of_pos_left _ (by decide)
  exact (unchanged hit L).ge

theorem changed_iff (L c : ℕ) : prior L c < joint L c ↔ Removed c := by
  constructor
  · intro lt
    by_contra same
    exact (Nat.ne_of_lt lt) (unchanged same L).symm
  · intro hit
    obtain ⟨min,a,b⟩ := removed_prices hit L
    rw [a,b]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
      (by decide : 1 < highCharge) (by omega : 0 < c)

/-- At each particular old edge, only a removed helper can incur an extra
cost. Test the actual new buyer weight, including a raise of the buyer. -/
theorem edge_iff {L c B : ℕ} (old : prior L c < prior L B) :
    joint L c < joint L B ↔ (Removed c → highCharge*c < joint L B) := by
  constructor
  · intro lt hit
    rwa [←(removed_prices hit L).2.2]
  · intro check
    by_cases hit : Removed c
    · rw [(removed_prices hit L).2.2]
      exact check hit
    rw [unchanged hit]
    exact old.trans_le (joint_mono L B)

theorem paid_of_repricing {L h : ℕ}
    (check : ∀ c, Removed c → c < prior L (parent h) → highCharge*c < joint L (parent h))
    (certificate : Paid (prior L) h) : Paid (joint L) h := by
  apply Row314GradedTransport.paid_of_order _ certificate
  intro c cheaper
  apply (edge_iff cheaper).mpr
  intro hit
  rw [(removed_prices hit L).2.1] at cheaper
  exact check c hit cheaper

theorem paid_at_raised {L h : ℕ} (raised : prior L (parent h) < joint L (parent h))
    (certificate : Paid (prior L) h) : Paid (joint L) h := by
  obtain ⟨_,a,b⟩ := removed_prices ((changed_iff L _).mp raised) L
  apply paid_of_repricing _ certificate
  intro c _ smaller
  rw [a] at smaller
  rw [b]
  exact Nat.mul_lt_mul_of_pos_left smaller (by decide)

theorem paid_below_first {L h : ℕ} (small : prior L (parent h) ≤ 36658)
    (certificate : Paid (prior L) h) : Paid (joint L) h := by
  apply paid_of_repricing _ certificate
  intro c hit cheaper
  have lower := (removed_prices hit L).1
  omega



/-- The protected own-three point two indices below a 127 helper already
had more weight than that helper can acquire in the successor rank. -/
theorem protected_predecessor (t L : ℕ) :
    ∃ d, ThreeRow224Price.Live d ∧ d%288=82 ∧ d < caller t ∧
      highCharge * caller t ≤ prior L d := by
  let f : ThreeHeightSixGateCertificates.Form := ⟨36082,82944⟩
  let d := ThreeHeightSixGateCertificates.value f t
  have eq : d = 36082 + 82944*t := rfl
  have row : d%288=82 := by omega
  have safe : ThreeHeightSixGateCertificates.Safe f := by decide +kernel
  have ld : ThreeRow224Price.Live d :=
    ThreeRow224Price.live_of_cheap (ThreeHeightSixGateCertificates.safe_at safe t).1 (Or.inr row)
  have raised : Row314OwnThreeFourFive.Raised d := Or.inl (by omega)
  have chart := caller_chart t
  refine ⟨d,ld,row,by omega,?_⟩
  change _ ≤ ThreeRow314Price.weight L (Row314MiddleRaise.price Allowed)
    (Row314TariffBottom.ceiling Row314FootRank.high) d
  rw [ThreeRow314Price.at_open314 ld row,(Row314MiddleRaise.protected_tariff Allowed).fixed d raised]
  have pos : 0 < Row314CompSixRank.price d := by
    unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
    split_ifs <;> decide
  calc
    _ ≤ highCharge * (2*d) := Nat.mul_le_mul_left _ (by omega)
    _ = highCharge * 2 * d := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right d ((by decide : highCharge*2 ≤ Row314FootRank.high).trans
        (Nat.le_mul_of_pos_right _ pos))

/-- For an all-smaller-path certificate, comparisons at the old rank
already include the protected predecessor. No new hypothesis is needed. -/
theorem smaller_order {L b : ℕ}
    (order : ∀ c, ThreeRow224Price.Live c → c%288=82 → c<b → prior L c < prior L b) :
    ∀ c, ThreeRow224Price.Live c → c%288=82 → c<b → joint L c < joint L b := by
  intro c lc row small
  apply lt_of_lt_of_le _ (joint_mono L b)
  by_cases hit : Removed c
  · rw [(removed_prices hit L).2.2]
    obtain ⟨t,rfl,_,_⟩ := kept_removed_iff.mp hit
    obtain ⟨d,ld,rd,lt,cap⟩ := protected_predecessor t L
    exact cap.trans_lt (order d ld rd (lt.trans small))
  rw [unchanged hit]
  exact order c lc row small

open Row314SmallerTransfers (Meets)
open Row314SeedContraction (Loop transport_arm)

private theorem meet_invariant (b x : ℕ) : Meets x b ↔ Meets (shortcutStep x) b := by
  constructor
  · rintro ⟨i,j,eq⟩
    refine ⟨i,j+1,?_⟩
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
      Function.iterate_succ_apply', eq]
  · rintro ⟨i,j,eq⟩
    exact ⟨i+1,j,by rw [Function.iterate_succ_apply]; exact eq⟩

private theorem loop_meets {j k o b : ℕ} (loop : Loop j k o b) (u : ℕ) :
    Meets (b+2^(j+k)*u) (b+2^j*(3^o*u)) :=
  (transport_arm (P:=fun x => Meets x (b+2^j*(3^o*u)))
    (meet_invariant _) loop u).mpr ⟨0,0,rfl⟩

/-- A contraction provides actual same-orientation contacts at its helper. -/
theorem contraction_contacts {W : ℕ → ℕ} {h : ℕ}
    (hit : Row314SeedContraction.Contracted W h) :
    ∃ c, 0<c ∧ c%9=1 ∧ W c < W (parent h) ∧
      Meets (parent h) c ∧ Meets (9*parent h-1) (9*c-1) := by
  obtain ⟨a,j,k,o,t,rfl,lo,hi,price⟩ := hit
  refine ⟨parent (a+2^j*(3^o*t)), by unfold parent; omega, by unfold parent; omega, price, ?_, ?_⟩
  · have left := loop_meets lo (288*t)
    rw [show Row314SeedContraction.parent a+2^(j+k)*(288*t)=parent (a+2^(j+k)*t) by
          unfold Row314SeedContraction.parent parent; ring,
        show Row314SeedContraction.parent a+2^j*(3^o*(288*t))=parent (a+2^j*(3^o*t)) by
          unfold Row314SeedContraction.parent parent; ring] at left
    exact left
  · have right := loop_meets hi (9*(288*t))
    have aux (n : ℕ) : 9*Row314SeedContraction.parent a-1+9*(288*n)=9*parent (a+n)-1 := by
      unfold Row314SeedContraction.parent parent
      omega
    rw [show 2^(j+k)*(9*(288*t))=9*(288*(2^(j+k)*t)) by ring, aux,
        show 2^j*(3^o*(9*(288*t)))=9*(288*(2^j*(3^o*t))) by ring, aux] at right
    exact right

/-- Exact fallback for a prior payment when the new rank cannot pay it.
The two arm meetings are required at the same removed helper. -/
def AtRisk (L h : ℕ) : Prop :=
  ∃ t, Row314FootRank.Foot (buyer t) ∧ ¬Retained t ∧
    caller t < prior L (parent h) ∧ joint L (parent h) ≤ highCharge*caller t ∧
    Meets (parent h) (caller t) ∧ Meets (9*parent h-1) (9*caller t-1)

theorem risk_iff_prior {L h : ℕ} (lost : ¬Paid (joint L) h) :
    AtRisk L h ↔ Paid (prior L) h := by
  constructor
  · rintro ⟨t,foot,miss,small,_,lo,hi⟩
    have chart := caller_chart t
    exact Or.inr (Or.inr (Or.inl ⟨caller t, by omega, by omega, by
      rw [show prior L (caller t) = caller t from old_weight foot L]; exact small,lo,hi⟩))
  intro was
  have edge : ∃ c, 0<c ∧ c%9=1 ∧ prior L c < prior L (parent h) ∧
      Meets (parent h) c ∧ Meets (9*parent h-1) (9*c-1) := by
    rcases was with m|contract|single|⟨path,order⟩
    · exact (lost (Or.inl m)).elim
    · exact contraction_contacts contract
    · exact single
    · exact (lost (Or.inr (Or.inr (Or.inr ⟨path,smaller_order order⟩)))).elim
  obtain ⟨c,cp,cr,lt,lo,hi⟩ := edge
  have bad : ¬joint L c < joint L (parent h) := fun cheaper =>
    lost (Or.inr (Or.inr (Or.inl ⟨c,cp,cr,cheaper,lo,hi⟩)))
  have removed : Removed c := by
    by_contra same
    exact bad ((edge_iff lt).mpr (fun hit => (same hit).elim))
  have prices := removed_prices removed L
  rw [prices.2.1] at lt
  rw [prices.2.2] at bad
  obtain ⟨t,rfl,foot,missing⟩ := kept_removed_iff.mp removed
  exact ⟨t,foot,missing,lt,Nat.le_of_not_gt bad,lo,hi⟩

#print axioms protected_predecessor
#print axioms smaller_order
#print axioms contraction_contacts
#print axioms risk_iff_prior


/-- With the original guards, a direct merger is only needed on the old
unpaid callers or where a newly raised helper can actually lose eligibility. -/
def Retest (L h : ℕ) : Prop :=
  ¬Paid (prior L) h ∨ AtRisk L h

theorem open_steps_iff_retest {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ h, Explicit' h → ¬Paid (joint L) h → Retest L h →
        LinkReachWall.Meets (parent h) (9*parent h-1) := by
  apply (open_steps_iff_remaining' big).trans
  constructor
  · intro rest h _ _ _
    have all := (collatz_iff_remaining' big).mpr rest
    exact TriplingRankWall.meets_of_collatz all _ (by unfold parent; omega)
  intro test h tight sp six unpaid extra _
  have retest : Retest L h := by
    by_cases old : Paid (prior L) h
    · exact Or.inr ((risk_iff_prior unpaid).mpr old)
    exact Or.inl old
  exact TriplingRankWall.meets_label OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
    (test h ⟨tight,sp,six,extra⟩ unpaid retest)

#print axioms open_steps_iff_retest

#print axioms removed_prices
#print axioms changed_iff
#print axioms edge_iff
#print axioms paid_at_raised
#print axioms paid_below_first

end CollatzConjecture.Row314ShieldFloor

/-! Recheck the donor prices in the actual CombinedCuts2 menu. This reuses
@kelvinleung’s cell 28, @ryansandford’s cell 27 plan, the cell 32 and
Shield crossings, and the original 191 checked DirectChain certificates. -/
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace CollatzConjecture.Row314ShieldFloorCuts

open Row314ShieldFloor (joint joint_mono)
open Row314TariffBottom (parent Goal)
open Cell28FloorTable (helper buyer row)
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- The old valuation at any LowDonors point is preserved exactly. -/
theorem low_same {c : ℕ} (hit : LowDonors c) (L : ℕ) :
    joint L c = Row314MiddleFootprints.weight L c := by
  apply Row314ShieldFloor.unchanged
  rintro ⟨before,after⟩
  exact after ⟨before.1,fun promote => promote.2.2.2.1 (Or.inl hit)⟩

theorem cell28_prices (L : ℕ) (r : Cell28FloorTable.Row)
    (ok : Cell28FloorTable.Accept r) (reg : Cell28MiddleRows.Registered r) (v : ℕ) :
    joint L (helper r v) < joint L (buyer r v) := by
  have old := (Cell28MiddleRows.prices L r ok reg v).2.2
  obtain ⟨i,gate,step⟩ := reg
  obtain ⟨_,_,_,hit,_⟩ := Cell28FloorTable.geometry r ok v
  rw [gate,step] at hit
  have low : LowDonors (helper r v) := Or.inr (Or.inl (Cell28MiddleRows.in_ticket i _ hit))
  rw [low_same low L]
  exact old.trans_le (joint_mono L _)

private theorem cell28_ticket (L w : ℕ) :
    joint L (Cell28CrossLoop.helper w) = Cell28CrossLoop.helper w := by
  have low : LowDonors (Cell28CrossLoop.helper w) := by
    apply Or.inr
    apply Or.inl
    apply Cell28MiddleRows.in_ticket (1 : Fin 29)
    change (571723570+301989888*w)%301989888=571723570%301989888
    omega
  rw [low_same low L]
  exact Cell28MiddleRows.unit L _ (by unfold Cell28CrossLoop.helper; omega)
    (by unfold Row314OwnThreeFourFive.Raised Cell28CrossLoop.helper; omega) low

theorem cell28_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ}
    (cut : Cell28MiddleCriterion.Cut h) : Goal (joint L) P h := by
  rcases cut with ⟨r,v,ok,reg,_,eq⟩ | ⟨t,j,ray,eq⟩
  · unfold Goal
    rw [eq]
    exact Cell28FloorTable.buy r ok v inv (cell28_prices L r ok reg v)
  unfold Goal
  rw [eq]
  intro below
  obtain ⟨m,w,x,p⟩ := ray
  unfold Cell28CrossRays.spacing at x
  unfold Cell28CrossRays.scale at p
  rw [Nat.mul_assoc] at x p
  apply Cell28CrossLoop.purchase inv t j m w x p _ below
  rw [cell28_ticket]
  apply lt_of_lt_of_le _ (joint_mono L _)
  change _ < Row314MiddleFootprints.weight L (TwoHelperCatalog.B 4 t)
  rw [Cell28MiddleRows.buyer_unit]
  exact (Cell28CrossLoop.geometry t j m w x p).2.2.2.2.2

end CollatzConjecture.Row314ShieldFloorCuts

namespace CollatzConjecture.Row314ShieldFloorCuts
section DirectSupportCuts

open Row314ShieldFloor (joint prior Removed Kept' unchanged joint_mono)
open Row314TariffBottom (Goal parent)
open ThreeHeightSixGateCertificates (value)

theorem direct_support_unit {b : ℕ} (donor : Row314DirectSupport.Donors b) (L : ℕ) :
    joint L b = b := by
  exact (low_same (Or.inr (Or.inr (Or.inl donor))) L).trans
    (Row314DirectChainPrices.unit donor Row314MiddleFootprints.Allowed L)

theorem cell27_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ}
    (selected : Row314Cell27AtMiddle.Selected h) : Goal (joint L) P h := by
  obtain ⟨z,rfl⟩ := selected
  intro below
  have eq : parent (Row314Cell27TwoFloor.index z) = value Row314Cell27TwoFloor.caller z :=
    (Row314Cell27TwoFloor.caller_index z).symm
  rw [eq] at below ⊢
  exact Row314Cell27TwoFloor.two_helpers inv z
    (Nat.le_trans (Row314Cell27AtMiddle.caller_minimum Row314MiddleFootprints.Allowed L z)
      (joint_mono L _))
    (by rw [direct_support_unit (Row314Cell27AtMiddle.first_donor z) L])
    (by rw [direct_support_unit (Row314Cell27AtMiddle.second_donor z) L]) below

theorem crossed_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ}
    (selected : Row314ShieldOutsideAtMiddle.CrossedCut h) : Goal (joint L) P h := by
  obtain ⟨z,rfl⟩ := selected
  intro below
  rw [← Row314ShieldOutsideAtMiddle.crossed_caller] at below ⊢
  have donor : Row314DirectSupport.Donors (value Row314ShieldOutsideCataloguePurchases.helper z) := by
    rw [Row314ShieldOutsideCataloguePurchases.helper_gate]
    exact Row314DirectSupport.Donors.gate10 _
  have buyer : prior L (value Row314ShieldOutsideCataloguePurchases.caller z) =
      2^30 * value Row314ShieldOutsideCataloguePurchases.caller z := by
    rw [Row314ShieldOutsideCataloguePurchases.crossed_chart]
    exact Row314ShieldOutsideAtMiddle.middle_caller_weight Row314MiddleFootprints.Allowed L (2+2^119*z)
  have order : joint L (value Row314ShieldOutsideCataloguePurchases.helper z) <
      joint L (value Row314ShieldOutsideCataloguePurchases.caller z) := by
    rw [direct_support_unit donor L]
    apply Nat.lt_of_lt_of_le ((Row314ShieldOutsideCataloguePurchases.uniform_fee_iff (2^30)).mpr (by decide) z)
    rw [← buyer]
    exact joint_mono L _
  exact Original54CrossedRank.buy inv (Row314ShieldOutsideCataloguePurchases.swapped z order) below

end DirectSupportCuts

end CollatzConjecture.Row314ShieldFloorCuts

namespace CollatzConjecture.Row314ShieldFloorCuts

open Row314TariffBottom (Goal parent)
open ThreeHeightSixGateCertificates (value)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- The 191 certified three-Floor caller progressions retain their DirectSupport purchases. -/
theorem threeFloor_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ}
    (cut : Row314DirectChainCut.Selected Row314ThreeFloorCut.book h) :
    Goal (Row314ShieldFloor.joint L) P h := by
  intro below
  obtain ⟨C, mem, z, eq⟩ := cut
  obtain ⟨geometry, small, hops, caller⟩ := Row314ThreeFloorCut.good C mem
  rw [eq] at below ⊢
  apply AffineHelperChain.Chain.pay_small inv geometry small z _ below
  intro hop member
  obtain ⟨g, _, fit⟩ := List.any_eq_true.mp (List.all_eq_true.mp hops hop member)
  rw [direct_support_unit (Row314DirectChainCut.donor fit z) L]
  have caller_min := Row314DirectChainCut.caller_floor caller Row314MiddleFootprints.Allowed L z
  exact Nat.lt_of_lt_of_le (AffineHelperChain.Chain.small_values small z hop member).2.1
    (Nat.le_trans caller_min (Row314ShieldFloor.joint_mono L (value C.caller z)))

/-- Cell 32 retains its three unit-price DirectSupport gates. -/
theorem cell32_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ}
    (cut : ∃ z, h = Row314Cell32ThreeFloor.index z) : Goal (Row314ShieldFloor.joint L) P h := by
  intro below
  obtain ⟨z, rfl⟩ := cut
  have eq : parent (Row314Cell32ThreeFloor.index z) = value Row314Cell32ThreeFloor.caller z :=
    (Row314Cell32ThreeFloor.caller_index z).symm
  rw [eq] at below ⊢
  refine Row314Cell32ThreeFloor.three_helpers inv z ?_ ?_ ?_ ?_ below
  · exact Nat.le_trans (Row314Cell32MiddlePaid.caller_min L z) (Row314ShieldFloor.joint_mono L _)
  · have donor : Row314DirectSupport.Donors (value Row314Cell32ThreeFloor.first z) := by
      rw [Row314Cell32ThreeFloor.first_gate]
      exact Row314DirectSupport.Donors.gate1 _
    exact Nat.le_of_eq (direct_support_unit donor L)
  · have donor : Row314DirectSupport.Donors (value Row314Cell32ThreeFloor.second z) := by
      rw [Row314Cell32ThreeFloor.second_gate]
      exact Row314DirectSupport.Donors.gate3 _
    exact Nat.le_of_eq (direct_support_unit donor L)
  · have donor : Row314DirectSupport.Donors (value Row314Cell32ThreeFloor.third z) := by
      rw [Row314Cell32ThreeFloor.third_gate]
      exact Row314DirectSupport.Donors.gate9 _
    exact Nat.le_of_eq (direct_support_unit donor L)

end CollatzConjecture.Row314ShieldFloorCuts


namespace CollatzConjecture.Row314ShieldFloorCuts
open Row314ShieldFloor (joint Kept')
open Row314MiddleCombinedCuts2 (Cut Extra)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314TariffBottom (parent Goal Purchases)
open Row314MiddleFootprints (Allowed)
open private purchases from Collatz.Community.Ledger.Row314ShieldFloor
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem combined_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) {h : ℕ} (cut : Cut h) : Goal (joint L) P h := by
  rcases cut with (a|b|c|d)|e
  · exact cell27_goal inv L a
  · exact cell32_goal inv L b
  · exact crossed_goal inv L c
  · exact threeFloor_goal inv L d
  · exact cell28_goal inv L e

theorem combined_purchases {L : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (joint L) Shield Kept' Extra P := by
  have was : Purchases (joint L) Shield Kept' Checked P := purchases inv
  refine ⟨was.six,was.one,was.five,was.legacy,?_⟩
  intro h evidence live
  rcases evidence with old|cut
  · exact was.extra h old live
  · exact combined_goal inv L cut

theorem open_steps_iff_combined {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314TariffBottom.Sparse (joint L) Shield Kept' Extra ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big (Row314ShieldFloor.protected_tariff Allowed)
    (combined_purchases invariant)

#print axioms combined_goal
#print axioms combined_purchases
#print axioms open_steps_iff_combined
end CollatzConjecture.Row314ShieldFloorCuts


namespace CollatzConjecture.Row314ShieldFloorCuts
section Donors

open Row314ShieldFloor (joint prior joint_mono unchanged)
open Row314TariffBottom (Goal)
open Row314LocalizedFootprints (LowDonors)
open ThreeHeightSixGateCertificates (value)
open Row314D22Shield (b e)
open Row314D22AtCaller (chart chart_valid caller_eq)
open private c c_value c_ready c_cheap e_ready e_cheap receipt rs from Collatz.Community.Ledger.Row314D22AtCaller
open private found from Collatz.Community.Ledger.Row314JointInteriorCore

set_option maxRecDepth 36000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

private theorem h1_same_at_joint {n : ℕ} (phase : n % 576 = 82) (L : ℕ) :
    joint L n = prior L n := by
  apply unchanged _ L
  rintro ⟨old, lost⟩
  apply lost
  refine ⟨old.1, ?_⟩
  intro promoted
  have five := promoted.1
  omega

private theorem d22_interior_low (i : Fin 4) (u : ℕ) : LowDonors (value (c i) u) := by
  have member : receipt i ∈ rs :=
    List.getElem_mem (by simpa [rs, Row314JointInterior.b41472_18610] using i.isLt)
  rw [c_value]
  exact Or.inr (Or.inl
    (found Row314JointInterior.PathData.b41472_18610Path member (621+2187*u)))

private theorem d22_interior_cheap (L : ℕ) (i : Fin 4) (u : ℕ) :
    joint L (value (c i) u) < joint L (b u) := by
  rw [low_same (d22_interior_low i u) L]
  exact Nat.lt_of_lt_of_le (c_cheap Row314MiddleFootprints.Allowed L i u) (joint_mono L (b u))

/-- Replay @ryansandford's checked row-22 chart (`Row314D22AtCaller`,
`n-c81c5d7c4a`). The four Interior donors and the final Shield donor
retain their prices, and the original caller can only gain weight. -/
theorem d22_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) {h : ℕ} (cut : Row314D22AtCaller.Cut h) : Goal (joint L) P h := by
  obtain ⟨u,rfl⟩ := cut
  unfold Goal
  rw [caller_eq u]
  intro below
  apply AffineHelperChain.Chain.pay inv chart_valid u _ below
  intro hop member
  simp only [chart,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact ⟨(c_ready 0 u).1,(c_ready 0 u).2,d22_interior_cheap L 0 u⟩
  · exact ⟨(c_ready 1 u).1,(c_ready 1 u).2,d22_interior_cheap L 1 u⟩
  · exact ⟨(c_ready 2 u).1,(c_ready 2 u).2,d22_interior_cheap L 2 u⟩
  · exact ⟨(c_ready 3 u).1,(c_ready 3 u).2,d22_interior_cheap L 3 u⟩
  · refine ⟨(e_ready u).1,(e_ready u).2,?_⟩
    change joint L (e u) < joint L (b u)
    rw [h1_same_at_joint (Row314D22Shield.e_phase u) L]
    exact Nat.lt_of_lt_of_le (e_cheap Row314MiddleFootprints.Allowed L u) (joint_mono L (b u))

/-- Replay @ryanflynn's nine two-donor catalogue cuts (`Row314TwoDonorCuts`,
`n-0912069534`). Both certified helpers are height one. -/
theorem twoDonor_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) {h : ℕ} (cut : Row314TwoDonorCuts.Cut h) : Goal (joint L) P h := by
  intro below
  obtain ⟨i,outside,t,eq⟩ := cut
  apply TwoHelperCatalog.pays inv _ below
  rw [eq]
  obtain ⟨j,u,base,cap,hd,he⟩ := Row314TwoDonorCuts.covered Row314MiddleFootprints.Allowed L outside t
  obtain ⟨dr,er,_⟩ := TwoHelperCatalogCarry.residues j u
  refine ⟨j,u,base,?_,?_,?_⟩
  · exact Nat.le_trans cap (joint_mono L _)
  · rw [h1_same_at_joint dr L]
    exact hd
  · rw [h1_same_at_joint er L]
    exact he

end Donors
end CollatzConjecture.Row314ShieldFloorCuts

namespace CollatzConjecture.Row314ShieldFloorCuts
open Row314ShieldFloor (joint prior joint_mono Kept')
open Row314TariffBottom (parent Goal Purchases)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314MiddleFootprints (Allowed)
open ThreeHeightSixGateCertificates (value)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

/-- Replay the B729 class 23 receipt with its original gate 0 helper. -/
theorem class23_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) {h : ℕ} (cut : Row314B729CrossedClass23AtMiddle.Cut23 h) : Goal (joint L) P h := by
  obtain ⟨z,rfl⟩ := cut
  intro below
  rw [← Row314B729CrossedClass23AtMiddle.caller_eq] at below ⊢
  apply Original54CrossedRank.buy inv _ below
  apply Row314B729CrossedClass23.swapped z
  rw [direct_support_unit (Row314B729CrossedClass23.helper_donor z) L]
  apply lt_of_lt_of_le ((Row314B729CrossedClass23.uniform_fee_iff 2).mpr le_rfl z)
  apply le_trans _ (joint_mono L _)
  change _ ≤ Row314MiddleRaise.weight Allowed L _
  rw [Row314B729CrossedClass23AtMiddle.caller_weight]
  exact Nat.mul_le_mul_right _ (by norm_num)

/- Replay @kelvinleung's two assigned paths from Row314MiddleThreeFloorCuts. -/
open Row314AssignedThreeFloor (caller first second third index) in
theorem long_paid {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Row314TariffBottom.Goal (joint L) P (index z) := by
  intro below
  change TriplingAgreementBelowWith (joint L) P (82+288*index z) at below
  change ThreeLowPairRank.Q P (82+288*index z)
  rw [← Row314AssignedThreeFloor.caller_index] at below ⊢
  obtain ⟨bl,cl,dl,el⟩ := Row314AssignedThreeFloor.forms_live z
  apply Row314AssignedThreeFloor.three_helpers inv z
    ((Row314MiddleThreeFloorCuts.caller_lower (E:=Allowed) L bl
      (mod_val caller z _ _ (by decide) (by decide +kernel))).trans (joint_mono L _)) _ _ _ below
  · apply Nat.le_of_eq
    apply direct_support_unit _ L
    rw [Row314AssignedThreeFloor.first_gate]
    exact .gate6 _
  · apply Nat.le_of_eq
    apply direct_support_unit _ L
    rw [Row314AssignedThreeFloor.second_gate]
    exact .gate3 _
  · apply Nat.le_of_eq
    apply direct_support_unit _ L
    rw [Row314AssignedThreeFloor.third_gate]
    exact .gate1 _

open Row314ShorterAssignedThreeFloor (caller first second third index) in
theorem short_paid {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Row314TariffBottom.Goal (joint L) P (index z) := by
  intro below
  change TriplingAgreementBelowWith (joint L) P (82+288*index z) at below
  change ThreeLowPairRank.Q P (82+288*index z)
  rw [← Row314ShorterAssignedThreeFloor.caller_index] at below ⊢
  obtain ⟨bl,cl,dl,el⟩ := Row314ShorterAssignedThreeFloor.forms_live z
  apply Row314ShorterAssignedThreeFloor.three_helpers inv z
    ((Row314MiddleThreeFloorCuts.caller_lower (E:=Allowed) L bl
      (mod_val caller z _ _ (by decide) (by decide +kernel))).trans (joint_mono L _)) _ _ _ below
  · apply Nat.le_of_eq
    apply direct_support_unit _ L
    rw [Row314ShorterAssignedThreeFloor.first_gate]
    exact .gate5 _
  · apply Nat.le_of_eq
    apply direct_support_unit _ L
    rw [Row314ShorterAssignedThreeFloor.second_gate]
    exact .gate3 _
  · apply Nat.le_of_eq
    apply direct_support_unit _ L
    rw [Row314ShorterAssignedThreeFloor.third_gate]
    exact .gate1 _


/-- Previous named families together with any actually funded crossed edge. -/
def Suite (L h : ℕ) : Prop :=
  Row314MiddleCombinedCuts2.Extra h ∨ Row314D22AtCaller.Cut h ∨ Row314TwoDonorCuts.Cut h ∨
  Row314B729CrossedClass23AtMiddle.Cut23 h ∨ Row314MiddleThreeFloorCuts.Selected h ∨
  Original54CrossedRank.Swapped (joint L) (parent h)

theorem all_purchases {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (joint L) Shield Kept' (Suite L) P := by
  have prev := combined_purchases (L:=L) inv
  refine ⟨prev.six, prev.one, prev.five, prev.legacy, ?_⟩
  intro h hit live
  rcases hit with old|d22|two|cross|⟨z,rfl|rfl⟩|swap
  · exact prev.extra h old live
  · exact d22_goal inv L d22
  · exact twoDonor_goal inv L two
  · exact class23_goal inv L cross
  · exact long_paid inv z
  · exact short_paid inv z
  · exact Original54CrossedRank.buy inv swap

theorem open_steps_iff_suite {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314TariffBottom.Sparse (joint L) Shield Kept' (Suite L) ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big (Row314ShieldFloor.protected_tariff Allowed)
    (all_purchases invariant)

#print axioms all_purchases
#print axioms open_steps_iff_suite
end CollatzConjecture.Row314ShieldFloorCuts
