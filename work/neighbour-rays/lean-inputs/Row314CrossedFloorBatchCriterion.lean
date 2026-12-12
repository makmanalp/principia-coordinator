import Collatz.Community.Ledger.Row314StockFloorEightAnchor
import Collatz.Community.Ledger.Row314BatchSeedCriterion
import Collatz.Community.Ledger.Row314PaidCrossed

namespace CollatzConjecture.Row314CrossedFloorBatchCriterion
open Row314CommonRank (parent Guard Below Paid)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314BatchSeedCriterion (Covered)
open Row314PositiveSeedNeighborhoods (Family Ready)
open Row314SeedLapDescent (buyer helper)
open ThreeRow224Closed (scale)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open private extended_purchases from Collatz.Community.Ledger.Row314BatchPointed
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private loop_of_cycle live_shift from Collatz.Community.Ledger.Row314PositiveSeedNeighborhoods
open private forms from Collatz.Community.Ledger.Row314SeedLapDescent
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 10000
set_option maxRecDepth 20000

private def H (h : ℕ) : Prop :=
  ∃ j : ℕ, Row314CommonRank.parent h =
    8683214126995215154 +
      398899581594900627456 * (29990 + 131072 * j)

private noncomputable abbrev stock :=
  Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale

private def Extra (h : ℕ) : Prop :=
  Row314BatchPointed.Extra h ∨ H h ∨ Row314PaidCrossed.Crossed stock h

private abbrev Residual :=
  Row314CostedPointed.Residual Row314FootRank.high
    Row314TwoFamilyIndependentPointed.fee
    Row314TwoFamilyIndependentFootprints.Shield
    Row314TwoFamilyIndependentPointed.Keep Extra

private noncomputable abbrev Discounted :=
  Row314CostedPointed.Discounted Row314FootRank.high
    Row314TwoFamilyIndependentPointed.fee
    Row314TwoFamilyIndependentFootprints.Shield
    Row314TwoFamilyIndependentPointed.Keep Extra

private abbrev Callback := Row314CostlyTerminalLift.Callback Residual Discounted

noncomputable abbrev weight : ℕ → ℕ :=
  Row314CostedPointed.weight Row314FootRank.high
    Row314TwoFamilyIndependentPointed.fee
    Row314TwoFamilyIndependentFootprints.Shield
    Row314TwoFamilyIndependentPointed.Keep Extra

private theorem residual_iff (h : ℕ) :
    Residual h ↔ Row314BatchPointed.Residual h ∧ ¬H h ∧
      ¬Row314PaidCrossed.Crossed stock h := by
  constructor
  · rintro ⟨tight,special,six,unpaid,outside⟩
    exact ⟨⟨tight,special,six,unpaid,fun old => outside (Or.inl old)⟩,
      fun added => outside (Or.inr (Or.inl added)),
      fun crossed => outside (Or.inr (Or.inr crossed))⟩
  · rintro ⟨⟨tight,special,six,unpaid,outside⟩,not_added,not_crossed⟩
    exact ⟨tight,special,six,unpaid,
      fun hit => hit.elim outside (fun new => new.elim not_added not_crossed)⟩

private theorem discounted_iff (c : ℕ) :
    Discounted c ↔
      Row314OwnTwoLift.OwnOne c ∧ ∃ h : ℕ,
        Guard h ∧ Row314BatchPointed.Residual h ∧ ¬H h ∧
        ¬Row314PaidCrossed.Crossed stock h ∧ h%8=7 ∧
        Row314CostedPointed.terminal h c ∧ stock (parent h) ≤ stock c := by
  constructor
  · rintro ⟨own,h,guard,residual,row,terminal,bound⟩
    obtain ⟨prior,not_added,not_crossed⟩ := (residual_iff h).mp residual
    exact ⟨own,h,guard,prior,not_added,not_crossed,row,terminal,bound⟩
  · rintro ⟨own,h,guard,prior,not_added,not_crossed,row,terminal,bound⟩
    exact ⟨own,h,guard,(residual_iff h).mpr ⟨prior,not_added,not_crossed⟩,
      row,terminal,bound⟩

private theorem callback_subset {h : ℕ} (hit : Callback h) :
    Row314BatchPointed.Callback h := by
  rcases hit with ⟨residual,own⟩ | discounted
  · exact Or.inl ⟨((residual_iff h).mp residual).1,own⟩
  · obtain ⟨own,k,guard,prior,_,_,row,terminal,bound⟩ := (discounted_iff _).mp discounted
    exact Or.inr ⟨own,k,guard,prior,row,terminal,bound⟩

private theorem purchases {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Purchases stock Shield Keep Extra P := by
  have prior : Row314TariffBottom.Purchases stock Shield Keep Row314BatchPointed.Extra P :=
    extended_purchases inv
  refine ⟨prior.six,prior.one,prior.five,prior.legacy,?_⟩
  intro h hit live below
  rcases hit with old | ⟨j,eq⟩ | crossed
  · exact prior.extra h old live below
  · change Below stock P (parent h) at below
    change Q P (parent h)
    rw [eq] at below ⊢
    exact Row314StockFloorEightAnchor.floor_eight_stock_paid inv scale j below
  · exact Row314PaidCrossed.pay_crossed inv crossed below

private theorem unfiltered_open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314CostedPointed.Remaining Row314FootRank.high fee Shield Keep Extra ReachesOne :=
  Row314CostedPointed.open_steps_iff tariff positive (purchases invariant)

private noncomputable local instance : DecidablePred Discounted := fun c => Classical.propDecidable (Discounted c)
private noncomputable abbrev rate := Row314OwnTwoLift.subsetFee Discounted fee Row314CostedPointed.K

private theorem bounds (x : ℕ) : 0<rate x ∧ rate x≤2^1137 := by
  have cap : fee x≤2^807 := (tariff.bounded x).trans
    (by decide +kernel : Row314TariffBottom.ceiling Row314FootRank.high ≤ 2^807)
  have Kpos : 0<Row314CostedPointed.K := Nat.succ_pos _
  have Kcap : Row314CostedPointed.K≤2^330 := by decide +kernel
  unfold rate Row314OwnTwoLift.subsetFee
  split
  · exact ⟨by decide, by decide +kernel⟩
  · exact ⟨Nat.mul_pos Kpos (positive x),(Nat.mul_le_mul Kcap cap :
      Row314CostedPointed.K*fee x ≤ 2^330*2^807)⟩

private theorem actual {h : ℕ} (live : Live (parent h)) :
    weight (parent h) = rate (parent h)*parent h := by
  change ThreeRow314Price.weight _ rate _ _ = _
  exact ThreeRow314Price.at_open314 live (by unfold parent; omega)

/-- Seed comparisons survive the change in which height-one donors are discounted. -/
private theorem cover {h : ℕ} (hit : Covered h) {P : ℕ → Prop}
    (inv : ∀ x,P x ↔ P (shortcutStep x)) (below : Below weight P (parent h)) : Q P (parent h) := by
  obtain ⟨a,j,t,fam,hj,size,ready,rfl⟩ := hit
  rcases Nat.eq_zero_or_pos t with z|ht
  · simpa [z] using Row314PositiveSeedNeighborhoods.centre ready inv
  apply Row314CommonRank.pay inv _ below
  let r : ℕ := 2740
  change Paid weight (buyer a j r t)
  apply Row314SeedLapDescent.paid (loop_of_cycle ready.1) (loop_of_cycle ready.2)
  have clive : Live (parent (helper a j r t)) := live_shift fam hj _
  have blive : Live (parent (buyer a j r t)) := live_shift fam (by omega : 3≤j+2*r) _
  rw [actual clive,actual blive]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (bounds _).2)
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (bounds _).1)
  rw [(forms a j r t).1,(forms a j r t).2]
  let D := 288*2^j*t
  have head : parent a ≤ D := size.trans (Nat.le_mul_of_pos_right _ ht)
  have gap : 2^1137*(1+3^r) ≤ 4^r := by decide +kernel
  have base : 0<parent a := by unfold parent; omega
  change 2^1137*(parent a+3^r*D) < parent a+4^r*D
  calc
    2^1137*(parent a+3^r*D) ≤ 2^1137*(D+3^r*D) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right head _)
    _ = (2^1137*(1+3^r))*D := by rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
    _ ≤ 4^r*D := Nat.mul_le_mul_right _ gap
    _ < parent a+4^r*D := by omega


def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h : ℕ, Row314CommonRank.Guard h → Callback h →
    ¬ Row314PaidCrossed.PaidCrossed weight h →
    ¬ Row314BatchSeedCriterion.Covered h →
    Row314CommonRank.Below weight P (Row314CommonRank.parent h) →
    ThreeLowPairRank.Q P (Row314CommonRank.parent h)

private theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CostedPointed.Remaining Row314FootRank.high fee Shield Keep Extra P ↔ Remaining P := by
  constructor
  · intro all h safe callback unpaid _ below
    exact all h safe callback (fun paid => unpaid (Or.inl paid)) below
  · intro rest h safe callback unpaid below
    by_cases hit : Covered h
    · exact cover hit inv below
    · by_cases crossed : Row314PaidCrossed.Crossed weight h
      · exact Row314PaidCrossed.pay_crossed inv crossed below
      · exact rest h safe callback (fun paid => paid.elim unpaid crossed) hit below

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  unfiltered_open_steps_iff.trans (remaining_iff invariant)

#print axioms weight
#print axioms Remaining
#print axioms open_steps_iff
end CollatzConjecture.Row314CrossedFloorBatchCriterion
