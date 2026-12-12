import Collatz.Ledger.Row314FloorSquareFrontier
import Collatz.Ledger.Row314PrepaidReturns
import Collatz.Ledger.Row314SideRowLinearPrice
import Collatz.Ledger.Row314Ray12UnitReentry

namespace CollatzConjecture.Row314PrepaidFrontier
open Row314CommonRank (Guard Below parent)
open Row314FloorSourceJointFrontier (Stalled)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

noncomputable abbrev old := Row314CrossedFloorBatchCriterion.weight
noncomputable abbrev rank := Row314PrepaidRank.weight old

/-- Each witness supplies an eligible helper whose actual edge was
    unaffordable at the old rank and is now strictly descending. -/
def NewPurchase (b : ℕ) : Prop :=
  ∃ c, 0<c ∧ c%9=1 ∧ ¬old c<old b ∧ rank c<rank b ∧
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Q P c → Q P b

theorem pay {P : ℕ → Prop} {b : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hit : NewPurchase b) (below : Below rank P b) : Q P b := by
  obtain ⟨c,cp,cu,_,cost,transfer⟩ := hit
  exact transfer P inv (below c cp cu cost)

abbrev buyer (t : ℕ) := 173067324562+97844723712*t
abbrev helper (t : ℕ) := 64900246699+36691771392*t

/-- On this complete progression the very same row-303 helper changes
    from an unaffordable edge to a strictly descending edge. -/
theorem side_repriced : ∃ q u : ℕ, 0<q ∧ ∀ z : ℕ,
    let t := u+q*z
    (¬old (helper t)<old (buyer t)) ∧ rank (helper t)<rank (buyer t) ∧
      NewPurchase (buyer t) := by
  obtain ⟨lo,hi⟩ := Row314SideRowLinearPrice.centers
  obtain ⟨q,u,qp,all⟩ := Row314PrepaidReturns.progression (W:=old)
    (a:=64900246699) (s:=36691771392) (K:=2^4096) (by decide) (by decide) (fun t => by omega)
    (fun t => Row314SideRowLinearPrice.crossed_price (by omega)) lo hi
  refine ⟨q,u,qp,?_⟩
  intro z
  let t := u+q*z
  have denied : ¬old (helper t)<old (buyer t) := (Row314BatchSideRowBudget.ray12 Extra t).1
  have floorB : buyer t≤old (buyer t) := Row314BatchMixedPrice.physical Extra (by unfold buyer; omega)
  have smaller : helper t<buyer t := by unfold helper buyer; omega
  have floorC : helper t≤old (helper t) := smaller.le.trans (floorB.trans (Nat.le_of_not_gt denied))
  have allowed : rank (helper t)<rank (buyer t) := Row314PrepaidRank.purchase floorC floorB (all z) smaller
  refine ⟨denied,allowed,helper t,by unfold helper; omega,by unfold helper; omega,denied,allowed,?_⟩
  intro P inv hc
  let r : Row314Ray12UnitReentry.Receipt := ⟨⟨64900246699,36691771392⟩,24,true⟩
  have mem : r ∈ Row314Ray12UnitReentry.gates := .tail _ (.tail _ (.head _))
  exact (Row314Ray12UnitReentry.reentry mem t inv).2.2.2.mpr hc

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed old h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314BatchFloorRay16.Cut (parent h) →
    ¬((parent h)%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r) →
    ¬((parent h)%576=82 ∧ Row314BatchMixedPrice.Covered (parent h)) →
    ¬Row314BatchJointFrontier.Quarter (parent h) → ¬Row314NestedPhysicalFamilies.Whole (parent h) →
    Stalled Extra (parent h) → (¬∃ t, parent h=value Row314FloorTerminalAudit.caller t) →
    ¬Row314BatchRationalSquare.Covered old (parent h) → ¬NewPurchase (parent h) →
    Below rank P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314FloorSquareFrontier.Remaining P ↔ Remaining P := by
  constructor
  · intro prior h gd cb paid seed ray scales mixed quarter whole stuck special sq _
    exact (Row314PrepaidRank.step_iff inv (parent h)).mp
      (prior h gd cb paid seed ray scales mixed quarter whole stuck special sq)
  intro rest h gd cb paid seed ray scales mixed quarter whole stuck special sq
  apply (Row314PrepaidRank.step_iff inv (parent h)).mpr
  by_cases hit : NewPurchase (parent h)
  · exact pay inv hit
  exact rest h gd cb paid seed ray scales mixed quarter whole stuck special sq hit

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314FloorSquareFrontier.open_steps_iff.trans (remaining_iff invariant)

#print axioms pay
#print axioms side_repriced
#print axioms remaining_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314PrepaidFrontier
