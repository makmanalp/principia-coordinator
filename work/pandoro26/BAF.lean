import Collatz.Community.Ledger.Row314CrossedBatchFrontier
import Collatz.Community.Ledger.Row314ExceptionalBatchFloor
import Collatz.Community.Ledger.TriplingCircuitLedgerBridge

namespace CollatzConjecture.Row314BatchAffordableForest

open Row314CommonRank (parent Below)
open ThreeLowPairRank (Q)
open Row314BatchPointed (weight)
open Row314BatchOrbitForest (Active Earlier PriorReach)
open TriplingRankWall (Uniform)
open LinkReachWall (meets_refl)
open private induction_on_active earlier_le from Collatz.Community.Ledger.Row314BatchOrbitForest
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Orbit meetings and earlier active edges can be interleaved with every
legally cheaper tripling comparison, always at the original caller's budget. -/
inductive Reach (h : ℕ) : ℕ → ℕ → Prop
  | prior {x y : ℕ} : PriorReach h x y → Reach h x y
  | cheap {c : ℕ} : 0<c → c%9=1 → weight c<weight (parent h) → Reach h c (9*c-1)
  | reverse {x y : ℕ} : Reach h x y → Reach h y x
  | append {x y z : ℕ} : Reach h x y → Reach h y z → Reach h x z

theorem Reach.label {h x y} {P : ℕ → Prop} (path : Reach h x y)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below weight P (parent h))
    (earlier : ∀ k, Active k → Earlier k h → Q P (parent k)) : P x ↔ P y := by
  induction path with
  | prior path => exact path.label inv earlier
  | cheap pos row lt => exact below _ pos row lt
  | reverse _ ih => exact ih.symm
  | append _ _ left right => exact left.trans right

private theorem transport {h x a b} (step : Reach h a b) :
    Reach h x a ↔ Reach h x b :=
  ⟨fun old => .append old step,fun old => .append old (.reverse step)⟩

private theorem reachable_invariant (h x n : ℕ) :
    Reach h x n ↔ Reach h x (shortcutStep n) :=
  transport (.prior (.orbit ⟨1,0,rfl⟩))

private theorem reachable_below (h x : ℕ) : Below weight (Reach h x) (parent h) :=
  fun _ pos row lt => transport (.cheap pos row lt)

private theorem reachable_earlier {h x k} (active : Active k) (earlier : Earlier k h) :
    Q (Reach h x) (parent k) := transport (.prior (.edge active earlier))

theorem reachable_iff_labels {h x y} : Reach h x y ↔ ∀ P : ℕ → Prop,
    (∀ n, P n ↔ P (shortcutStep n)) → Below weight P (parent h) →
    (∀ k, Active k → Earlier k h → Q P (parent k)) → (P x ↔ P y) := by
  refine ⟨fun path _ => path.label,?_⟩
  intro all
  exact (all (Reach h x) (reachable_invariant h x) (reachable_below h x)
    (fun _ => reachable_earlier)).mp (.prior (.orbit (meets_refl x)))

def Edge (h : ℕ) : Prop := Active h ∧ ¬Reach h (parent h) (9*parent h-1)

theorem prior_edge {h} (edge : Edge h) : Row314BatchOrbitForest.ForestEdge h :=
  ⟨edge.1,fun path => edge.2 (.prior path)⟩

/-- A surviving edge has an actual separating invariant label even after all
lower-price tripling edges and all earlier active comparisons have been imposed. -/
theorem separator {h} (edge : Edge h) : ∃ P : ℕ → Prop,
    (∀ n, P n ↔ P (shortcutStep n)) ∧ Below weight P (parent h) ∧
    (∀ k, Active k → Earlier k h → Q P (parent k)) ∧ P (parent h) ∧ ¬P (9*parent h-1) :=
  ⟨Reach h (parent h),reachable_invariant _ _,reachable_below _ _,
    fun _ => reachable_earlier,.prior (.orbit (meets_refl _)),edge.2⟩

theorem omitted {h} (paid : Active h → Uniform weight (parent h)) : ¬Edge h := by
  intro edge
  obtain ⟨P,inv,below,_,yes,no⟩ := separator edge
  exact no ((paid edge.1 P inv below).mp yes)

theorem omitted_circuit {h} (receipt : TriplingCircuitLedgerBridge.CircuitDischarged
    weight (parent h) (parent h)) : ¬Edge h :=
  omitted (fun _ => TriplingCircuitLedgerBridge.uniform_of_circuitDischarged receipt)

theorem omitted_swapped {h} (pay : Original54CrossedRank.Swapped weight (parent h)) : ¬Edge h :=
  omitted (fun _ _ inv below => Original54CrossedRank.buy inv pay below)

theorem omitted_at_stock {h} (unmarked : ¬Row314BatchPointed.Discounted (parent h))
    (pay : Uniform Row314BatchQuarterTransport.stock (parent h)) : ¬Edge h :=
  omitted (fun _ P inv below => pay P inv (Row314BatchQuarterTransport.stock_below unmarked below))

theorem omitted_exceptional {h} (hit : Row314ExceptionalBatchFloor.Covered h) : ¬Edge h := by
  obtain ⟨j,i,v,rfl⟩ := hit
  exact omitted (fun _ _ inv below => Row314ExceptionalBatchFloor.paid inv j i v below)

theorem omitted_child {h} (hit : Row314BatchQuarterTransport.Child h) : ¬Edge h :=
  omitted (fun _ _ inv below => Row314BatchQuarterCertified.child_pay inv hit below)

theorem omitted_wide {h} (hit : Row314WideBatchFrontier.Covered h) : ¬Edge h :=
  omitted (fun active _ inv below => Row314WideBatchFrontier.covered hit active.2.1 inv below)

theorem omitted_direct {h} (hit : Row314CrossedBatchFrontier.Direct h) : ¬Edge h :=
  omitted (fun _ _ inv below => Row314CrossedBatchFrontier.direct_pay hit inv below)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Edge h → Below weight P (parent h) → Q P (parent h)

/-- The rank stays fixed. Only mixed-graph disconnected callers enter the callback. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Row314BatchSeedCriterion.Remaining P ↔ Remaining P := by
  constructor
  · intro all h edge below
    exact all h edge.1.1 edge.1.2.1 edge.1.2.2.1 edge.1.2.2.2 below
  · intro rest
    have all : ∀ h, Active h → Below weight P (parent h) → Q P (parent h) := by
      apply induction_on_active
      intro h active earlier below
      by_cases path : Reach h (parent h) (9*parent h-1)
      · exact path.label inv below (fun k eligible prior =>
          earlier k eligible prior (fun c pos row lt =>
            below c pos row (Nat.lt_of_lt_of_le lt (earlier_le prior))))
      · exact rest h ⟨active,path⟩ below
    intro h guard cb unpaid unseeded below
    exact all h ⟨guard,cb,unpaid,unseeded⟩ below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchSeedCriterion.open_steps_iff.trans (remaining_iff invariant)

theorem collatz_iff : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining ReachesOne :=
  Row314BatchSeedCriterion.collatz_iff.trans (remaining_iff invariant)

#print axioms reachable_iff_labels
#print axioms separator
#print axioms omitted_exceptional
#print axioms open_steps_iff
end CollatzConjecture.Row314BatchAffordableForest
