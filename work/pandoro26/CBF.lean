import Collatz.Community.Ledger.Row314DirectCrossedTable
import Collatz.Community.Ledger.Row314DirectGraphAudit
import Collatz.Community.Ledger.Row314DirectSelected
import Collatz.Community.Ledger.Row314WideBatchFrontier
import Collatz.Community.Ledger.Row314BatchQuarterCertified
import Collatz.Community.Ledger.Row314BatchOrbitForest

namespace CollatzConjecture.Row314DirectBatchCertified

open Row314DirectShieldCrossings (Root)
open Row314DirectCrossedTable (Page Covered pages)
open Row314DirectGraphGroups (Group groups bad Hit)
open Row314BatchPointed (Discounted weight)
open Original54CrossedRank (Swapped)

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def region : Root → Group
  | .row6 => Row314DirectGraphGroups.row6
  | .row29 => Row314DirectGraphGroups.row29
  | .row31 => Row314DirectGraphGroups.row31
  | .row35 => Row314DirectGraphGroups.row35
  | .row40 => Row314DirectGraphGroups.row40

private theorem listed (f : Root) : region f∈groups := by
  cases f <;> simp [region,groups]

private theorem form (f : Root) (v : ℕ) : f.buyer v=(region f).base+(region f).stride*v := by
  cases f <;> simp only [Root.buyer,Root.p,Root.seed,Root.stride,region,
    Row314DirectGraphGroups.row6,Row314DirectGraphGroups.row29,Row314DirectGraphGroups.row31,
    Row314DirectGraphGroups.row35,Row314DirectGraphGroups.row40] <;> omega

private def supported (f : Root) (p : Page f) : Bool :=
  p.residues.all fun r => (region f).classes.any fun s =>
    decide (r%s.2=s.1 ∧ (2^p.bits)%s.2=0)

private theorem all_supported (f : Root) : (pages f).all (supported f)=true := by
  cases f <;> decide +kernel

theorem table_hit {f v} (hit : Covered f v) : Hit (f.buyer v) := by
  obtain ⟨p,pm,rm⟩ := hit
  have pg := List.all_eq_true.mp (all_supported f) p pm
  obtain ⟨s,sm,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp pg _ rm)
  obtain ⟨seed,multiple⟩ := of_decide_eq_true test
  have phase : v%s.2=s.1 :=
    (Nat.mod_mod_of_dvd v (Nat.dvd_of_mod_eq_zero multiple)).symm.trans seed
  have src : v=s.1+s.2*(v/s.2) := by
    rw [←phase]; exact (Nat.mod_add_div _ _).symm
  let g := region f
  refine ⟨g,listed f,s,sm,?_⟩
  have calcForm : f.buyer v=(g.base+g.stride*s.1)+(g.stride*s.2)*(v/s.2) := by
    calc
      f.buyer v = g.base+g.stride*v := form f v
      _ = g.base+g.stride*(s.1+s.2*(v/s.2)) := congrArg (fun x => g.base+g.stride*x) src
      _ = _ := by ring
  change f.buyer v % (g.stride*s.2) = (g.base+g.stride*s.1) % (g.stride*s.2)
  rw [calcForm,Nat.add_mul_mod_self_left]

theorem unmarked_of_group {c : ℕ} (hit : Hit c) : ¬Discounted c := by
  rintro ⟨_,_,_,_,_,⟨z,selected,used,_⟩,_⟩
  exact Row314DirectGraphAudit.safe used (Row314DirectSelected.pick_safe _ selected) hit

theorem unmarked {f v} (hit : Covered f v) : ¬Discounted (f.buyer v) :=
  unmarked_of_group (table_hit hit)

theorem stock_below {c : ℕ} {P : ℕ → Prop} (hit : Hit c) (below : Row314CommonRank.Below weight P c) :
    Row314CommonRank.Below Row314BatchQuarterTransport.stock P c :=
  Row314BatchQuarterTransport.stock_below (unmarked_of_group hit) below

/-- Actual Batch purchase for every continuation of every one of the 1,804 cells. -/
theorem purchase {f v} (hit : Covered f v) : Swapped weight (f.buyer v) :=
  Row314DirectCrossedTable.batch hit (unmarked hit)

theorem uniform {f v} (hit : Covered f v) : TriplingRankWall.Uniform weight (f.buyer v) :=
  fun _ inv below => Original54CrossedRank.buy inv (purchase hit) below

#print axioms table_hit
#print axioms unmarked_of_group
#print axioms unmarked
#print axioms purchase
#print axioms uniform
end CollatzConjecture.Row314DirectBatchCertified

namespace CollatzConjecture.Row314CrossedBatchFrontier

set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

open Row314CommonRank (parent Guard Below Paid)
open Row314BatchPointed (weight Callback)
open Row314WideBatchFrontier (Covered covered)
open Row314DirectShieldCrossings (Root)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def Direct (h : ℕ) : Prop := ∃ (f : Root) (v : ℕ), parent h=f.buyer v ∧
  Row314DirectCrossedTable.Covered f v

theorem direct_pay {h} (hit : Direct h) {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : Below weight P (parent h)) : Q P (parent h) := by
  obtain ⟨f,v,eq,cell⟩ := hit
  rw [eq] at below ⊢
  exact Original54CrossedRank.buy inv (Row314DirectBatchCertified.purchase cell) below

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬Row314BatchQuarterTransport.Child h → ¬Covered h → ¬Direct h → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) :
    Row314BatchQuarterCertified.Remaining P ↔ Remaining P := by
  constructor
  · intro old h guard cb unpaid unseeded child _ _ below
    exact old h guard cb unpaid unseeded child below
  · intro rest h guard cb unpaid unseeded child below
    by_cases hit : Covered h
    · exact covered hit cb inv below
    by_cases paid : Direct h
    · exact direct_pay paid inv below
    · exact rest h guard cb unpaid unseeded child hit paid below

theorem collatz_iff : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining ReachesOne :=
  Row314BatchQuarterCertified.collatz_iff.trans (remaining_iff invariant)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchQuarterCertified.open_steps_iff.trans (remaining_iff invariant)

/-- A prior orbit-component path already supplies its comparison.
Only disconnected active callers outside the two payment rules remain. -/
def ForestRemaining (P : ℕ → Prop) : Prop :=
  ∀ h, Row314BatchOrbitForest.ForestEdge h →
    ¬Row314BatchQuarterTransport.Child h → ¬Covered h → ¬Direct h → Below weight P (parent h) → Q P (parent h)

theorem seed_iff_forest {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) :
    Row314BatchSeedCriterion.Remaining P ↔ ForestRemaining P := by
  rw [Row314BatchOrbitForest.remaining_iff_forest_callbacks inv]
  constructor
  · intro all h edge _ _ _ below
    exact all h edge below
  · intro rest h edge below
    by_cases child : Row314BatchQuarterTransport.Child h
    · exact Row314BatchQuarterCertified.child_pay inv child below
    by_cases crossed : Covered h
    · exact covered crossed edge.1.2.1 inv below
    by_cases paid : Direct h
    · exact direct_pay paid inv below
    · exact rest h edge child crossed paid below

theorem open_steps_iff_forest : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ForestRemaining ReachesOne :=
  Row314BatchSeedCriterion.open_steps_iff.trans (seed_iff_forest invariant)

#print axioms direct_pay
#print axioms collatz_iff
#print axioms open_steps_iff
#print axioms open_steps_iff_forest
end CollatzConjecture.Row314CrossedBatchFrontier
