import Collatz.Community.Ledger.Row314BatchSeedCriterion
import Collatz.Community.Ledger.TriplingRankWall

namespace CollatzConjecture.Row314BatchOrbitForest

open Row314CommonRank (Guard Paid Below parent)
open ThreeLowPairRank (Q)
open Row314BatchPointed (Callback weight)
open Row314BatchSeedCriterion (Covered Remaining)
open LinkReachWall (Meets meets_refl meets_symm meets_trans)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- The exact callback domain after both BatchSeed exclusions. -/
def Active (h : ℕ) : Prop := Guard h ∧ Callback h ∧ ¬Paid weight h ∧ ¬Covered h

/-- Prioritize the actual rank and break ties by physical index. -/
def Earlier (k h : ℕ) : Prop :=
  weight (parent k) < weight (parent h) ∨
    (weight (parent k) = weight (parent h) ∧ k < h)

def ArmsMeet (h : ℕ) : Prop := Meets (parent h) (9*parent h-1)

/-- A finite path with ordinary orbit meetings and earlier active comparisons
as edges. Reversal allows both orientations of each comparison. -/
inductive PriorReach (h : ℕ) : ℕ → ℕ → Prop
  | orbit {x y : ℕ} : Meets x y → PriorReach h x y
  | edge {k : ℕ} : Active k → Earlier k h → PriorReach h (parent k) (9*parent k-1)
  | reverse {x y : ℕ} : PriorReach h x y → PriorReach h y x
  | append {x y z : ℕ} : PriorReach h x y → PriorReach h y z → PriorReach h x z

theorem PriorReach.realize {h x y : ℕ} (path : PriorReach h x y)
    (good : ∀ k, Active k → Earlier k h → ArmsMeet k) : Meets x y := by
  induction path with
  | orbit m => exact m
  | @edge k active prior => exact good k active prior
  | reverse _ ih => exact meets_symm ih
  | append _ _ first second => exact meets_trans first second

/-- Retain an edge only if it joins distinct components of the earlier graph. -/
def ForestEdge (h : ℕ) : Prop :=
  Active h ∧ ¬PriorReach h (parent h) (9*parent h-1)

theorem omitted_of_parallel {k h : ℕ} (active : Active k) (prior : Earlier k h)
    (low : Meets (parent h) (parent k))
    (high : Meets (9*parent k-1) (9*parent h-1)) : ¬ForestEdge h :=
  fun hit => hit.2 (.append (.orbit low) (.append (.edge active prior) (.orbit high)))

theorem omitted_of_crossed {k h : ℕ} (active : Active k) (prior : Earlier k h)
    (low : Meets (parent h) (9*parent k-1))
    (high : Meets (parent k) (9*parent h-1)) : ¬ForestEdge h :=
  fun hit => hit.2 (.append (.orbit low) (.append (.reverse (.edge active prior)) (.orbit high)))

private theorem active_induction {A : ℕ → Prop}
    (resolve : ∀ h, Active h → (∀ k, Active k → Earlier k h → A k) → A h)
    (r : ℕ) : ∀ h, weight (parent h) = r → Active h → A h := by
  induction r using Nat.strongRecOn with
  | ind r earlierRank =>
    intro h
    induction h using Nat.strongRecOn with
    | ind h earlierIndex =>
      intro rank active
      apply resolve h active
      intro k eligible first
      rcases first with less | ⟨equal,less⟩
      · exact earlierRank (weight (parent k)) (rank ▸ less) k rfl eligible
      · exact earlierIndex k less (equal.trans rank) eligible

private theorem induction_on_active {A : ℕ → Prop}
    (resolve : ∀ h, Active h → (∀ k, Active k → Earlier k h → A k) → A h) :
    ∀ h, Active h → A h :=
  fun h active => active_induction resolve (weight (parent h)) h rfl active

theorem all_active_meet (forest : ∀ h, ForestEdge h → ArmsMeet h) :
    ∀ h, Active h → ArmsMeet h := by
  apply induction_on_active
  intro h active earlier
  by_cases path : PriorReach h (parent h) (9*parent h-1)
  · exact path.realize earlier
  · exact forest h ⟨active,path⟩

theorem PriorReach.label {h x y : ℕ} {P : ℕ → Prop} (path : PriorReach h x y)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (good : ∀ k, Active k → Earlier k h → Q P (parent k)) : P x ↔ P y := by
  induction path with
  | orbit m => exact TriplingRankWall.meets_label inv m
  | @edge k active prior => exact good k active prior
  | reverse _ ih => exact ih.symm
  | append _ _ first second => exact first.trans second

/-- A disconnected prior graph supplies an invariant separating label.
The prior comparison constraints alone force exactly its finite paths. -/
theorem priorReach_iff_labels {h x y : ℕ} :
    PriorReach h x y ↔
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ k, Active k → Earlier k h → Q P (parent k)) → (P x ↔ P y) := by
  refine ⟨fun p _ inv good => p.label inv good, ?_⟩
  intro all
  let P := PriorReach h x
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    have step : PriorReach h n (shortcutStep n) := .orbit ⟨1, 0, rfl⟩
    exact ⟨fun reached => .append reached step, fun reached => .append reached (.reverse step)⟩
  have good (k : ℕ) (active : Active k) (prior : Earlier k h) : Q P (parent k) := by
    change P (parent k) ↔ P (9*parent k-1)
    have edge : PriorReach h (parent k) (9*parent k-1) := .edge active prior
    exact ⟨fun reached => .append reached edge, fun reached => .append reached (.reverse edge)⟩
  exact (all P inv good).mp (.orbit (meets_refl x))

private theorem earlier_le {k h : ℕ} (prior : Earlier k h) :
    weight (parent k) ≤ weight (parent h) := by
  rcases prior with lt | ⟨eq,_⟩
  · exact Nat.le_of_lt lt
  · exact Nat.le_of_eq eq

/-- The original Batch callback can be checked just on the forest edges,
retaining exactly its original Below hypothesis. -/
theorem remaining_iff_forest_callbacks {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ ∀ h, ForestEdge h → Below weight P (parent h) → Q P (parent h) := by
  constructor
  · rintro all h ⟨⟨guard,callback,unpaid,uncovered⟩,_⟩ below
    exact all h guard callback unpaid uncovered below
  · intro forest
    have all : ∀ h, Active h → Below weight P (parent h) → Q P (parent h) := by
      apply induction_on_active
      intro h active earlier below
      by_cases path : PriorReach h (parent h) (9*parent h-1)
      · apply path.label inv
        intro k eligible prior
        exact earlier k eligible prior (fun c pos row lt =>
          below c pos row (Nat.lt_of_lt_of_le lt (earlier_le prior)))
      · exact forest h ⟨active,path⟩ below
    intro h guard callback unpaid uncovered below
    exact all h ⟨guard,callback,unpaid,uncovered⟩ below

theorem remaining_of_forest {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (forest : ∀ h, ForestEdge h → ArmsMeet h) : Remaining P := by
  intro h guard callback unpaid uncovered _
  exact TriplingRankWall.meets_label inv (all_active_meet forest h ⟨guard,callback,unpaid,uncovered⟩)

theorem collatz_iff_forest_meets :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ ∀ h, ForestEdge h → ArmsMeet h := by
  refine ⟨fun all h _ => TriplingRankWall.meets_of_collatz all (parent h) (by unfold parent; omega), ?_⟩
  intro forest
  exact Row314BatchSeedCriterion.collatz_iff.mpr (remaining_of_forest invariant forest)

theorem open_steps_iff_forest_meets :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ h, ForestEdge h → ArmsMeet h :=
  Row314BatchSeedCriterion.open_steps_iff.trans
    (Row314BatchSeedCriterion.collatz_iff.symm.trans collatz_iff_forest_meets)

#print axioms priorReach_iff_labels
#print axioms remaining_iff_forest_callbacks
#print axioms collatz_iff_forest_meets
#print axioms open_steps_iff_forest_meets
end CollatzConjecture.Row314BatchOrbitForest
