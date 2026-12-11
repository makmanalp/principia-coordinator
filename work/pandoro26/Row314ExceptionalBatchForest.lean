import Collatz.Community.Ledger.Row314CrossedBatchFrontier
import Collatz.Community.Ledger.Row314ExceptionalBatchFloor

/-!
# The fifteen exceptional Batch payments inside the selected-forest criterion

The fifteen whole ternary `w`-progressions of `Row314ExceptionalBatchFloor` (by @kelvinleung,
n-05d02c1803) pay `Q P (parent h)` under `Below` at the literal `Row314BatchPointed.weight` on the
exceptional phase `u = 2897+2916w`, which `Row314ExceptionalBatchFloor.outside_wide` shows lies
outside the older wide coverage.  Here their `Covered` guard is added to the newest same-Batch
criteria of `Row314CrossedBatchFrontier` (by @uimspeedrun): both `Remaining` (Paid guard, seed
mask, quarter children, wide mask, direct table) and the selected-forest `ForestRemaining`
(forest edge, quarter children, wide mask, direct table) keep all their old masks and gain one
more.  We also certify that the fifteen progressions are pairwise disjoint whole residue classes
of `w` and that their exact share of the `w` line is `3875/3^21 = 3875/10460353203`.
-/

namespace CollatzConjecture.Row314ExceptionalBatchForest

set_option maxRecDepth 10000

open Row314CommonRank (parent Guard Below Paid)
open Row314BatchPointed (weight Callback)
open ThreeLowPairRank (Q)
open Row314ExceptionalBatchFloor (cells parameter u)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-! ## Disjointness and exact share -/

private theorem class_data : ∀ j : Fin 3, ∀ i : Fin 5,
    (cells j i).seed < (cells j i).stride ∧ (cells j i).stride ∣ 3^21 := by decide +kernel

private theorem separated : ∀ j j' : Fin 3, ∀ i i' : Fin 5, (j,i) ≠ (j',i') →
    (cells j i).seed % Nat.gcd (cells j i).stride (cells j' i').stride ≠
      (cells j' i').seed % Nat.gcd (cells j i).stride (cells j' i').stride := by decide +kernel

/-- Each of the fifteen progressions is exactly one whole residue class of `w`. -/
theorem mem_class (j : Fin 3) (i : Fin 5) (w : ℕ) :
    (∃ v, w = parameter j i v) ↔ w % (cells j i).stride = (cells j i).seed := by
  have lt := (class_data j i).1
  constructor
  · rintro ⟨v,rfl⟩
    unfold parameter
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  · intro h
    refine ⟨w / (cells j i).stride, ?_⟩
    unfold parameter
    rw [← h]
    exact (Nat.mod_add_div w _).symm

private theorem mod_of_dvd {g s a v : ℕ} (d : g ∣ s) : (a + s * v) % g = a % g := by
  obtain ⟨m,rfl⟩ := d
  rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- The fifteen progressions are pairwise disjoint. -/
theorem disjoint {j j' : Fin 3} {i i' : Fin 5} {v v' : ℕ}
    (eq : parameter j i v = parameter j' i' v') : j = j' ∧ i = i' := by
  by_contra ne
  have ne' : (j,i) ≠ (j',i') := fun e => ne ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  apply separated j j' i i' ne'
  have a := mod_of_dvd (a := (cells j i).seed) (v := v)
    (Nat.gcd_dvd_left (cells j i).stride (cells j' i').stride)
  have b := mod_of_dvd (a := (cells j' i').seed) (v := v')
    (Nat.gcd_dvd_right (cells j i).stride (cells j' i').stride)
  unfold parameter at eq
  rw [← a, ← b, eq]

/-- Measured in residues modulo `3^21`, the fifteen classes contain exactly `3875` residues. -/
theorem residue_count : (∑ j : Fin 3, ∑ i : Fin 5, 3^21 / (cells j i).stride) = 3875 := by
  decide +kernel

/-- The exact relative share of the fifteen classes on the `w` line. -/
theorem share : (∑ j : Fin 3, ∑ i : Fin 5, (1 : ℚ) / (cells j i).stride) = 3875 / 10460353203 := by
  have each : ∀ j : Fin 3, ∀ i : Fin 5,
      (1 : ℚ) / (cells j i).stride = ((3^21 / (cells j i).stride : ℕ) : ℚ) / 10460353203 := by
    intro j i
    have d := (class_data j i).2
    have pos : (cells j i).stride ≠ 0 := by
      intro z; rw [z] at d; norm_num at d
    have spos : ((cells j i).stride : ℚ) ≠ 0 := by exact_mod_cast pos
    rw [Nat.cast_div d spos]
    push_cast
    first | (field_simp; norm_num) | field_simp
  simp only [each]
  rw [← Finset.sum_div, ← Finset.sum_div]
  congr 1
  have := congrArg (fun n : ℕ => (n : ℚ)) residue_count
  push_cast at this
  exact this

/-! ## The enlarged criteria -/

/-- The newest same-Batch criterion with the exceptional mask added. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬Row314BatchQuarterTransport.Child h → ¬Row314WideBatchFrontier.Covered h →
    ¬Row314CrossedBatchFrontier.Direct h → ¬Row314ExceptionalBatchFloor.Covered h →
    Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    Row314CrossedBatchFrontier.Remaining P ↔ Remaining P := by
  constructor
  · intro old h guard cb unpaid unseeded child wide direct _ below
    exact old h guard cb unpaid unseeded child wide direct below
  · intro rest h guard cb unpaid unseeded child wide direct below
    by_cases hit : Row314ExceptionalBatchFloor.Covered h
    · obtain ⟨j,i,v,rfl⟩ := hit
      exact Row314ExceptionalBatchFloor.paid inv j i v below
    · exact rest h guard cb unpaid unseeded child wide direct hit below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314CrossedBatchFrontier.open_steps_iff.trans (remaining_iff invariant)

/-- The selected-forest criterion with the exceptional mask added. -/
def ForestRemaining (P : ℕ → Prop) : Prop :=
  ∀ h, Row314BatchOrbitForest.ForestEdge h →
    ¬Row314BatchQuarterTransport.Child h → ¬Row314WideBatchFrontier.Covered h →
    ¬Row314CrossedBatchFrontier.Direct h → ¬Row314ExceptionalBatchFloor.Covered h →
    Below weight P (parent h) → Q P (parent h)

theorem forest_iff {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    Row314CrossedBatchFrontier.ForestRemaining P ↔ ForestRemaining P := by
  constructor
  · intro old h edge child wide direct _ below
    exact old h edge child wide direct below
  · intro rest h edge child wide direct below
    by_cases hit : Row314ExceptionalBatchFloor.Covered h
    · obtain ⟨j,i,v,rfl⟩ := hit
      exact Row314ExceptionalBatchFloor.paid inv j i v below
    · exact rest h edge child wide direct hit below

theorem open_steps_iff_forest :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ForestRemaining ReachesOne :=
  Row314CrossedBatchFrontier.open_steps_iff_forest.trans (forest_iff invariant)

/-- On the exceptional phase the new mask is genuinely outside the old wide mask. -/
theorem covered_outside_wide {h : ℕ} (hit : Row314ExceptionalBatchFloor.Covered h) :
    ¬Row314WideBatchFrontier.Covered h := by
  obtain ⟨j,i,v,rfl⟩ := hit
  exact Row314ExceptionalBatchFloor.outside_wide _

#print axioms mem_class
#print axioms disjoint
#print axioms residue_count
#print axioms share
#print axioms open_steps_iff
#print axioms open_steps_iff_forest
#print axioms covered_outside_wide
end CollatzConjecture.Row314ExceptionalBatchForest
