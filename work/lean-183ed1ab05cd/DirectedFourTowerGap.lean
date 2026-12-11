import Collatz.Community.Ledger.EvenFourTowerGap
import Mathlib

/-!
# How much of a four-grade return follows from its forward direction

The ordinary traces in EvenFourTowerGap turn the forward four-grade
assumption into a seven-grade downward implication above height fifteen.
Four upward and seven downward steps then give both directions of each
adjacent comparison at all those heights. The equivalence at height two
needs reverse four-grade comparisons only at the stated low even indices.
-/

namespace CollatzConjecture.DirectedFourTowerGap

open EvenFourTowerGap (BinaryFour)
open private start from Collatz.Community.Ledger.EvenFourTowerGap
open private F swapFactors from Collatz.Community.Ledger.DeepTowerJumpTwo

def Forward (P : ℕ → Prop) : Prop := ∀ u : ℕ, 0 < u → P (4*u-1) → P (64*u-1)

private abbrev AtHeight (P : ℕ → Prop) (w h : ℕ) := P (2^h*w-1)

private theorem up {P : ℕ → Prop} (fwd : Forward P) {w h : ℕ} (wp : 0 < w)
    (floor : 2 ≤ h) : AtHeight P w h → AtHeight P w (h+4) := by
  have step := fwd (2^(h-2)*w) (by positivity)
  have small : 4*(2^(h-2)*w)=2^h*w := by
    rw [←show (2:ℕ)^2=4 by decide,←Nat.mul_assoc,←pow_add,show 2+(h-2)=h by omega]
  have big : 64*(2^(h-2)*w)=2^(h+4)*w := by
    rw [←show (2:ℕ)^6=64 by decide,←Nat.mul_assoc,←pow_add,show 6+(h-2)=h+4 by omega]
  simpa only [small,big] using step

/-- A single application of the forward rule, with ordinary traces before
and after, gives the downward transition from height 22 to 15. -/
theorem down_seven {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    {w h : ℕ} (wp : 0 < w) (floor : 15 ≤ h) :
    AtHeight P w (h+7) → AtHeight P w h := by
  let u := 2^(h-15)*w
  have pu : 0 < u := by dsimp [u];positivity
  obtain ⟨upper,lower⟩ := EvenFourTowerGap.traces pu
  have left := OneFamilyChainEndToEnd.label_iterate inv 11 (4*start u-1)
  have right := OneFamilyChainEndToEnd.label_iterate inv 34 (64*start u-1)
  rw [lower] at left
  rw [upper] at right
  have lo := swapFactors inv 3 (2^19*u) (by positivity)
  have hi := swapFactors inv 15 u pu
  rw [show 2^3*(2^19*u)=2^22*u by ring,show 3^3*(2^19*u)=2^19*3^3*u by ring] at lo
  have transfer : P (2^22*u-1) → P (2^15*u-1) := fun l =>
    hi.mpr (right.mp (fwd _ (by unfold start;omega) (left.mpr (lo.mp l))))
  have small : 2^15*u=2^h*w := by
    change 2^15*(2^(h-15)*w)=_
    rw [←Nat.mul_assoc,←pow_add,show 15+(h-15)=h by omega]
  have big : 2^22*u=2^(h+7)*w := by
    change 2^22*(2^(h-15)*w)=_
    rw [←Nat.mul_assoc,←pow_add,show 22+(h-15)=h+7 by omega]
  simpa only [big,small] using transfer

/-- Every adjacent comparison, in both directions, at heights at least
fifteen follows from the directed rule alone. -/
theorem adjacent_high {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fwd : Forward P) {w h : ℕ} (wp : 0 < w) (floor : 15 ≤ h) :
    AtHeight P w h ↔ AtHeight P w (h+1) := by
  have rise (j : ℕ) (hj : 2 ≤ j) := @up P fwd w j wp hj
  have fall (j : ℕ) (hj : 15 ≤ j) := @down_seven P inv fwd w j wp hj
  constructor
  · intro x
    exact fall (h+1) (by omega) (rise (h+4) (by omega) (rise h (by omega) x))
  · intro x
    have a := rise (h+1) (by omega) x
    have b := rise (h+5) (by omega) a
    have c := rise (h+9) (by omega) b
    have d := rise (h+13) (by omega) c
    have e := rise (h+17) (by omega) d
    exact fall h floor (fall (h+7) (by omega) (fall (h+14) (by omega) e))

theorem all_high {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fwd : Forward P) {w h : ℕ} (wp : 0 < w) (floor : 15 ≤ h) (d : ℕ) :
    AtHeight P w h ↔ AtHeight P w (h+d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih.trans (adjacent_high inv fwd wp (by omega))

/-- The remaining reverse rule only mentions even binary indices below
valuation thirteen. Odd indices and multiples of 8192 need no reverse test. -/
def LowReverse (P : ℕ → Prop) : Prop :=
  ∀ v : ℕ, 0 < v → 2 ∣ v → ¬8192 ∣ v → P (64*v-1) → P (4*v-1)

private theorem reverse_even {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fwd : Forward P) (low : LowReverse P) {v : ℕ} (vp : 0 < v) (even : 2 ∣ v) :
    P (64*v-1) → P (4*v-1) := by
  by_cases huge : 8192 ∣ v
  · obtain ⟨w,rfl⟩ := huge
    have h := all_high inv fwd (w:=w) (h:=15) (by omega) (by omega) 4
    change (P (32768*w-1) ↔ P (524288*w-1)) at h
    simpa only [←Nat.mul_assoc] using h.mpr
  · exact low v vp even huge

/-- A directional low-height criterion, for the actual convergence label. -/
theorem collatz_iff_directed_with_low_return :
    (∀ n, 0 < n → ReachesOne n) ↔ Forward ReachesOne ∧ LowReverse ReachesOne := by
  constructor
  · intro all
    exact ⟨fun v vp _ => all _ (by omega),fun v vp _ _ _ => all _ (by omega)⟩
  · rintro ⟨fwd,low⟩
    apply DeepTowerJumpTwo.collatz_iff_append_one.mpr
    intro w wp x
    have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
    have rev (v : ℕ) (vp : 0 < v) (even : 2 ∣ v) := reverse_even inv fwd low vp even
    have f (k : ℕ) (hk : 2 ≤ k) := @up ReachesOne fwd w k wp hk
    have a := f 2 (by decide) x
    have b := f 6 (by decide) a
    have c := f 10 (by decide) b
    have d := f 14 (by decide) c
    have e := f 18 (by decide) d
    have high := @down_seven ReachesOne inv fwd w 15 wp (by decide) e
    have r1 := rev (512*w) (by omega) (by omega)
    have r2 := rev (32*w) (by omega) (by omega)
    have r3 := rev (2*w) (by omega) (by omega)
    simp only [←Nat.mul_assoc] at r1 r2 r3
    exact r3 (r2 (r1 high))

#print axioms adjacent_high
#print axioms collatz_iff_directed_with_low_return

end CollatzConjecture.DirectedFourTowerGap
