import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CollatzConjecture.PhaseSixCoverageBlocks

inductive ChoiceTree where
  | leaf (representatives : ℕ)
  | forced (next : ChoiceTree)
  | split (left right : ChoiceTree)

namespace ChoiceTree

def count : ChoiceTree → ℕ
  | leaf representatives => representatives
  | forced next => next.count
  | split left right => left.count + right.count

def AllLeaves : ChoiceTree → (ℕ → ℕ → Prop) → Prop
  | leaf representatives, test => test 0 representatives
  | forced next, test => next.AllLeaves test
  | split left right, test =>
    left.AllLeaves (fun splits reps => test (splits + 1) reps) ∧
    right.AllLeaves (fun splits reps => test (splits + 1) reps)

theorem pow_le_count (tree : ChoiceTree) (exponent : ℕ)
    (h : tree.AllLeaves (fun splits reps => 2 ^ (exponent - splits) ≤ reps)) :
    2 ^ exponent ≤ tree.count := by
  induction tree generalizing exponent with
  | leaf reps =>
    simpa [AllLeaves, count] using h
  | forced next ih =>
    exact ih exponent h
  | split left right ihLeft ihRight =>
    obtain ⟨hLeft, hRight⟩ := h
    have l := ihLeft (exponent - 1) (by
      simpa only [Nat.sub_sub, Nat.add_comm 1] using hLeft)
    have r := ihRight (exponent - 1) (by
      simpa only [Nat.sub_sub, Nat.add_comm 1] using hRight)
    change 2 ^ exponent ≤ left.count + right.count
    cases exponent with
    | zero => simp at l ⊢; omega
    | succ n =>
      simp only [Nat.add_one_sub_one] at l r
      rw [pow_succ]
      omega

end ChoiceTree

/-- Dividing the available bits between the remaining free bits and the
previous binary splits gives enough representatives at every stop. -/
theorem stop_leaf_slack {h H d v w b e : ℕ} (hw : w = d + v) (pos : 0 < w)
    (reached : h ≤ w * b) (budget : w ≤ H + 1)
    (stop : w * b < h + w ∨
      ∃ score, w * (b - 1) ≤ score + e ∧ score + H < h ∧ 0 < b) :
    d * b + v * h / w ≤ h + e + d := by
  have quot := Nat.div_mul_le_self (v * h) w
  rcases stop with early | ⟨score, earlier, low, bpos⟩
  · apply Nat.le_of_mul_le_mul_right _ pos
    have hd := Nat.mul_le_mul_left d early.le
    calc
      (d * b + v * h / w) * w = d * (w * b) + (v * h / w) * w := by ring
      _ ≤ d * (h + w) + v * h := Nat.add_le_add hd quot
      _ = (h + d) * w := by rw [hw]; ring
      _ ≤ (h + e + d) * w := Nat.mul_le_mul_right _ (by omega)
  · have hq : v * h / w ≤ v * b := by
      apply Nat.le_of_mul_le_mul_right _ pos
      exact quot.trans (by
        calc
          v * h ≤ v * (w * b) := Nat.mul_le_mul_left _ reached
          _ = (v * b) * w := by ring)
    have step : w * b = w * (b - 1) + w := by
      calc
        _ = w * ((b - 1) + 1) := congrArg (fun x => w * x) (by omega)
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    have expand : w * b = d * b + v * b := by rw [hw, Nat.add_mul]
    omega

theorem block_65_19 : (2 : ℕ)^103 ≤ 3^65 := by norm_num

theorem block_106_31 : (2 : ℕ)^168 ≤ 3^106 := by norm_num

set_option exponentiation.threshold 600 in
theorem block_359_105 : (2 : ℕ)^569 ≤ 3^359 := by norm_num

#print axioms ChoiceTree.pow_le_count
#print axioms stop_leaf_slack
#print axioms block_65_19
#print axioms block_106_31
#print axioms block_359_105

end CollatzConjecture.PhaseSixCoverageBlocks
