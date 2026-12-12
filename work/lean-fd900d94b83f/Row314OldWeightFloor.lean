import Collatz.Community.Ledger.Row314PrepaidFrontier
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.RayFortyClass1841

/-!
# The original wallet never prices a number below itself

For `old = Row314CrossedFloorBatchCriterion.weight` (= `Row314PrepaidFrontier.old`) we prove
`∀ c, 0 < c → c % 9 = 1 → c ≤ old c`; in fact `c ≤ old c` for every `c`, with no hypothesis.
The same holds for every extra-discount predicate (`RayFortyClass1841.cost extra`, i.e. `Row314CostedPointed.weight` at any `Extra`) and for the
retained stock `Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale`.

Proof: every layer of the price tower is a positive multiple of the layer below. At the bottom,
`TriplingNineStackedThree.rank b` is `weight (tier b) * b` or `weight 5 * (152 * b)`, both `≥ b`.
`ThreeHeightSixRank.W` is `cap * rank` off the bottom rows (`off_price`) and `≥ b` on them
(`ThreeLowPairRank.old_floor`); the row-303 factor, the row-224/314 coefficients, the subset
fee (`1` or `K * fee`, with `fee > 0`) are all positive. So no sub-physical helper
(`old c < c`) exists at the original rank. Part lean-fd900d94b83f.
-/
namespace CollatzConjecture.Row314OldWeightFloor
open private off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private old_floor from Collatz.Community.Ledger.ThreeLowPairRank
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
set_option exponentiation.threshold 10000
set_option maxRecDepth 60000

private theorem scale_pos : 0 < ThreeRow224Closed.scale := by decide +kernel
private theorem ceiling_pos : 0 < Row314TariffBottom.ceiling Row314FootRank.high := by decide +kernel

theorem le_rank (b : ℕ) : b ≤ TriplingNineStackedThree.rank b := by
  unfold TriplingNineStackedThree.rank
  split
  · have w : 0 < TriplingNineStackedThree.weight (TriplingNineStackedThree.tier b) := by
      unfold TriplingNineStackedThree.tier
      split_ifs <;> decide +kernel
    exact Nat.le_mul_of_pos_left _ w
  · have w : 0 < TriplingNineStackedThree.weight 5 := by decide +kernel
    exact (Nat.le_mul_of_pos_left b (by decide : 0 < 152)).trans (Nat.le_mul_of_pos_left _ w)

theorem le_six (b : ℕ) : b ≤ ThreeHeightSixRank.W b := by
  by_cases hb : TriplingNineStackedThree.Bottom b
  · exact old_floor b hb
  · rw [off_price b hb]
    exact (le_rank b).trans (Nat.le_mul_of_pos_left _ (by decide +kernel))

theorem le_303 (b : ℕ) : b ≤ ThreeRow303Closed.weight b := by
  have fpos : 0 < ThreeLowPairRank.factor ThreeRow303Closed.budget b := by
    classical
    unfold ThreeLowPairRank.factor
    split_ifs <;> decide
  show b ≤ ThreeLowPairRank.factor ThreeRow303Closed.budget b * ThreeHeightSixRank.W b
  exact (le_six b).trans (Nat.le_mul_of_pos_left _ fpos)

theorem le_W224 {price : ℕ → ℕ} {ceiling : ℕ} (pp : ∀ b, 0 < price b) (cp : 0 < ceiling)
    (b : ℕ) : b ≤ ThreeRow224Price.W price ceiling b := by
  by_cases live : ThreeRow224Price.Live b
  · rw [ThreeRow224Price.at_live live]
    exact Nat.le_mul_of_pos_left _ (pp b)
  · have e : ThreeRow224Price.W price ceiling b = ceiling * ThreeRow303Closed.weight b := by
      unfold ThreeRow224Price.W
      exact if_neg live
    rw [e]
    exact (le_303 b).trans (Nat.le_mul_of_pos_left _ cp)

theorem le_price314 {L : ℕ} {price : ℕ → ℕ} {multiplier : ℕ} (lp : 0 < L)
    (mp : 0 < multiplier) (pp : ∀ b, 0 < price b) (b : ℕ) :
    b ≤ ThreeRow314Price.weight L price multiplier b := by
  apply le_W224 _ (Nat.mul_pos mp (Nat.pow_pos lp))
  intro c
  unfold ThreeRow314Price.coefficient
  split
  · exact pp c
  · exact Nat.mul_pos mp (Nat.pow_pos lp)

theorem le_subsetWeight {cheap : ℕ → Prop} {inst : DecidablePred cheap} {L C K : ℕ} {fee : ℕ → ℕ}
    (lp : 0 < L) (cp : 0 < C) (kp : 0 < K) (fp : ∀ b, 0 < fee b) (b : ℕ) :
    b ≤ Row314OwnTwoLift.subsetWeight cheap L fee C K b := by
  apply le_price314 lp (Nat.mul_pos kp cp)
  intro c
  unfold Row314OwnTwoLift.subsetFee
  split
  · exact Nat.one_pos
  · exact Nat.mul_pos kp (fp c)

/-- Every extra-discount cost is at least the number itself (Mark or retained alike). -/
theorem le_cost (extra : ℕ → Prop) (b : ℕ) : b ≤ RayFortyClass1841.cost extra b :=
  le_subsetWeight scale_pos ceiling_pos (Nat.succ_pos _) positive b

/-- The retained stock is at least the number itself. -/
theorem le_stock (b : ℕ) : b ≤ Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale b :=
  le_price314 scale_pos ceiling_pos positive b

/-- The part's statement: no sub-physical helper at the original rank. -/
theorem old_ge (c : ℕ) (_ : 0 < c) (_ : c % 9 = 1) :
    c ≤ Row314CrossedFloorBatchCriterion.weight c :=
  le_cost _ c

theorem old_ge_all (c : ℕ) : c ≤ Row314PrepaidFrontier.old c := le_cost _ c

#print axioms le_cost
#print axioms le_stock
#print axioms old_ge
#print axioms old_ge_all
end CollatzConjecture.Row314OldWeightFloor
