import Collatz.Community.Ledger.TriplingNineStackedThree

/-!
# One self-similar leaf of the bottom row 224 at the stacked rank

For `b = 2836 + 18432 k` (so `b ≡ 244 mod 288`, row 224 of `TriplingNineStackedThree`) the
comparison at `b` is equivalent, by shortcut steps only, to the comparison at the smaller
row-224 parent `c = 532 + 3456 k = T^4 b`:
`T^4 b = c` and `T^11 (9b-1) = T^7 (9c-1) = 1010 + 6561 k`.
Since `rank c = c < b = rank b`, the bottom callback of `TriplingNineStackedThree` holds on this
class (density `1/64` of row 224) from agreement below alone.
-/

namespace CollatzConjecture.TriplingStackedLeaf224

private theorem step_eq (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl
private theorem sE {n m : ℕ} (h : n = 2 * m) : shortcutStep n = m := by
  rw [step_eq, if_pos (show Even n by rw [Nat.even_iff]; omega)]; omega
private theorem sO {n m : ℕ} (h : 2 * m = 3 * n + 1) : shortcutStep n = m := by
  rw [step_eq, if_neg (show ¬ Even n by rw [Nat.even_iff]; omega)]; omega

/-- The leaf: the row-224 comparison at `2836 + 18432 k` is the row-224 comparison at
`532 + 3456 k`, for every shortcut-invariant `P`. -/
theorem leaf_comparison {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (2836 + 18432 * k) ↔ P (9 * (2836 + 18432 * k) - 1)) ↔
      (P (532 + 3456 * k) ↔ P (9 * (532 + 3456 * k) - 1)) := by
  have e : ∀ x y, shortcutStep x = y → (P x ↔ P y) := fun x y h => by rw [← h]; exact hp x
  have hb : P (2836 + 18432 * k) ↔ P (532 + 3456 * k) :=
    (e _ _ (sE (m := 1418 + 9216 * k) (by omega))).trans <|
    (e _ _ (sE (m := 709 + 4608 * k) (by omega))).trans <|
    (e _ _ (sO (m := 1064 + 6912 * k) (by omega))).trans <|
    (e _ _ (sE (m := 532 + 3456 * k) (by omega)))
  have hB : P (9 * (2836 + 18432 * k) - 1) ↔ P (1010 + 6561 * k) := by
    rw [show 9 * (2836 + 18432 * k) - 1 = 25523 + 165888 * k by omega]
    exact (e _ _ (sO (m := 38285 + 248832 * k) (by omega))).trans <|
      (e _ _ (sO (m := 57428 + 373248 * k) (by omega))).trans <|
      (e _ _ (sE (m := 28714 + 186624 * k) (by omega))).trans <|
      (e _ _ (sE (m := 14357 + 93312 * k) (by omega))).trans <|
      (e _ _ (sO (m := 21536 + 139968 * k) (by omega))).trans <|
      (e _ _ (sE (m := 10768 + 69984 * k) (by omega))).trans <|
      (e _ _ (sE (m := 5384 + 34992 * k) (by omega))).trans <|
      (e _ _ (sE (m := 2692 + 17496 * k) (by omega))).trans <|
      (e _ _ (sE (m := 1346 + 8748 * k) (by omega))).trans <|
      (e _ _ (sE (m := 673 + 4374 * k) (by omega))).trans <|
      (e _ _ (sO (m := 1010 + 6561 * k) (by omega)))
  have hC : P (9 * (532 + 3456 * k) - 1) ↔ P (1010 + 6561 * k) := by
    rw [show 9 * (532 + 3456 * k) - 1 = 4787 + 31104 * k by omega]
    exact (e _ _ (sO (m := 7181 + 46656 * k) (by omega))).trans <|
      (e _ _ (sO (m := 10772 + 69984 * k) (by omega))).trans <|
      (e _ _ (sE (m := 5386 + 34992 * k) (by omega))).trans <|
      (e _ _ (sE (m := 2693 + 17496 * k) (by omega))).trans <|
      (e _ _ (sO (m := 4040 + 26244 * k) (by omega))).trans <|
      (e _ _ (sE (m := 2020 + 13122 * k) (by omega))).trans <|
      (e _ _ (sE (m := 1010 + 6561 * k) (by omega)))
  rw [hb, hB, hC]

open TriplingNineStackedThree in
private theorem rank_eq (n : ℕ) :
    rank n = if Free n then weight (tier n) * n else weight 5 * (152 * n) := rfl
open TriplingNineStackedThree in
private theorem tier_eq (n : ℕ) : tier n =
    (if n%144=10 then 5 else if n%144=46 then 4 else if n%288=118 then 3 else
      if n%576=568 then 2 else if n%576=460 then 1 else 0) := rfl
open TriplingNineStackedThree in
private theorem weight_zero : weight 0 = 1 := rfl

open TriplingNineStackedThree in
private theorem free9_mod (n : ℕ) : Free9 (n%576) ↔ Free9 n := by
  have divs : TriplingClockTwoNine.marks.all (fun c => decide (c.1 ∣ 576)) = true := by decide
  constructor
  · intro h c hc
    simpa only [Nat.mod_mod_of_dvd n (of_decide_eq_true (List.all_eq_true.mp divs c hc))] using h c hc
  · intro h c hc
    simpa only [Nat.mod_mod_of_dvd n (of_decide_eq_true (List.all_eq_true.mp divs c hc))] using h c hc

open TriplingNineStackedThree in
/-- Every row-224 number (`≡ 244 mod 288`) is free of tier zero, so its stacked rank is itself. -/
theorem rank_row224 (n : ℕ) (h : n % 288 = 244) : rank n = n := by
  have f9 : Free9 n := by
    rw [← free9_mod]
    rcases (show n % 576 = 244 ∨ n % 576 = 532 by omega) with h' | h'
    · rw [h']; decide
    · rw [h']; decide
  have hf : Free n := ⟨f9, by omega⟩
  have ht : tier n = 0 := by
    rw [tier_eq, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
  rw [rank_eq, if_pos hf, ht, weight_zero, Nat.one_mul]

/-- The bottom callback of `TriplingNineStackedThree` holds on `b = 2836 + 18432 k`
(density `1/64` of row 224) from ranked agreement below alone. -/
theorem callback_leaf {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (2836 + 18432 * k)) :
    P (2836 + 18432 * k) ↔ P (9 * (2836 + 18432 * k) - 1) := by
  rw [leaf_comparison hp k]
  apply below (532 + 3456 * k) (by omega) (by omega)
  rw [rank_row224 _ (by omega), rank_row224 _ (by omega)]
  omega

#print axioms callback_leaf
end CollatzConjecture.TriplingStackedLeaf224
