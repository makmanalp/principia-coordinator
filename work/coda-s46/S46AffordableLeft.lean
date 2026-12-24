import Mathlib
import Collatz.Ledger.PowerPairedGapSite

/-!
# S46: a `U` is affordable iff its address is `left v` with `2^40 v ≤ m`

Part lean-d2ccb7daa54d (paper proof: n-87cdc0eb24 §1). For a `U` at address `d` with least
omission `m`:

* `U.affordable_iff_left`: `Affordable s ↔ ∃ v, 0 < v ∧ s.d = left v ∧ 2^40 v ≤ s.m`;
* `U.not_affordable_right`: at `right w` (`w > 0`) no `U` is affordable;
* `U.not_affordable_turn`: at `turn w` with `w > 0`, `4 ∤ w`, no `U` is affordable.

Forward: `U.pinned_iff`, then `Reverse.buyer` and the `Price` fields `pos`, `small`.
Backward: `U.affordable_iff` at `p = v`; the `Price.right` field is vacuous since
`left v ≠ right w`, and `¬ s.P (B v)` because `Q s.P (left v) ↔ (s.P (B v) ↔ s.P (A v))`
(`PowerCofactorJoins.first_iff`), `s.P (A v)` holds (`First.earlier`, `A v = 2^40 v - 1 < m`)
and `Q s.P s.d` fails (`Frame.fail`).
-/

namespace CollatzConjecture.PowerPairedGaps

open PowerCofactorJoins (A B left right turn)

/-- Left and right doors never coincide. -/
theorem s46_left_ne_right {v w : ℕ} (hv : 0 < v) (hw : 0 < w) : left v ≠ right w := by
  intro h
  unfold left right at h
  have e1 : 2 ^ 65 * v = 8 * (2 ^ 62 * v) := by ring
  have e2 : 2 ^ 65 * w = 8 * (2 ^ 62 * w) := by ring
  have ha : 0 < 2 ^ 62 * v := by positivity
  have hb : 0 < 2 ^ 62 * w := by positivity
  rw [e1, e2] at h
  generalize 2 ^ 62 * v = a at h ha
  generalize 2 ^ 62 * w = b at h hb
  omega

/-- A turn door equals a left door only if `9 w = 4 v`. -/
theorem s46_turn_eq_left {v w : ℕ} (hv : 0 < v) (hw : 0 < w) (h : turn w = left v) : 9 * w = 4 * v := by
  unfold turn left at h
  have e1 : 2 ^ 65 * v = 4 * (2 ^ 63 * v) := by ring
  have e2 : 2 ^ 63 * (9 * w) = 9 * (2 ^ 63 * w) := by ring
  have ha : 0 < 2 ^ 63 * v := by positivity
  have hb : 0 < 2 ^ 63 * w := by positivity
  rw [e1, e2] at h
  have key : 9 * (2 ^ 63 * w) = 4 * (2 ^ 63 * v) := by
    generalize 2 ^ 63 * v = a at h ha ⊢
    generalize 2 ^ 63 * w = b at h hb ⊢
    omega
  have key2 : 2 ^ 63 * (9 * w) = 2 ^ 63 * (4 * v) := by
    calc 2 ^ 63 * (9 * w) = 9 * (2 ^ 63 * w) := by ring
      _ = 4 * (2 ^ 63 * v) := key
      _ = 2 ^ 63 * (4 * v) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) key2

/-- **S46 affordability criterion.** -/
theorem U.affordable_iff_left {s : Data} (u : U s) :
    Affordable s ↔ ∃ v, 0 < v ∧ s.d = left v ∧ 2 ^ 40 * v ≤ s.m := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := u.pinned_iff.mp h
    exact ⟨q, hq.price.pos, hq.buyer, hq.price.small⟩
  · rintro ⟨v, hv, hd, hm⟩
    refine u.affordable_iff.mpr ⟨v, ⟨hv, hm, ?_⟩, ?_⟩
    · intro w hw he
      exact absurd (hd.symm.trans he) (s46_left_ne_right hv hw)
    · intro hB
      apply u.frame.fail
      rw [hd, PowerCofactorJoins.first_iff u.frame.inv hv]
      refine iff_of_true hB (u.frame.first.earlier (A v) ?_ ?_)
      · unfold A
        have h2 : 2 ≤ 2 ^ 40 * v :=
          le_trans (by norm_num : (2 : ℕ) ≤ 2 ^ 40) (Nat.le_mul_of_pos_right _ hv)
        generalize 2 ^ 40 * v = X at h2 ⊢
        omega
      · unfold A
        have h2 : 2 ≤ 2 ^ 40 * v :=
          le_trans (by norm_num : (2 : ℕ) ≤ 2 ^ 40) (Nat.le_mul_of_pos_right _ hv)
        generalize 2 ^ 40 * v = X at h2 hm ⊢
        omega

/-- At a right door no `U` is affordable. -/
theorem U.not_affordable_right {s : Data} (u : U s) {w : ℕ} (hw : 0 < w) (h : s.d = right w) :
    ¬ Affordable s := by
  rw [u.affordable_iff_left]
  rintro ⟨v, hv, hd, -⟩
  exact s46_left_ne_right hv hw (hd.symm.trans h)

/-- At `turn w` with `4 ∤ w` no `U` is affordable. -/
theorem U.not_affordable_turn {s : Data} (u : U s) {w : ℕ} (hw : 0 < w) (h4 : ¬ 4 ∣ w)
    (h : s.d = turn w) : ¬ Affordable s := by
  rw [u.affordable_iff_left]
  rintro ⟨v, hv, hd, -⟩
  have := s46_turn_eq_left hv hw (h.symm.trans hd)
  omega

end CollatzConjecture.PowerPairedGaps
