import Collatz.Community.Ledger.SameCofactorCashTwentyOneMerge

/-! # Tower-21 family: equal-clock arm merges on explicit classes in cells 7, 9, 10, 15

Pandoro157 (backlog #324, proposal prop-82cb65eac190). Classes from Dingus132, note n-f51c51e64e §4 (`famap.py`), constants
recomputed and replayed in `work/merge-classes/consts.py`.

For `B = 10+144k` with `243k+17 = 2^h·w` and `3^m·w ≡ R (mod 2^s)`, `m = (h-2)/2`, the class fixes `k`
mod `2^(h+s)`, and the two arms are one affine word each of `n = h+4+s` letters with the same output:
`T^n(B) = T^n(9B-1)`. Hence `Q P B` with no `Below` and no cash constant.

| h | m | s | n | R |
|---|---|---|---|---|
| 7 | 2 | 24 | 35 | 15077155 |
| 9 | 3 | 24 | 37 | 16210123 |
| 10 | 4 | 24 | 38 | 13908171 |
| 15 | 6 | 52 | 71 | 62793962168989 |

These are instances on single residue classes (each about 2^(-s) of its cell): `StepOnS` is not reduced. -/

namespace CollatzConjecture.TowerMergeClassesLow

open TriplingOneFamilySparseRequests SameCofactorCashTwentyOne SameCofactorCashTwentyOneShallow
  SameCofactorCashTwentyOneMerge

/-- Cell `h = 7`: the arms merge after `35` shortcut steps on the whole class. -/
theorem merge_7 (w k : ℕ) (cell : 243*k + 17 = 2^7 * w)
    (cls : (3^2 * w) % 2^24 = 15077155) :
    shortcutStep^[35] (10 + 144*k) = shortcutStep^[35] (9*(10 + 144*k) - 1) :=
  merge_of_words 35 k (2^7*2^24) 969066645 58275380 129140163
    (k_class_gen k w 10995915 969066645 (2^7) (2^24) cell
      (w_class (3^2) w 15077155 14913081 10995915 (2^24) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem q_7 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^7 * w) (cls : (3^2 * w) % 2^24 = 15077155) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  move hp (merge_7 w k cell cls)

/-- Cell `h = 9`: the arms merge after `37` shortcut steps on the whole class. -/
theorem merge_9 (w k : ℕ) (cell : 243*k + 17 = 2^9 * w)
    (cls : (3^3 * w) % 2^24 = 16210123) :
    shortcutStep^[37] (10 + 144*k) = shortcutStep^[37] (9*(10 + 144*k) - 1) :=
  merge_of_words 37 k (2^9*2^24) 121715221 49406051 3486784401
    (k_class_gen k w 7435537 121715221 (2^9) (2^24) cell
      (w_class (3^3) w 16210123 4971027 7435537 (2^24) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem q_9 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^9 * w) (cls : (3^3 * w) % 2^24 = 16210123) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  move hp (merge_9 w k cell cls)

/-- Cell `h = 10`: the arms merge after `38` shortcut steps on the whole class. -/
theorem merge_10 (w k : ℕ) (cell : 243*k + 17 = 2^10 * w)
    (cls : (3^4 * w) % 2^24 = 13908171) :
    shortcutStep^[38] (10 + 144*k) = shortcutStep^[38] (9*(10 + 144*k) - 1) :=
  merge_of_words 38 k (2^10*2^24) 16934455317 10310927402 10460353203
    (k_class_gen k w 8871003 16934455317 (2^10) (2^24) cell
      (w_class (3^4) w 13908171 1657009 8871003 (2^24) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem q_10 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^10 * w) (cls : (3^4 * w) % 2^24 = 13908171) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  move hp (merge_10 w k cell cls)

/-- Cell `h = 15`: the arms merge after `71` shortcut steps on the whole class. -/
theorem merge_15 (w k : ℕ) (cell : 243*k + 17 = 2^15 * w)
    (cls : (3^6 * w) % 2^52 = 62793962168989) :
    shortcutStep^[71] (10 + 144*k) = shortcutStep^[71] (9*(10 + 144*k) - 1) :=
  merge_of_words 71 k (2^15*2^52) 109930514439229858837 27169396661962397675 36472996377170786403
    (k_class_gen k w 68041687055205 109930514439229858837 (2^15) (2^52) cell
      (w_class (3^6) w 62793962168989 475688849530217 68041687055205 (2^52) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem q_15 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^15 * w) (cls : (3^6 * w) % 2^52 = 62793962168989) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  move hp (merge_15 w k cell cls)

end CollatzConjecture.TowerMergeClassesLow
