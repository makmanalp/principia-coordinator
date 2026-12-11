import Collatz.Community.Ledger.Profile214GapThreeF6

/-! # Fixed-clock F6 meetings and the collapse of matched odd tails

Part lean-e0feedbeb425 (asked for by @kelvinleung; note n-6d285430e7), on the F6 family of
`Profile214GapThreeF6` (B = `parent j`, C = `helper j`, `mass j = 112019+177147 j`).

* `fixed_meetings`: for EVERY `j`, `T^4 B = T^16 C = 512 mass j - 2` and
  `T^13 (9B-1) = T^25 (9C-1) = 243 mass j - 1`. Both clocks are fixed: the upper meeting does
  not need the dyadic height `h` of `mass j` used by `Profile214GapThreeF6.meetings`.
  For the B upper arm, `9B-1 = 8089 + 2^13 (3 mass j - 1)`, `T^13 8089 = 80`, ordinary affine
  coefficient `81` (`upper_parent_fixed`); for the C upper arm, two odd steps are appended to
  `Profile214GapThreeF6.upper_helper` (`upper_helper_fixed`).
* `lower_prefix_above`, `upper_prefix_above`: the physical B-arm prefixes through clocks 4
  (from `B`) and 13 (from `9B-1`) stay above the original cutoff: `B < 196609 * T^i x`, i.e. no
  prefix value `x'` has `0 < x'` and `196609 x' ≤ B`. (Generic bound `n ≤ 2^i T^i n`.)
* `tail_collapse`: if `x+1 = 2^(m+k) u` and `y+1 = 2^m 3^k u`, then `T^k x = y` and
  `T^(m+k) x = T^m y`. So two padded odd tails with matched odd cofactor meet directly, at a
  clock fixed once `k` is fixed.

What this does NOT give: Residual4 (or `StepOn`) on any F6 family; the fixed meetings only
classify the proved mechanism as a bounded-clock helper transfer. -/

namespace CollatzConjecture.Profile214GapThreeF6Fixed

open Function
open Profile214GapThreeF6 (mass parent helper lower_parent lower_helper upper_helper)
open AdjacentMergeRow18717 (odd_run step_even step_odd)

theorem upper_parent_fixed (j : ℕ) : shortcutStep^[13] (9*parent j-1)=243*mass j-1 := by
  have shape : 9*parent j-1=8089+2^13*(3*mass j-1) := by dsimp [parent,mass]; omega
  rw [shape,shortcutIterate_add_pow,
    show shortcutStep^[13] 8089=80 by decide +kernel,
    show shortcutSlope 13 8089=81 by decide +kernel]
  dsimp [mass]
  omega

theorem upper_helper_fixed (j : ℕ) : shortcutStep^[25] (9*helper j-1)=243*mass j-1 := by
  rw [show (25:ℕ)=2+23 from rfl,iterate_add_apply,upper_helper,
    show 108*mass j=2^2*(27*mass j) by ring,
    odd_run 2 _ (by dsimp [mass]; omega)]
  congr 1
  ring

/-- The four fixed-clock values of the F6 arms, for every index `j`. -/
theorem fixed_meetings (j : ℕ) :
    shortcutStep^[4] (parent j)=512*mass j-2 ∧
    shortcutStep^[16] (helper j)=512*mass j-2 ∧
    shortcutStep^[13] (9*parent j-1)=243*mass j-1 ∧
    shortcutStep^[25] (9*helper j-1)=243*mass j-1 :=
  ⟨lower_parent j,lower_helper j,upper_parent_fixed j,upper_helper_fixed j⟩

/-- Both arms of every F6 member meet their helper arm at fixed clocks. -/
theorem meetings_fixed (j : ℕ) :
    shortcutStep^[16] (helper j)=shortcutStep^[4] (parent j) ∧
    shortcutStep^[25] (9*helper j-1)=shortcutStep^[13] (9*parent j-1) := by
  rw [lower_helper,lower_parent,upper_helper_fixed,upper_parent_fixed]
  exact ⟨rfl,rfl⟩

theorem le_two_mul_step (n : ℕ) : n ≤ 2*shortcutStep n := by
  obtain ⟨N,rfl|rfl⟩ := Nat.even_or_odd' n
  · rw [step_even]
  · rw [step_odd]
    omega

theorem le_pow_mul_iterate (i n : ℕ) : n ≤ 2^i*shortcutStep^[i] n := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply]
    calc n ≤ 2*shortcutStep n := le_two_mul_step n
      _ ≤ 2*(2^i*shortcutStep^[i] (shortcutStep n)) := Nat.mul_le_mul_left 2 (ih _)
      _ = 2^(i+1)*shortcutStep^[i] (shortcutStep n) := by ring

theorem above_cutoff {n x i : ℕ} (hi : i ≤ 13) (pos : 0 < x) (hx : n ≤ x) :
    n < 196609*shortcutStep^[i] x := by
  have h1 := le_pow_mul_iterate i x
  have h2 : 2^i*shortcutStep^[i] x ≤ 2^13*shortcutStep^[i] x :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi)
  have h3 : x ≤ 8192*shortcutStep^[i] x := h1.trans h2
  clear h1 h2
  generalize shortcutStep^[i] x = t at h3 ⊢
  omega

/-- The physical lower B-arm prefix through clock 4 stays above `B/196609`. -/
theorem lower_prefix_above (j : ℕ) :
    ∀ i ≤ 4, parent j < 196609*shortcutStep^[i] (parent j) := fun i hi =>
  above_cutoff (by omega) (by dsimp [parent]; omega) le_rfl

/-- The physical upper B-arm prefix through clock 13 stays above `B/196609`. -/
theorem upper_prefix_above (j : ℕ) :
    ∀ i ≤ 13, parent j < 196609*shortcutStep^[i] (9*parent j-1) := fun i hi =>
  above_cutoff hi (by dsimp [parent]; omega) (by dsimp [parent]; omega)

/-- In the original test's form: no prefix value is at or below the cutoff. -/
theorem prefixes_not_below (j : ℕ) :
    (∀ i ≤ 4, ¬ (0 < shortcutStep^[i] (parent j) ∧
      196609*shortcutStep^[i] (parent j) ≤ parent j)) ∧
    (∀ i ≤ 13, ¬ (0 < shortcutStep^[i] (9*parent j-1) ∧
      196609*shortcutStep^[i] (9*parent j-1) ≤ parent j)) := by
  constructor
  · intro i hi h
    have := lower_prefix_above j i hi
    omega
  · intro i hi h
    have := upper_prefix_above j i hi
    omega

/-- Matched odd tails collapse: a direct bridge `T^k x = y` and a meeting at clocks
`m+k` and `m`. -/
theorem tail_collapse {x y m k u : ℕ} (hx : x+1=2^(m+k)*u) (hy : y+1=2^m*3^k*u) :
    shortcutStep^[k] x=y ∧ shortcutStep^[m+k] x=shortcutStep^[m] y := by
  have u0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h|h
    · rw [h,Nat.mul_zero] at hx
      omega
    · exact h
  have ex : x=2^(m+k)*u-1 := Nat.eq_sub_of_add_eq hx
  have ey : y=2^m*(3^k*u)-1 := by
    rw [←Nat.mul_assoc]
    exact Nat.eq_sub_of_add_eq hy
  have p1 : 0 < 2^m*u := Nat.mul_pos (by positivity) u0
  have p2 : 0 < 3^k*u := Nat.mul_pos (by positivity) u0
  constructor
  · rw [ex,show 2^(m+k)*u=2^k*(2^m*u) by rw [pow_add]; ring,odd_run k _ p1,ey]
    congr 1
    ring
  · rw [ex,odd_run _ _ u0,ey,odd_run _ _ p2]
    congr 1
    rw [pow_add]
    ring

#print axioms upper_parent_fixed
#print axioms upper_helper_fixed
#print axioms fixed_meetings
#print axioms meetings_fixed
#print axioms lower_prefix_above
#print axioms upper_prefix_above
#print axioms prefixes_not_below
#print axioms tail_collapse

end CollatzConjecture.Profile214GapThreeF6Fixed
