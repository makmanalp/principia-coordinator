import Collatz.Community.Ledger.OneFamilyBoundedRank

/-!
# The tower jump over every crest is the Collatz conjecture

For odd `w` the tower values `3^g w - 1` pair up: `3^g w - 1` and `3^(g+1) w - 1` have the same second
shortcut iterate when `3^g w = 3 mod 4` (`fork_core`). The open step is the jump at a crest
`c = 3^g w = 1 mod 4`, from `c - 1` to `3 c - 1`; after two shortcut steps on each side it is the
adjacent-crest link `P y → P (9 y + 2)`, `c = 4 y + 1`. The walled shells of the bottom rows 224, 303,
314 at the original Three rank, the Mersenne ray of profile (2;1,4) and `SecondaryComparisonForms`
all end in instances of this jump.

This file decides the strength of the jump over its full parameter set: it is the conjecture.

* `label_of_crest_link`: a shortcut-invariant label with `P 1` and `P y → P (9 y + 2)` for every
  positive `y` holds at every positive integer. Strong induction: `n = 5 mod 6` has the smaller
  predecessor `(2 n - 1) / 3`; `n = 1 mod 6` has `shortcutStep n = 9 y + 2`, `y = (n - 1) / 6`;
  `n = 3 mod 6` has `9 (2 (n / 3)) + 2 = 6 n + 2`, whose second iterate is `shortcutStep n`.
* `collatz_iff_crest_link`, `collatz_iff_tower_jump`: the same at `ReachesOne`.

No comparison is proved here. The statement says that a proof of the jump that is uniform in `c` is a
proof of the conjecture, so only a sub-family of crests can be a smaller statement.
-/

namespace CollatzConjecture.TowerJumpIsCollatz
open Function

theorem ss_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [if_pos (Nat.even_iff.mpr h)]

theorem ss_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]

/-- **The crest link carries the whole induction.** A shortcut-invariant label that holds at `1` and
passes from `y` to `9 y + 2` for every positive `y` holds at every positive integer. -/
theorem label_of_crest_link {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h1 : P 1)
    (h : ∀ y, 0 < y → P y → P (9 * y + 2)) : ∀ n, 0 < n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have e : n = 1 := by omega
      rw [e]; exact h1
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · have e : shortcutStep n = n / 2 := ss_even n he
        have hh : P (n / 2) := ih (n / 2) (by omega) (by omega)
        rw [← e] at hh
        exact (hp n).mpr hh
      · have h6 : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by omega
        rcases h6 with c | c | c
        · have e : shortcutStep n = 9 * ((n - 1) / 6) + 2 := by
            rw [ss_odd n ho]; omega
          have hy : P ((n - 1) / 6) := ih ((n - 1) / 6) (by omega) (by omega)
          have hh : P (9 * ((n - 1) / 6) + 2) := h ((n - 1) / 6) (by omega) hy
          rw [← e] at hh
          exact (hp n).mpr hh
        · have hk : P (n / 3) := ih (n / 3) (by omega) (by omega)
          have e0 : shortcutStep (2 * (n / 3)) = n / 3 := by
            rw [ss_even (2 * (n / 3)) (by omega)]; omega
          have h2k : P (2 * (n / 3)) := by
            rw [← e0] at hk
            exact (hp (2 * (n / 3))).mpr hk
          have h18 : P (9 * (2 * (n / 3)) + 2) := h (2 * (n / 3)) (by omega) h2k
          have e2 : shortcutStep (9 * (2 * (n / 3)) + 2) = 3 * n + 1 := by
            rw [ss_even (9 * (2 * (n / 3)) + 2) (by omega)]; omega
          have e3 : shortcutStep (3 * n + 1) = shortcutStep n := by
            rw [ss_even (3 * n + 1) (by omega), ss_odd n ho]
          have a1 : P (3 * n + 1) := by
            have t := (hp (9 * (2 * (n / 3)) + 2)).mp h18
            rw [e2] at t
            exact t
          have a2 : P (shortcutStep n) := by
            have t := (hp (3 * n + 1)).mp a1
            rw [e3] at t
            exact t
          exact (hp n).mpr a2
        · have e : shortcutStep ((2 * n - 1) / 3) = n := by
            rw [ss_odd ((2 * n - 1) / 3) (by omega)]; omega
          have hv : P ((2 * n - 1) / 3) := ih ((2 * n - 1) / 3) (by omega) (by omega)
          have t := (hp ((2 * n - 1) / 3)).mp hv
          rw [e] at t
          exact t

private theorem reach_inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

private theorem reach_one : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

/-- If `ReachesOne y` implies `ReachesOne (9 y + 2)` for every positive `y`, every positive integer
reaches one. -/
theorem collatz_of_crest_link (h : ∀ y, 0 < y → ReachesOne y → ReachesOne (9 * y + 2)) :
    ∀ n, 0 < n → ReachesOne n :=
  label_of_crest_link reach_inv reach_one h

/-- The crest link over every positive `y` is the conjecture. -/
theorem collatz_iff_crest_link :
    (∀ n, 0 < n → ReachesOne n) ↔ (∀ y, 0 < y → ReachesOne y → ReachesOne (9 * y + 2)) :=
  ⟨fun H y _ _ => H (9 * y + 2) (by omega), collatz_of_crest_link⟩

/-- **The tower jump over every crest is the conjecture.** For `c = 1 mod 4` the two adjacent tower
values `c - 1` and `3 c - 1` do not merge by forced steps; asking that the label pass from the lower to
the upper one at every such `c >= 5` is equivalent to the Collatz conjecture. -/
theorem collatz_iff_tower_jump :
    (∀ n, 0 < n → ReachesOne n) ↔
      (∀ c, c % 4 = 1 → 5 ≤ c → ReachesOne (c - 1) → ReachesOne (3 * c - 1)) := by
  constructor
  · intro H c _ hc _
    exact H (3 * c - 1) (by omega)
  · intro h
    apply collatz_of_crest_link
    intro y hy hyP
    have e1 : shortcutStep (4 * y) = 2 * y := by rw [ss_even (4 * y) (by omega)]; omega
    have e2 : shortcutStep (2 * y) = y := by rw [ss_even (2 * y) (by omega)]; omega
    have p2 : ReachesOne (2 * y) := by
      rw [← e2] at hyP
      exact (reach_inv (2 * y)).mpr hyP
    have p4 : ReachesOne (4 * y) := by
      rw [← e1] at p2
      exact (reach_inv (4 * y)).mpr p2
    have ec : 4 * y + 1 - 1 = 4 * y := by omega
    have q : ReachesOne (3 * (4 * y + 1) - 1) := h (4 * y + 1) (by omega) (by omega) (by rw [ec]; exact p4)
    have e3 : shortcutStep (3 * (4 * y + 1) - 1) = 6 * y + 1 := by
      rw [ss_even (3 * (4 * y + 1) - 1) (by omega)]; omega
    have e4 : shortcutStep (6 * y + 1) = 9 * y + 2 := by
      rw [ss_odd (6 * y + 1) (by omega)]; omega
    have q1 : ReachesOne (6 * y + 1) := by
      have t := (reach_inv (3 * (4 * y + 1) - 1)).mp q
      rw [e3] at t
      exact t
    have t := (reach_inv (6 * y + 1)).mp q1
    rw [e4] at t
    exact t

end CollatzConjecture.TowerJumpIsCollatz
