import Collatz.Community.Ledger.ThreeRowsOriginalStatus
import Collatz.Community.Ledger.ThreeRow303OddShellForm

/-!
# The unfunded callbacks of rows 224, 303, 314, with no agreement hypothesis, are the conjecture;
# the tower jump in the bottom coordinate

Question left open by `TowerJumpIsCollatz`: the three bottom rows of the Three route use a thin set of
tower crests. Is that thin family already the conjecture, with no agreement (Below) hypothesis?

* `collatz_iff_unfunded`: yes for the callbacks themselves. Each callback `P B ↔ P (9 B - 1)` is one
  crest link (`P y ↔ P (9 y + 2)` after forced steps), and the family of callbacks at the unfunded own
  heights of rows 224, 303, 314, stated with no rank and no agreement hypothesis, is equivalent to the
  conjecture. The generation argument is `TriplingNineStackedThree.collatz_of` with the funded heights
  of `ThreeRowsOriginalStatus`; nothing new is paid and the statement is weaker than `collatz_of`.
* `q303_odd_times_three`: on row 303 at odd height `a = 2 h + 1` the callback is `P m ↔ P (3 m)`,
  `m = 3^(h-1) n`, on every shell.
* `tower_jump_bottom`: the tower jump at the crest `3^g w` is the comparison `P b ↔ P (2 b + 1)` at
  the escalator bottom `b = 2^g w - 1`.
* `label_of_bottom_link`, `collatz_iff_bottom_link`: over every odd `b ≥ 3` that link is the
  conjecture, and the induction uses it once for each `n = 3 mod 4`, at `b = (n - 1) / 2`.

Not proved here, and not known: that the jumps at the wall crests alone (the crests `3^g w` with `g`
within a bounded distance of the shell index, `b = -1` modulo a high power of two and `b` in fixed
classes modulo a power of three) imply the conjecture. Under the agreement hypothesis they pay the
callback only on the shells near the wall.
-/

namespace CollatzConjecture.ThreeRowsUnfundedIsCollatz
open Function
open CollatzConjecture.TriplingNineStackedThree

private theorem ss_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [if_pos (Nat.even_iff.mpr h)]

private theorem ss_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih (shortcutStep x))

private theorem odd_run (i u : ℕ) (hu : 0 < u) : shortcutStep^[i] (2 ^ i * u - 1) = 3 ^ i * u - 1 := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have s1 : shortcutStep (2 ^ (i + 1) * u - 1) = 2 ^ i * (3 * u) - 1 := by
      have hpos : 0 < 2 ^ i * u := Nat.mul_pos (by positivity) hu
      have hX : 2 ^ (i + 1) * u = 2 * (2 ^ i * u) := by ring
      have hY : 2 ^ i * (3 * u) = 3 * (2 ^ i * u) := by ring
      rw [hX, hY]
      generalize 2 ^ i * u = X at hpos ⊢
      rw [ss_odd (2 * X - 1) (by omega)]
      omega
    rw [s1, ih (3 * u) (by omega)]
    have e : 3 ^ i * (3 * u) = 3 ^ (i + 1) * u := by ring
    rw [e]

private theorem halvings (i u : ℕ) : shortcutStep^[i] (2 ^ i * u) = u := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have s1 : shortcutStep (2 ^ (i + 1) * u) = 2 ^ i * u := by
      have hX : 2 ^ (i + 1) * u = 2 * (2 ^ i * u) := by ring
      rw [hX, ss_even (2 * (2 ^ i * u)) (by omega)]
      omega
    rw [s1, ih u]

private theorem reach_inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

private theorem reach_one : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

private theorem odd_part (m : ℕ) (hm : 0 < m) : ∃ j n, n % 2 = 1 ∧ m = 2 ^ j * n := by
  obtain ⟨j, n, hn, h⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.mp hm)
  exact ⟨j, n, Nat.odd_iff.mp hn, h⟩

/-! ## The tower jump in the bottom coordinate -/

/-- The escalator: `2^g u - 1` and the tower value `3^g u - 1` carry the same label. -/
theorem escalator {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (g u : ℕ) (hu : 0 < u) :
    P (2 ^ g * u - 1) ↔ P (3 ^ g * u - 1) := by
  have h := iter_label hp g (2 ^ g * u - 1)
  rw [odd_run g u hu] at h
  exact h

/-- **The tower jump is `b ~ 2 b + 1`.** With `b = 2^g w - 1` the bottom of the escalator under the
tower value `3^g w - 1`, the jump from `3^g w - 1` to `3^(g+1) w - 1` is the comparison of `b` with
`2 b + 1`. -/
theorem tower_jump_bottom {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (g w : ℕ)
    (hw : 0 < w) :
    (P (3 ^ g * w - 1) ↔ P (3 ^ (g + 1) * w - 1)) ↔
      (P (2 ^ g * w - 1) ↔ P (2 * (2 ^ g * w - 1) + 1)) := by
  have e : 2 * (2 ^ g * w - 1) + 1 = 2 ^ (g + 1) * w - 1 := by
    have hpos : 0 < 2 ^ g * w := Nat.mul_pos (by positivity) hw
    have hX : 2 ^ (g + 1) * w = 2 * (2 ^ g * w) := by ring
    rw [hX]
    generalize 2 ^ g * w = X at hpos ⊢
    omega
  rw [e, escalator hp g w hw, escalator hp (g + 1) w hw]

/-- **The link `b → 2 b + 1` over every odd `b ≥ 3` carries the whole induction.** Even `n` halves,
`n = 1 mod 4` drops to `(3 n + 1) / 4` in two steps, and `n = 3 mod 4` is `2 b + 1` with
`b = (n - 1) / 2` odd. So the link is used exactly once for each `n = 3 mod 4`, `n ≥ 7`, at
`b = (n - 1) / 2`: a set of links pays the induction at `n` in one step iff it contains that `b`. -/
theorem label_of_bottom_link {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h1 : P 1)
    (h : ∀ b, b % 2 = 1 → 3 ≤ b → P b → P (2 * b + 1)) : ∀ n, 0 < n → P n := by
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
      · have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rcases h4 with c | c
        · have e1 : shortcutStep n = (3 * n + 1) / 2 := ss_odd n ho
          have e2 : shortcutStep ((3 * n + 1) / 2) = (3 * n + 1) / 4 := by
            rw [ss_even ((3 * n + 1) / 2) (by omega)]; omega
          have hh : P ((3 * n + 1) / 4) := ih ((3 * n + 1) / 4) (by omega) (by omega)
          rw [← e2] at hh
          have h3 := (hp ((3 * n + 1) / 2)).mpr hh
          rw [← e1] at h3
          exact (hp n).mpr h3
        · rcases Nat.lt_or_ge n 7 with h7 | h7
          · have e : n = 3 := by omega
            have p2 : P 2 := ih 2 (by omega) (by omega)
            have e4 : shortcutStep 4 = 2 := by have := ss_even 4 (by omega); omega
            have e8 : shortcutStep 8 = 4 := by have := ss_even 8 (by omega); omega
            have e5 : shortcutStep 5 = 8 := by have := ss_odd 5 (by omega); omega
            have e3 : shortcutStep 3 = 5 := by have := ss_odd 3 (by omega); omega
            have p4 : P 4 := by
              rw [← e4] at p2; exact (hp 4).mpr p2
            have p8 : P 8 := by
              rw [← e8] at p4; exact (hp 8).mpr p4
            have p5 : P 5 := by
              rw [← e5] at p8; exact (hp 5).mpr p8
            have p3 : P 3 := by
              rw [← e3] at p5; exact (hp 3).mpr p5
            rw [e]; exact p3
          · have hb : P ((n - 1) / 2) := ih ((n - 1) / 2) (by omega) (by omega)
            have t := h ((n - 1) / 2) (by omega) (by omega) hb
            have e : 2 * ((n - 1) / 2) + 1 = n := by omega
            rw [e] at t
            exact t

/-- The bottom link over every odd `b ≥ 3` is the conjecture. -/
theorem collatz_iff_bottom_link :
    (∀ n, 0 < n → ReachesOne n) ↔
      (∀ b, b % 2 = 1 → 3 ≤ b → ReachesOne b → ReachesOne (2 * b + 1)) :=
  ⟨fun H b _ _ _ => H (2 * b + 1) (by omega), label_of_bottom_link reach_inv reach_one⟩

/-! ## Row 303, odd heights: the callback is `m ~ 3 m` -/

/-- **Row 303, every odd height `a = 2 h + 1`, every shell.** With `m = 3^(h-1) n` the callback at
`B = 91 + 144 i` (`3 B - 1 = 2 * 4^h n`, `n` odd, `h = g + 1`) is exactly `P m ↔ P (3 m)`. Forced
steps only; no rank and no agreement hypothesis. -/
theorem q303_odd_times_three {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (i n g : ℕ) (hn : n % 2 = 1) (hB : 272 + 432 * i = 2 * 4 ^ (g + 1) * n) :
    (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1)) ↔ (P (3 ^ g * n) ↔ P (3 * (3 ^ g * n))) := by
  have hC : 3 ^ (g + 1) * n = 3 * (3 ^ g * n) := by ring
  obtain ⟨V, w, hw, hx⟩ := odd_part (3 ^ (g + 1) * n + 1) (by omega)
  have hm : (3 ^ g * n) % 2 = 1 := by
    have h3 : 3 ^ g % 2 = 1 := by
      rw [Nat.pow_mod]; simp
    rw [Nat.mul_mod, h3, hn]
  have hwpos : 0 < w := by omega
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := by
    rcases Nat.eq_zero_or_pos V with h0 | h0
    · exfalso
      rw [h0, pow_zero, one_mul, hC] at hx
      omega
    · exact ⟨V - 1, by omega⟩
  rw [ThreeRow303OddShellForm.q303_odd_shell_form hp i n (g + 1) (v + 1) w hB hx hwpos (by omega)]
  have hD : 2 ^ (v + 1) * w = 2 * (2 ^ v * w) := by ring
  have e1 : P (3 ^ g * n) ↔ P w := by
    have s : shortcutStep (3 ^ g * n) = 2 ^ v * w := by
      rw [hC, hD] at hx
      rw [ss_odd _ hm]
      generalize 3 ^ g * n = X at hx ⊢
      generalize 2 ^ v * w = D at hx ⊢
      omega
    have t := iter_label hp v (2 ^ v * w)
    rw [halvings v w] at t
    rw [hp (3 ^ g * n), s]
    exact t
  have e2 : P (3 ^ (v + 1) * w - 1) ↔ P (3 * (3 ^ g * n)) := by
    have t := (escalator hp (v + 1) w hwpos).symm
    have e : 2 ^ (v + 1) * w - 1 = 3 * (3 ^ g * n) := by
      rw [hC] at hx
      generalize 3 ^ g * n = X at hx ⊢
      generalize 2 ^ (v + 1) * w = D at hx ⊢
      omega
    rw [e] at t
    exact t
  rw [e1, e2]

/-! ## The callbacks at the unfunded heights, with no agreement hypothesis, are the conjecture -/

/-- Row 224 callback at every unfunded own height (`j = 3..19` and `j = 21`). -/
def Unfunded224 (P : ℕ → Prop) : Prop :=
  ∀ k j n : ℕ, n % 2 = 1 → 56 + 72 * k = 2 ^ j * n → ¬ (j = 20 ∨ 22 ≤ j) →
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))

/-- Row 303 callback at every unfunded own height (`a = 4..36`, `38`, `40`). -/
def Unfunded303 (P : ℕ → Prop) : Prop :=
  ∀ i a n : ℕ, n % 2 = 1 → 272 + 432 * i = 2 ^ a * n → ¬ (a = 37 ∨ a = 39 ∨ 41 ≤ a) →
    (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))

/-- Row 314 callback at every unfunded own height (`a = 1..37`, `39`, `41`). -/
def Unfunded314 (P : ℕ → Prop) : Prop :=
  ∀ k a n : ℕ, n % 2 = 1 → 46 + 162 * k = 2 ^ a * n → ¬ (a = 38 ∨ a = 40 ∨ 42 ≤ a) →
    (P (82 + 288 * k) ↔ P (9 * (82 + 288 * k) - 1))

/-- **The unfunded callbacks imply the conjecture, with no agreement hypothesis in the statement.**
This is `TriplingNineStackedThree.collatz_of` with the funded heights of `ThreeRowsOriginalStatus`
filled in. It is weaker than `collatz_of` (the hypothesis is stronger) and pays nothing. -/
theorem collatz_of_unfunded (h224 : Unfunded224 ReachesOne) (h303 : Unfunded303 ReachesOne)
    (h314 : Unfunded314 ReachesOne) : ∀ n, 0 < n → ReachesOne n := by
  intro n pos
  refine TriplingNineStackedThree.collatz_of ?_ n pos
  intro b _ _ _ bot below
  rcases bot with hb | hb | hb
  · obtain ⟨k, rfl⟩ : ∃ k, b = 244 + 288 * k := ⟨b / 288, by omega⟩
    obtain ⟨j, m, hm, h⟩ := odd_part (56 + 72 * k) (by omega)
    by_cases hj : j = 20 ∨ 22 ≤ j
    · exact ThreeRowsOriginalStatus.q224_funded reach_inv k j m hm h hj below
    · exact h224 k j m hm h hj
  · obtain ⟨i, rfl⟩ : ∃ i, b = 91 + 144 * i := ⟨b / 144, by omega⟩
    obtain ⟨a, m, hm, h⟩ := odd_part (272 + 432 * i) (by omega)
    by_cases ha : a = 37 ∨ a = 39 ∨ 41 ≤ a
    · exact ThreeRowsOriginalStatus.q303_funded reach_inv i a m hm h ha below
    · exact h303 i a m hm h ha
  · obtain ⟨k, rfl⟩ : ∃ k, b = 82 + 288 * k := ⟨b / 288, by omega⟩
    obtain ⟨a, m, hm, h⟩ := odd_part (46 + 162 * k) (by omega)
    by_cases ha : a = 38 ∨ a = 40 ∨ 42 ≤ a
    · exact ThreeRowsOriginalStatus.q314_funded reach_inv k a m hm h ha below
    · exact h314 k a m hm h ha

/-- **The callbacks at the unfunded heights of rows 224, 303, 314 are the conjecture.** No rank and
no agreement hypothesis appears in the statement. -/
theorem collatz_iff_unfunded :
    (∀ n, 0 < n → ReachesOne n) ↔
      (Unfunded224 ReachesOne ∧ Unfunded303 ReachesOne ∧ Unfunded314 ReachesOne) := by
  constructor
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · intro k j n _ _ _
      exact ⟨fun _ => H _ (by omega), fun _ => H _ (by omega)⟩
    · intro i a n _ _ _
      exact ⟨fun _ => H _ (by omega), fun _ => H _ (by omega)⟩
    · intro k a n _ _ _
      exact ⟨fun _ => H _ (by omega), fun _ => H _ (by omega)⟩
  · rintro ⟨h224, h303, h314⟩
    exact collatz_of_unfunded h224 h303 h314

end CollatzConjecture.ThreeRowsUnfundedIsCollatz
