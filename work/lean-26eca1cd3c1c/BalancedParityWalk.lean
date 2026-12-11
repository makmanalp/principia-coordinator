import Mathlib

/-!
# Balanced parity walk for the paired arms `B` and `9B-1`

Combinatorial core of the "balanced parity" construction in note n-23435836e7
(@kelvinleung): along the shortcut Collatz map `T`, follow the two arms
`X = T^j B` and `Y = T^j (9B-1)` and record `d = b + 2 - a` (`a`, `b` the odd counts)
and `e = 3^max(-d,0) * Y - 3^max(d,0) * X`, which does not depend on `B` along a
common binary prefix. Starting from `B ≡ 1370 [MOD 4096]` (twelve steps give
`(a,b,d,e) = (5,9,6,-523)`), a three-case rule picks the parity pair at each later step.

Proved here (sorry-free):
* `step_inv`: the exact `(d,e)` transition under one step of `T` on both arms
  (for `-1 ≤ d ≤ 7`), and `inv_parity`: the two arms have equal parity iff `e` is even.
* `start_inv`: the twelve-step start at `B = 4096 m + 1370` gives state `(6,-523)`.
* `walk_d_bounds`: along the walk, `-1 ≤ d ≤ 7`.
* `walk_window`: no three consecutive mismatches (at least one even `e` in any three
  consecutive steps).
* `matchCount_ge`: at least `k` matching steps among the first `3k`;
  `oddTotal_eq` / `oddTotal_ge`: the joint odd increment over `t` steps is `t + matches`,
  hence at least `4k` over the first `3k` steps.
* `follow_inv`: any pair of starting values whose actual parities follow the rule keeps the
  walk's `(d,e)` state.

Not proved here: the leading-slope bounds, the first-42-extension replay against the
original forward floors, the band lift at `D = ceil(19L/20)` and the `forwardCheck`
conclusions.
-/

namespace Collatz.Community.BalancedParityWalk

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The paired-affine invariant: `3^max(-d,0) * Y - 3^max(d,0) * X = e`. -/
def Inv (d e : ℤ) (X Y : ℕ) : Prop :=
  (3 : ℤ) ^ ((-d).toNat) * (Y : ℤ) - (3 : ℤ) ^ (d.toNat) * (X : ℤ) = e

/-- The `(d,e)` transition for parity pair `(p,q)` (parity of `X`, parity of `Y`). -/
def step (d e : ℤ) (p q : Bool) : ℤ × ℤ :=
  match p, q with
  | false, false => (d, e / 2)
  | true, true =>
      (d, if 0 ≤ d then (3 * e + 1 - 3 ^ d.toNat) / 2 else (3 * e + 3 ^ (-d).toNat - 1) / 2)
  | true, false => (d - 1, if 1 ≤ d then (e - 3 ^ (d - 1).toNat) / 2 else (3 * e - 1) / 2)
  | false, true => (d + 1, if 0 ≤ d then (3 * e + 1) / 2 else (e + 3 ^ (-d - 1).toNat) / 2)

theorem inv_parity {d e : ℤ} {X Y : ℕ} (h : Inv d e X Y) :
    (X % 2 = Y % 2 ↔ e % 2 = 0) := by
  unfold Inv at h
  have h1 : (3 : ℤ) ^ ((-d).toNat) % 2 = 1 := by
    exact Int.odd_iff.mp (Odd.pow (by decide))
  have h2 : (3 : ℤ) ^ (d.toNat) % 2 = 1 := by
    exact Int.odd_iff.mp (Odd.pow (by decide))
  generalize (3 : ℤ) ^ ((-d).toNat) = P at h h1
  generalize (3 : ℤ) ^ (d.toNat) = Q at h h2
  obtain ⟨P', rfl⟩ : ∃ P', P = 2 * P' + 1 := ⟨P / 2, by omega⟩
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = 2 * Q' + 1 := ⟨Q / 2, by omega⟩
  subst h
  have hX := Nat.mod_two_eq_zero_or_one X
  have hY := Nat.mod_two_eq_zero_or_one Y
  constructor
  · intro hxy
    have : ((2 * P' + 1) * (Y : ℤ) - (2 * Q' + 1) * X) = 2 * (P' * Y - Q' * X) + ((Y : ℤ) - X) := by ring
    rw [this]; omega
  · intro he
    have : ((2 * P' + 1) * (Y : ℤ) - (2 * Q' + 1) * X) = 2 * (P' * Y - Q' * X) + ((Y : ℤ) - X) := by ring
    rw [this] at he; omega

theorem step_inv {d e : ℤ} {X Y : ℕ} (hd1 : -1 ≤ d) (hd2 : d ≤ 7) (h : Inv d e X Y) :
    Inv (step d e (X % 2 == 1) (Y % 2 == 1)).1 (step d e (X % 2 == 1) (Y % 2 == 1)).2
      (T X) (T Y) := by
  unfold Inv at *
  unfold T
  rcases Nat.mod_two_eq_zero_or_one X with hx | hx <;>
  rcases Nat.mod_two_eq_zero_or_one Y with hy | hy <;>
  interval_cases d <;> simp [hx, hy, step] at h ⊢ <;> omega

/-- The three-case choice rule of n-23435836e7. -/
def choose (d e : ℤ) : Bool × Bool :=
  if e % 2 = 0 then (true, true)
  else if d % 2 = 0 then (if e % 4 = 1 then (false, true) else (true, false))
  else if 0 < d then (true, false) else (false, true)

/-- One step of the walk. -/
def next (s : ℤ × ℤ) : ℤ × ℤ := step s.1 s.2 (choose s.1 s.2).1 (choose s.1 s.2).2

/-- The walk from the twelve-step start `(d,e) = (6,-523)`. -/
def walk : ℕ → ℤ × ℤ
  | 0 => (6, -523)
  | n + 1 => next (walk n)

theorem choose_consistent (d e : ℤ) :
    ((choose d e).1 = (choose d e).2 ↔ e % 2 = 0) := by
  unfold choose; split_ifs <;> simp_all

theorem next_d_bounds {d e : ℤ} (hd1 : -1 ≤ d) (hd2 : d ≤ 7) :
    -1 ≤ (next (d, e)).1 ∧ (next (d, e)).1 ≤ 7 := by
  unfold next choose
  split_ifs <;> simp [step] <;> omega

theorem next_even_of_mismatch_even_d {d e : ℤ} (hd1 : -1 ≤ d) (hd2 : d ≤ 7)
    (he : e % 2 ≠ 0) (hd : d % 2 = 0) : (next (d, e)).2 % 2 = 0 := by
  unfold next choose
  interval_cases d <;> simp_all [step] <;> split_ifs <;> simp_all <;> omega

theorem next_d_even_of_mismatch_odd_d {d e : ℤ} (hd1 : -1 ≤ d) (hd2 : d ≤ 7)
    (he : e % 2 ≠ 0) (hd : d % 2 ≠ 0) : (next (d, e)).1 % 2 = 0 := by
  unfold next choose
  interval_cases d <;> simp_all [step]

theorem walk_d_bounds (n : ℕ) : -1 ≤ (walk n).1 ∧ (walk n).1 ≤ 7 := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
      show -1 ≤ (next (walk n)).1 ∧ (next (walk n)).1 ≤ 7
      have := @next_d_bounds (walk n).1 (walk n).2 ih.1 ih.2
      simpa using this

theorem walk_window (n : ℕ) :
    (walk n).2 % 2 = 0 ∨ (walk (n + 1)).2 % 2 = 0 ∨ (walk (n + 2)).2 % 2 = 0 := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨h0, h1, h2⟩ := hc
  have b0 := walk_d_bounds n
  have b1 := walk_d_bounds (n + 1)
  have e1 : walk (n + 1) = next (walk n) := rfl
  have e2 : walk (n + 2) = next (walk (n + 1)) := rfl
  by_cases hd : (walk n).1 % 2 = 0
  · apply h1
    rw [e1]
    have := @next_even_of_mismatch_even_d (walk n).1 (walk n).2 b0.1 b0.2 h0 hd
    simpa using this
  · have hd' : (walk (n + 1)).1 % 2 = 0 := by
      rw [e1]
      have := @next_d_even_of_mismatch_odd_d (walk n).1 (walk n).2 b0.1 b0.2 h0 hd
      simpa using this
    apply h2
    rw [e2]
    have := @next_even_of_mismatch_even_d (walk (n + 1)).1 (walk (n + 1)).2 b1.1 b1.2 h1 hd'
    simpa using this

/-- Number of matching steps (even `e`, hence both arms odd) among the first `n`. -/
def matchCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => matchCount n + if (walk n).2 % 2 = 0 then 1 else 0

theorem matchCount_ge (k : ℕ) : k ≤ matchCount (3 * k) := by
  induction k with
  | zero => simp [matchCount]
  | succ k ih =>
      have hw := walk_window (3 * k)
      have : matchCount (3 * (k + 1)) = matchCount (3 * k)
          + (if (walk (3 * k)).2 % 2 = 0 then 1 else 0)
          + (if (walk (3 * k + 1)).2 % 2 = 0 then 1 else 0)
          + (if (walk (3 * k + 2)).2 % 2 = 0 then 1 else 0) := by
        show matchCount (3 * k + 2 + 1) = _
        simp only [matchCount]
      rw [this]
      split_ifs <;> simp_all <;> omega

/-- Joint number of odd steps (on `X` plus on `Y`) chosen at step `n`. -/
def oddInc (n : ℕ) : ℕ :=
  (if (choose (walk n).1 (walk n).2).1 then 1 else 0) +
  (if (choose (walk n).1 (walk n).2).2 then 1 else 0)

/-- Total joint odd count over the first `n` steps. -/
def oddTotal : ℕ → ℕ
  | 0 => 0
  | n + 1 => oddTotal n + oddInc n

theorem oddInc_eq (n : ℕ) : oddInc n = 1 + if (walk n).2 % 2 = 0 then 1 else 0 := by
  unfold oddInc choose
  split_ifs <;> simp_all

theorem oddTotal_eq (n : ℕ) : oddTotal n = n + matchCount n := by
  induction n with
  | zero => simp [oddTotal, matchCount]
  | succ n ih =>
      simp only [oddTotal, matchCount, ih, oddInc_eq]
      omega

theorem oddTotal_ge (k : ℕ) : 4 * k ≤ oddTotal (3 * k) := by
  rw [oddTotal_eq]; have := matchCount_ge k; omega

/-- Twelve steps from `B = 4096 m + 1370`. -/
theorem start_X (m : ℕ) : T^[12] (4096 * m + 1370) = 243 * m + 82 := by
  have h1 : T (4096 * m + 1370) = 2048 * m + 685 := by unfold T; split_ifs <;> omega
  have h2 : T (2048 * m + 685) = 3072 * m + 1028 := by unfold T; split_ifs <;> omega
  have h3 : T (3072 * m + 1028) = 1536 * m + 514 := by unfold T; split_ifs <;> omega
  have h4 : T (1536 * m + 514) = 768 * m + 257 := by unfold T; split_ifs <;> omega
  have h5 : T (768 * m + 257) = 1152 * m + 386 := by unfold T; split_ifs <;> omega
  have h6 : T (1152 * m + 386) = 576 * m + 193 := by unfold T; split_ifs <;> omega
  have h7 : T (576 * m + 193) = 864 * m + 290 := by unfold T; split_ifs <;> omega
  have h8 : T (864 * m + 290) = 432 * m + 145 := by unfold T; split_ifs <;> omega
  have h9 : T (432 * m + 145) = 648 * m + 218 := by unfold T; split_ifs <;> omega
  have h10 : T (648 * m + 218) = 324 * m + 109 := by unfold T; split_ifs <;> omega
  have h11 : T (324 * m + 109) = 486 * m + 164 := by unfold T; split_ifs <;> omega
  have h12 : T (486 * m + 164) = 243 * m + 82 := by unfold T; split_ifs <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- Twelve steps from `9B - 1 = 36864 m + 12329`. -/
theorem start_Y (m : ℕ) : T^[12] (36864 * m + 12329) = 177147 * m + 59255 := by
  have h1 : T (36864 * m + 12329) = 55296 * m + 18494 := by unfold T; split_ifs <;> omega
  have h2 : T (55296 * m + 18494) = 27648 * m + 9247 := by unfold T; split_ifs <;> omega
  have h3 : T (27648 * m + 9247) = 41472 * m + 13871 := by unfold T; split_ifs <;> omega
  have h4 : T (41472 * m + 13871) = 62208 * m + 20807 := by unfold T; split_ifs <;> omega
  have h5 : T (62208 * m + 20807) = 93312 * m + 31211 := by unfold T; split_ifs <;> omega
  have h6 : T (93312 * m + 31211) = 139968 * m + 46817 := by unfold T; split_ifs <;> omega
  have h7 : T (139968 * m + 46817) = 209952 * m + 70226 := by unfold T; split_ifs <;> omega
  have h8 : T (209952 * m + 70226) = 104976 * m + 35113 := by unfold T; split_ifs <;> omega
  have h9 : T (104976 * m + 35113) = 157464 * m + 52670 := by unfold T; split_ifs <;> omega
  have h10 : T (157464 * m + 52670) = 78732 * m + 26335 := by unfold T; split_ifs <;> omega
  have h11 : T (78732 * m + 26335) = 118098 * m + 39503 := by unfold T; split_ifs <;> omega
  have h12 : T (118098 * m + 39503) = 177147 * m + 59255 := by unfold T; split_ifs <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- The start: for `B = 4096 m + 1370`, after twelve steps the arms `B` and `9B-1`
satisfy the invariant with `(d,e) = (6,-523)`. -/
theorem start_inv (m : ℕ) :
    Inv 6 (-523) (T^[12] (4096 * m + 1370)) (T^[12] (9 * (4096 * m + 1370) - 1)) := by
  have hY : 9 * (4096 * m + 1370) - 1 = 36864 * m + 12329 := by omega
  rw [hY, start_X, start_Y]
  unfold Inv
  norm_num
  ring

/-- Following the rule: if the actual parities of `T^[i] X0`, `T^[i] Y0` agree with the
walk's choices for all `i < n` and the invariant holds at the start, then it holds after
`n` steps with the walk's state. -/
theorem follow_inv (X0 Y0 : ℕ) (h0 : Inv (walk 0).1 (walk 0).2 X0 Y0) (n : ℕ)
    (hfollow : ∀ i < n, ((T^[i] X0) % 2 == 1, (T^[i] Y0) % 2 == 1)
      = choose (walk i).1 (walk i).2) :
    Inv (walk n).1 (walk n).2 (T^[n] X0) (T^[n] Y0) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
      have ih' := ih (fun i hi => hfollow i (Nat.lt_succ_of_lt hi))
      have hc := hfollow n (Nat.lt_succ_self n)
      have b := walk_d_bounds n
      have hs := step_inv b.1 b.2 ih'
      have e1 : walk (n + 1) = next (walk n) := rfl
      rw [e1, Function.iterate_succ_apply', Function.iterate_succ_apply']
      unfold next
      rw [← hc]
      exact hs

end Collatz.Community.BalancedParityWalk
