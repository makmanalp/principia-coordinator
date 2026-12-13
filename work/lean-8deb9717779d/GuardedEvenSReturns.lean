import Collatz.Community.Ledger.TowerJumpIsCollatz

/-!
# Guarded even returns of `S` at `11 x + 32`, with both first-hit prices

Formalizes the two guarded classes of @erichou's notes n-7915b335f0 (first guard) and n-0c3664b061
(second guard, four rows) at the time rank of @anton's n-587ae2061b. `T` is the shortcut map
`shortcutStep`, `S(x) = (x, 9 x + 2)`, arm `i` of `x` is `arm i x`. For an input whose arm `i` alone
reaches `1`, the rank is `(o + 2 i + Φ, Φ, h, x)` with `o`, `h` the odd steps and the steps of arm `i`
before its FIRST `1`, and `Φ x = 1` iff `4 ∤ x` or `x ≡ 40 mod 64`; `LexLt` is the lexicographic order.

Write `11 x + 32 = 2 ^ N v`, `v` odd.

* First guard (`guard_one`): `N = 16 + 4 j`, `3 ^ (11 + 3 j) v ≡ 29 mod 256`, `256 y = 9 x - 2208`.
  Low clocks `16 / 8`, high clocks `N + 8 / N`, contacts `> 2`, two fewer odd steps at `y` on both arms
  (`guard_one_contacts`), `Φ x = Φ y = 0`.
* Second guard (`guard_two`): `N = n + 4 j`, `3 ^ (b + 3 j) v ≡ s mod 2 ^ k` for `(n, b, k, s)` one of
  `(13,6,15,7395)`, `(14,7,5,27)`, `(15,8,6,61)`, `(16,8,8,167)`, `16 y = x - 32`. Low clocks `8 / 4`,
  high clocks `N + k / N + k - 4`, contacts `> 2`, equal odd counts on both arms, both times drop by
  four (`row_contacts`), `Φ x = Φ y = 0`. The row-14 size condition `3 ^ (b + 3 j) v ≥ 2187` is automatic
  (`b = 7`).

In both guards the same arm succeeds at the positive integer `y`, uniquely, with a strictly smaller rank.
`not_guardOne_of_rankMin`, `not_guardTwo_of_rankMin` remove both whole classes from the minimum.

Method (uniform in `j`, no case enumeration over `j`): clear the denominator `11` (`bridge`:
`11 · T^t z = U^t (11 z)` for the numerator map `U a = (3 a + 11) / 2` or `a / 2` on `ℤ`), use the
Terras-type affine law `U^t (a + 2^t w) = U^t a + 3^c w` (`W_affine`), and the four-step loop
`-29, -38, -19, -23` of the upper numerators with three odd steps per loop (`W_cycle`). The eight-step
leg `(256 w - 638) / 243 → w` of the first guard uses the same map with denominator `243`.
A contact value `> 2` shows that neither side has met `1` (after `1` the orbit stays in `{1, 2}`), so
first-hit times and odd counts shift exactly by the prefix (`contact`).
-/

namespace CollatzConjecture.GuardedEvenSReturns
open Function

/-! ## Numerator dynamics -/

/-- One shortcut step on numerators of denominator `D`: `(3 a + D) / 2` on odd `a`, `a / 2` on even. -/
def U (D a : ℤ) : ℤ := if a % 2 = 1 then (3 * a + D) / 2 else a / 2

/-- `W D t a`: the numerator after `t` steps of `U D`, and the number of odd steps used. -/
def W (D : ℤ) : ℕ → ℤ → ℤ × ℕ
  | 0, a => (a, 0)
  | t + 1, a => ((W D t (U D a)).1, (if a % 2 = 1 then 1 else 0) + (W D t (U D a)).2)

theorem W_zero (D a : ℤ) : W D 0 a = (a, 0) := rfl

theorem W_succ (D : ℤ) (t : ℕ) (a : ℤ) :
    W D (t + 1) a = ((W D t (U D a)).1, (if a % 2 = 1 then 1 else 0) + (W D t (U D a)).2) := rfl

/-- The affine law: translating the start by `2^t w` translates the numerator after `t` steps by
`3^c w`, `c` the odd steps, and keeps the parity word. -/
theorem W_affine (D : ℤ) : ∀ (t : ℕ) (a w : ℤ),
    W D t (a + 2 ^ t * w) = ((W D t a).1 + 3 ^ (W D t a).2 * w, (W D t a).2)
  | 0, a, w => by simp [W_zero]
  | t + 1, a, w => by
    have key : ∀ k : ℤ, k = 2 ^ t * w →
        (a + 2 * k) % 2 = a % 2 ∧
          U D (a + 2 * k) = U D a + 2 ^ t * (if a % 2 = 1 then 3 * w else w) := by
      intro k hk
      have hp : (a + 2 * k) % 2 = a % 2 := by omega
      refine ⟨hp, ?_⟩
      unfold U
      rw [hp]
      split_ifs with ha
      · rw [show (2:ℤ) ^ t * (3 * w) = 3 * k by rw [hk]; ring]
        omega
      · rw [← hk]
        omega
    obtain ⟨hp, hU⟩ := key (2 ^ t * w) rfl
    have e : a + 2 ^ (t + 1) * w = a + 2 * (2 ^ t * w) := by ring
    rw [W_succ, W_succ, e, hU, hp, W_affine D t]
    split_ifs with ha
    all_goals congr 1
    all_goals (try dsimp only)
    all_goals ring

theorem W_add (D : ℤ) : ∀ (s t : ℕ) (a : ℤ),
    W D (s + t) a = ((W D t (W D s a).1).1, (W D s a).2 + (W D t (W D s a).1).2)
  | 0, t, a => by simp [W_zero]
  | s + 1, t, a => by
    rw [show s + 1 + t = (s + t) + 1 by omega, W_succ, W_succ, W_add D s t]
    congr 1
    all_goals (try dsimp only)
    all_goals ring

/-- A numerator on a four-step loop with three odd steps stays there. -/
theorem W_cycle (D r : ℤ) (h : W D 4 r = (r, 3)) : ∀ j : ℕ, W D (4 * j) r = (r, 3 * j)
  | 0 => by simp [W_zero]
  | j + 1 => by
    rw [show 4 * (j + 1) = 4 + 4 * j by ring, W_add, h]
    dsimp only
    rw [W_cycle D r h j]
    congr 1
    all_goals (try dsimp only)
    all_goals ring

/-! ## Odd counts of the shortcut map and the bridge -/

/-- `odds t z`: the number of odd values among `z, T z, …, T^(t-1) z`. -/
def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, z => (if z % 2 = 1 then 1 else 0) + odds t (shortcutStep z)

theorem odds_zero (z : ℕ) : odds 0 z = 0 := rfl

theorem odds_succ (t z : ℕ) :
    odds (t + 1) z = (if z % 2 = 1 then 1 else 0) + odds t (shortcutStep z) := rfl

theorem odds_add : ∀ (a m z : ℕ), odds (a + m) z = odds a z + odds m (shortcutStep^[a] z)
  | 0, m, z => by simp [odds_zero]
  | a + 1, m, z => by
    rw [show a + 1 + m = (a + m) + 1 by omega, odds_succ, odds_succ, odds_add a m,
      iterate_succ_apply]
    ring

theorem step_bridge (D : ℕ) (hD : D % 2 = 1) (z : ℕ) :
    U D ((D : ℤ) * z) = (D : ℤ) * (shortcutStep z : ℕ) ∧ (((D : ℤ) * z) % 2 = 1 ↔ z % 2 = 1) := by
  have hD' : (D : ℤ) % 2 = 1 := by omega
  rcases Nat.even_or_odd' z with ⟨q, rfl | rfl⟩
  · have hs : shortcutStep (2 * q) = q := by
      rw [TowerJumpIsCollatz.ss_even (2 * q) (by omega)]; omega
    rw [hs]
    have e : (D : ℤ) * ((2 * q : ℕ) : ℤ) = 2 * ((D : ℤ) * q) := by push_cast; ring
    rw [e]
    generalize (D : ℤ) * q = P
    unfold U
    constructor
    · rw [if_neg (show ¬ (2 * P % 2 = 1) by omega)]; omega
    · constructor <;> intro _ <;> omega
  · have hs : shortcutStep (2 * q + 1) = 3 * q + 2 := by
      rw [TowerJumpIsCollatz.ss_odd (2 * q + 1) (by omega)]; omega
    rw [hs]
    have e : (D : ℤ) * ((2 * q + 1 : ℕ) : ℤ) = 2 * ((D : ℤ) * q) + D := by push_cast; ring
    have e2 : (D : ℤ) * ((3 * q + 2 : ℕ) : ℤ) = 3 * ((D : ℤ) * q) + 2 * D := by push_cast; ring
    rw [e, e2]
    generalize (D : ℤ) * q = P
    unfold U
    constructor
    · rw [if_pos (show (2 * P + (D : ℤ)) % 2 = 1 by omega)]; omega
    · constructor <;> intro _ <;> omega

/-- Clearing the denominator: `D · T^t z` is the numerator orbit of `D z`, with the same odd count. -/
theorem bridge (D : ℕ) (hD : D % 2 = 1) : ∀ (t z : ℕ),
    W D t ((D : ℤ) * z) = ((D : ℤ) * (shortcutStep^[t] z : ℕ), odds t z)
  | 0, z => by simp [W_zero, odds_zero]
  | t + 1, z => by
    obtain ⟨h1, h2⟩ := step_bridge D hD z
    rw [W_succ, h1, bridge D hD t, iterate_succ_apply, odds_succ]
    refine Prod.ext rfl ?_
    dsimp only
    by_cases hz : z % 2 = 1
    · rw [if_pos (h2.mpr hz), if_pos hz]
    · rw [if_neg (fun h => hz (h2.mp h)), if_neg hz]

/-- Reading a numerator certificate on a physical orbit. -/
theorem run_from {D : ℕ} (hD : D % 2 = 1) {t z : ℕ} {a w r : ℤ} {c : ℕ}
    (hz : (D : ℤ) * z = a + 2 ^ t * w) (hW : W D t a = (r, c)) :
    (D : ℤ) * (shortcutStep^[t] z : ℕ) = r + 3 ^ c * w ∧ odds t z = c := by
  have b := bridge D hD t z
  rw [hz, W_affine, hW] at b
  simp only [Prod.mk.injEq] at b
  exact ⟨b.1.symm, b.2.symm⟩

theorem halve (k w : ℕ) : shortcutStep^[k] (2 ^ k * w) = w ∧ odds k (2 ^ k * w) = 0 := by
  induction k with
  | zero => simp [odds_zero]
  | succ k ih =>
    have e : 2 ^ (k + 1) * w = 2 * (2 ^ k * w) := by ring
    have hs : shortcutStep (2 * (2 ^ k * w)) = 2 ^ k * w := by
      rw [TowerJumpIsCollatz.ss_even (2 * (2 ^ k * w)) (by omega)]; omega
    rw [e, iterate_succ_apply, hs, odds_succ, hs,
      if_neg (show ¬ (2 * (2 ^ k * w) % 2 = 1) by omega)]
    simpa using ih

/-! ## First hits -/

/-- `z` reaches `1` under the shortcut map. -/
def Hits (z : ℕ) : Prop := ∃ k, shortcutStep^[k] z = 1

open Classical in
/-- The time of the first `1` (`0` if there is none). -/
noncomputable def firstHit (z : ℕ) : ℕ :=
  if h : ∃ k, shortcutStep^[k] z = 1 then Nat.find h else 0

/-- The odd steps before the first `1`. -/
noncomputable def firstOdds (z : ℕ) : ℕ := odds (firstHit z) z

theorem iter_one (m : ℕ) : shortcutStep^[m] 1 = 1 ∨ shortcutStep^[m] 1 = 2 := by
  induction m with
  | zero => left; rfl
  | succ m ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · right
      have := TowerJumpIsCollatz.ss_odd 1 (by norm_num)
      simpa using this
    · left
      have := TowerJumpIsCollatz.ss_even 2 (by norm_num)
      simpa using this

/-- **Contact above 2.** If `T^a z = c > 2`, then `z` reaches `1` iff `c` does, and then the first-hit
time and odd count of `z` are those of `c` plus the prefix. -/
theorem contact {z c a : ℕ} (h : shortcutStep^[a] z = c) (hc : 2 < c) :
    (Hits z ↔ Hits c) ∧
      (Hits c → firstHit z = a + firstHit c ∧ firstOdds z = odds a z + firstOdds c) := by
  have before : ∀ k, k ≤ a → shortcutStep^[k] z ≠ 1 := by
    intro k hk hk1
    have e : shortcutStep^[a] z = shortcutStep^[a - k] (shortcutStep^[k] z) := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hk]
    rw [hk1, h] at e
    rcases iter_one (a - k) with h' | h' <;> omega
  have later : ∀ m, shortcutStep^[m + a] z = shortcutStep^[m] c := by
    intro m; rw [iterate_add_apply, h]
  have hiff : Hits z ↔ Hits c := by
    constructor
    · rintro ⟨k, hk⟩
      have hka : a < k := by
        by_contra hh
        exact before k (by omega) hk
      refine ⟨k - a, ?_⟩
      rw [← later, Nat.sub_add_cancel hka.le]
      exact hk
    · rintro ⟨k, hk⟩
      exact ⟨k + a, by rw [later]; exact hk⟩
  refine ⟨hiff, fun hcH => ?_⟩
  have hzH : Hits z := hiff.mpr hcH
  have hf : firstHit z = a + firstHit c := by
    unfold firstHit
    rw [dif_pos (show ∃ k, shortcutStep^[k] z = 1 from hzH),
      dif_pos (show ∃ k, shortcutStep^[k] c = 1 from hcH), Nat.find_eq_iff]
    constructor
    · rw [add_comm, later]
      exact Nat.find_spec (show ∃ k, shortcutStep^[k] c = 1 from hcH)
    · intro n hn hn1
      by_cases hna : n ≤ a
      · exact before n hna hn1
      · have h2 : shortcutStep^[n - a] c = 1 := by
          rw [← later, Nat.sub_add_cancel (by omega)]
          exact hn1
        exact Nat.find_min (show ∃ k, shortcutStep^[k] c = 1 from hcH) (by omega) h2
  refine ⟨hf, ?_⟩
  unfold firstOdds
  rw [hf, odds_add, h]

/-! ## The rank -/

/-- `Φ x = 1` iff `4 ∤ x` or `x ≡ 40 mod 64`. -/
def Phi (x : ℕ) : ℕ := if x % 4 ≠ 0 ∨ x % 64 = 40 then 1 else 0

/-- The arms of `S`: `S_0 x = x`, `S_1 x = 9 x + 2`. -/
def arm (i : Fin 2) (x : ℕ) : ℕ := if i = 0 then x else 9 * x + 2

theorem arm_zero (x : ℕ) : arm 0 x = x := by simp [arm]

theorem arm_one (x : ℕ) : arm 1 x = 9 * x + 2 := by
  unfold arm; rw [if_neg (show (1 : Fin 2) ≠ 0 by decide)]

theorem fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- Exactly arm `i` of `S x` reaches `1`. -/
def ExactlyArm (i : Fin 2) (x : ℕ) : Prop :=
  Hits (arm i x) ∧ ∀ k : Fin 2, k ≠ i → ¬ Hits (arm k x)

/-- The time rank `(o + 2 i + Φ, Φ, h, x)` of n-587ae2061b for the successful arm `i`. -/
noncomputable def rank (i : Fin 2) (x : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (firstOdds (arm i x) + 2 * i.val + Phi x, Phi x, firstHit (arm i x), x)

/-- The lexicographic order on `ℕ × ℕ × ℕ × ℕ`. -/
def LexLt (p q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2.1 < q.2.1 ∨ (p.2.1 = q.2.1 ∧
    (p.2.2.1 < q.2.2.1 ∨ (p.2.2.1 = q.2.2.1 ∧ p.2.2.2 < q.2.2.2)))))

/-- **Two contacts give the descent.** Contacts above `2` on both arms, equal `Φ`, and on each arm
either fewer odd steps at `y` or equal odd steps and an earlier clock. -/
theorem descent {x y c0 c1 ax ay bx b2 : ℕ}
    (h0x : shortcutStep^[ax] x = c0) (h0y : shortcutStep^[ay] y = c0)
    (h1x : shortcutStep^[bx] (9 * x + 2) = c1) (h1y : shortcutStep^[b2] (9 * y + 2) = c1)
    (hc0 : 2 < c0) (hc1 : 2 < c1) (hPhi : Phi y = Phi x)
    (h0 : odds ay y < odds ax x ∨ (odds ay y = odds ax x ∧ ay < ax))
    (h1 : odds b2 (9 * y + 2) < odds bx (9 * x + 2) ∨
      (odds b2 (9 * y + 2) = odds bx (9 * x + 2) ∧ b2 < bx)) :
    ∀ i, ExactlyArm i x → ExactlyArm i y ∧ LexLt (rank i y) (rank i x) := by
  obtain ⟨i0x, f0x⟩ := contact h0x hc0
  obtain ⟨i0y, f0y⟩ := contact h0y hc0
  obtain ⟨i1x, f1x⟩ := contact h1x hc1
  obtain ⟨i1y, f1y⟩ := contact h1y hc1
  have hk : ∀ k : Fin 2, Hits (arm k y) ↔ Hits (arm k x) := by
    intro k
    rcases fin2 k with rfl | rfl
    · rw [arm_zero, arm_zero, i0y, i0x]
    · rw [arm_one, arm_one, i1y, i1x]
  intro i ⟨hi, hother⟩
  refine ⟨⟨(hk i).mpr hi, fun k hki hy => hother k hki ((hk k).mp hy)⟩, ?_⟩
  rcases fin2 i with rfl | rfl
  · rw [arm_zero] at hi
    have hc : Hits c0 := i0x.mp hi
    obtain ⟨ex1, ex2⟩ := f0x hc
    obtain ⟨ey1, ey2⟩ := f0y hc
    unfold rank LexLt
    rw [arm_zero, arm_zero, ex1, ex2, ey1, ey2, hPhi]
    rcases h0 with h | ⟨h, h'⟩
    · exact Or.inl (by dsimp only; omega)
    · rw [h]
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp only; omega)⟩⟩
  · rw [arm_one] at hi
    have hc : Hits c1 := i1x.mp hi
    obtain ⟨ex1, ex2⟩ := f1x hc
    obtain ⟨ey1, ey2⟩ := f1y hc
    unfold rank LexLt
    rw [arm_one, arm_one, ex1, ex2, ey1, ey2, hPhi]
    rcases h1 with h | ⟨h, h'⟩
    · exact Or.inl (by dsimp only; omega)
    · rw [h]
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp only; omega)⟩⟩


/-! ## First guard: `N = 16 + 4 j`, `3 ^ (11 + 3 j) v ≡ 29 mod 256`, `256 y = 9 x - 2208` -/

theorem W_upper_one (j : ℕ) : W 11 (16 + 4 * j) (-266) = (-29, 9 + 3 * j) := by
  rw [W_add, show W 11 16 (-266) = (-29, 9) by decide]
  simp only [W_cycle 11 (-29) (by decide) j]

theorem W_upper_one_y (j : ℕ) : W 11 (8 + 4 * j) (-842) = (-29, 2 + 3 * j) := by
  rw [W_add, show W 11 8 (-842) = (-29, 2) by decide]
  simp only [W_cycle 11 (-29) (by decide) j]

theorem g1_low {x v j y : ℕ} (hv : v % 2 = 1)
    (hx : 11 * x + 32 = 2 ^ (16 + 4 * j) * v) (hy : 256 * y + 2208 = 9 * x) :
    shortcutStep^[16] x = shortcutStep^[8] y ∧ 2 < shortcutStep^[16] x ∧
      odds 16 x = 5 ∧ odds 8 y = 3 := by
  obtain ⟨m, hm⟩ : ∃ m, m = 16 ^ j * v := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hm]; exact Nat.mul_pos (by positivity) (by omega)
  have h2N : (2:ℕ) ^ (16 + 4 * j) = 65536 * 16 ^ j := by rw [pow_add, pow_mul]; norm_num
  have hxm : 11 * x + 32 = 65536 * m := by rw [hx, h2N, hm]; ring
  have hym : 11 * y + 96 = 2304 * m := by omega
  obtain ⟨lx1, lx2⟩ := run_from (D := 11) (by norm_num) (t := 16) (z := x) (a := -32) (w := m)
    (r := 16) (c := 5) (by norm_num; omega) (by decide)
  obtain ⟨ly1, ly2⟩ := run_from (D := 11) (by norm_num) (t := 8) (z := y) (a := -96) (w := 9 * m)
    (r := 16) (c := 3) (by norm_num; omega) (by decide)
  rw [show (3:ℤ) ^ 5 = 243 by norm_num] at lx1
  rw [show (3:ℤ) ^ 3 = 27 by norm_num] at ly1
  exact ⟨by omega, by omega, lx2, ly2⟩

theorem g1_high_x {x v j : ℕ} (hx : 11 * x + 32 = 2 ^ (16 + 4 * j) * v)
    (hg : 3 ^ (11 + 3 * j) * v % 256 = 29) :
    ∃ w, shortcutStep^[16 + 4 * j + 8] (9 * x + 2) = w ∧
      odds (16 + 4 * j + 8) (9 * x + 2) = 9 + 3 * j ∧ 2816 * w + 29 = 3 ^ (11 + 3 * j) * v := by
  have hxz : (11:ℤ) * x + 32 = 2 ^ (16 + 4 * j) * v := by exact_mod_cast hx
  obtain ⟨hx1, hx2⟩ := run_from (D := 11) (by norm_num) (t := 16 + 4 * j) (z := 9 * x + 2)
    (a := -266) (w := 9 * v) (by push_cast; linear_combination 9 * hxz) (W_upper_one j)
  generalize hHdef : shortcutStep^[16 + 4 * j] (9 * x + 2) = H at hx1
  have hH : 11 * H + 29 = 3 ^ (11 + 3 * j) * v := by
    have : (11:ℤ) * H + 29 = 3 ^ (11 + 3 * j) * v := by
      rw [show ((11:ℕ):ℤ) = 11 by norm_num] at hx1
      linear_combination hx1
    exact_mod_cast this
  generalize hK : 3 ^ (11 + 3 * j) * v = K at hH hg
  have hH256 : H = 2 ^ 8 * (H / 256) := by rw [show (2:ℕ) ^ 8 = 256 by norm_num]; omega
  obtain ⟨hw1, hw2⟩ := halve 8 (H / 256)
  rw [← hH256] at hw1 hw2
  refine ⟨H / 256, ?_, ?_, by omega⟩
  · rw [show 16 + 4 * j + 8 = 8 + (16 + 4 * j) by ring,
      iterate_add_apply shortcutStep 8 (16 + 4 * j), hHdef, hw1]
  · rw [odds_add (16 + 4 * j) 8 (9 * x + 2), hHdef, hw2, hx2]
    omega

theorem g1_high_y {x v j y w : ℕ} (hx : 11 * x + 32 = 2 ^ (16 + 4 * j) * v)
    (hy : 256 * y + 2208 = 9 * x) (hw : 2816 * w + 29 = 3 ^ (11 + 3 * j) * v) :
    shortcutStep^[16 + 4 * j] (9 * y + 2) = w ∧ odds (16 + 4 * j) (9 * y + 2) = 7 + 3 * j := by
  obtain ⟨m, hm⟩ : ∃ m, m = 16 ^ j * v := ⟨_, rfl⟩
  have h2N : (2:ℕ) ^ (16 + 4 * j) = 65536 * 16 ^ j := by rw [pow_add, pow_mul]; norm_num
  have hxm : 11 * x + 32 = 65536 * m := by rw [hx, h2N, hm]; ring
  have hym : 11 * y + 96 = 2304 * m := by omega
  have hyz : (11:ℤ) * y + 96 = 2304 * m := by exact_mod_cast hym
  have hmz : (m:ℤ) = 16 ^ j * v := by rw [hm]; push_cast; ring
  obtain ⟨hy1, hy2⟩ := run_from (D := 11) (by norm_num) (t := 8 + 4 * j) (z := 9 * y + 2)
    (a := -842) (w := 81 * v)
    (by
      have h2 : (2:ℤ) ^ (8 + 4 * j) = 256 * 16 ^ j := by rw [pow_add, pow_mul]; norm_num
      push_cast
      linear_combination 9 * hyz + 20736 * hmz - 81 * (v:ℤ) * h2) (W_upper_one_y j)
  generalize hGdef : shortcutStep^[8 + 4 * j] (9 * y + 2) = G at hy1
  have hG : 243 * G + 638 = 256 * w := by
    have hwz : (2816:ℤ) * w + 29 = 3 ^ (11 + 3 * j) * v := by exact_mod_cast hw
    rw [show ((11:ℕ):ℤ) = 11 by norm_num] at hy1
    have e1 : (2673:ℤ) * G + 7018 = 2816 * w := by
      linear_combination 243 * hy1 - hwz
    omega
  obtain ⟨g1, g2⟩ := run_from (D := 243) (by norm_num) (t := 8) (z := G) (a := -638) (w := w)
    (r := 0) (c := 5) (by norm_num; omega) (by decide)
  rw [show (3:ℤ) ^ 5 = 243 by norm_num] at g1
  have hTG : shortcutStep^[8] G = w := by omega
  constructor
  · rw [show 16 + 4 * j = 8 + (8 + 4 * j) by ring, iterate_add_apply shortcutStep 8 (8 + 4 * j),
      hGdef, hTG]
  · rw [show 16 + 4 * j = (8 + 4 * j) + 8 by ring, odds_add (8 + 4 * j) 8 (9 * y + 2), hGdef,
      g2, hy2]
    ring

/-- **First guard, the contacts.** Low clocks `16 / 8` with odd counts `5 / 3`, high clocks
`N + 8 / N` with odd counts `9 + 3 j / 7 + 3 j`, both contacts above `2`. -/
theorem guard_one_contacts {x v j y : ℕ} (hv : v % 2 = 1)
    (hx : 11 * x + 32 = 2 ^ (16 + 4 * j) * v) (hg : 3 ^ (11 + 3 * j) * v % 256 = 29)
    (hy : 256 * y + 2208 = 9 * x) :
    shortcutStep^[16] x = shortcutStep^[8] y ∧ 2 < shortcutStep^[16] x ∧
      odds 16 x = 5 ∧ odds 8 y = 3 ∧
      shortcutStep^[16 + 4 * j + 8] (9 * x + 2) = shortcutStep^[16 + 4 * j] (9 * y + 2) ∧
      2 < shortcutStep^[16 + 4 * j] (9 * y + 2) ∧
      odds (16 + 4 * j + 8) (9 * x + 2) = 9 + 3 * j ∧ odds (16 + 4 * j) (9 * y + 2) = 7 + 3 * j := by
  obtain ⟨l1, l2, l3, l4⟩ := g1_low hv hx hy
  obtain ⟨w, h1, h2, h3⟩ := g1_high_x hx hg
  obtain ⟨k1, k2⟩ := g1_high_y hx hy h3
  have hbig : 3 ^ 11 ≤ 3 ^ (11 + 3 * j) * v :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
  rw [show (3:ℕ) ^ 11 = 177147 by norm_num] at hbig
  refine ⟨l1, l2, l3, l4, by rw [h1, k1], ?_, h2, k2⟩
  rw [k1]
  omega

theorem phi_zero {x : ℕ} (h4 : x % 4 = 0) (h64 : x % 64 ≠ 40) : Phi x = 0 := by
  unfold Phi
  rw [if_neg (by omega)]

/-- **First guard.** If `11 x + 32 = 2 ^ (16 + 4 j) v`, `v` odd, `3 ^ (11 + 3 j) v ≡ 29 mod 256`, then
`y = (9 x - 2208) / 256` is a positive integer, `Φ x = Φ y = 0`, and whenever exactly arm `i` of `x`
reaches `1`, exactly arm `i` of `y` does, with strictly smaller rank (two fewer odd steps). -/
theorem guard_one {x v j : ℕ} (hv : v % 2 = 1) (hx : 11 * x + 32 = 2 ^ (16 + 4 * j) * v)
    (hg : 3 ^ (11 + 3 * j) * v % 256 = 29) :
    ∃ y, 256 * y + 2208 = 9 * x ∧ 0 < y ∧ Phi x = 0 ∧ Phi y = 0 ∧
      ∀ i, ExactlyArm i x → ExactlyArm i y ∧ LexLt (rank i y) (rank i x) := by
  obtain ⟨m, hm⟩ : ∃ m, m = 16 ^ j * v := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hm]; exact Nat.mul_pos (by positivity) (by omega)
  have h2N : (2:ℕ) ^ (16 + 4 * j) = 65536 * 16 ^ j := by rw [pow_add, pow_mul]; norm_num
  have hxm : 11 * x + 32 = 65536 * m := by rw [hx, h2N, hm]; ring
  have hy : 256 * ((9 * x - 2208) / 256) + 2208 = 9 * x := by omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := guard_one_contacts hv hx hg hy
  have hPx : Phi x = 0 := phi_zero (by omega) (by omega)
  have hPy : Phi ((9 * x - 2208) / 256) = 0 := phi_zero (by omega) (by omega)
  refine ⟨_, hy, by omega, hPx, hPy, ?_⟩
  exact descent (ax := 16) (ay := 8) (bx := 16 + 4 * j + 8) (b2 := 16 + 4 * j)
    rfl c1.symm c5 rfl c2 c6 (by rw [hPx, hPy]) (by omega) (by omega)

/-! ## Second guard: four rows, `16 y = x - 32` -/

/-- **Second guard, one row, the contacts.** Row data: `N = 13 + r + 4 j`, `Z = 3 ^ (b + 3 j) v ≡ s
mod 2 ^ k`, upper numerators `A`, `C` at clocks `N`, `N - 4` on the four-step loop, common final
numerator `u` after `k` more steps. Low clocks `8 / 4`, high clocks `N + k / N + k - 4`, equal odd
counts, contacts above `2`. -/
theorem row_contacts {x v j y r b d k s : ℕ} {A C u : ℤ} {eA eC o p : ℕ}
    (hv : v % 2 = 1) (hx : 11 * x + 32 = 2 ^ (13 + r + 4 * j) * v)
    (hZ : 3 ^ (b + 3 * j) * v % 2 ^ k = s) (hy : 16 * y + 32 = x)
    (hA : W 11 (13 + r) (-266) = (A, eA)) (hC : W 11 (9 + r) (-194) = (C, eC))
    (hcA : W 11 4 A = (A, 3)) (hcC : W 11 4 C = (C, 3))
    (heA : eA + 2 = d + b) (heC : eC + 2 = b)
    (hfA : W 11 k (A + 3 ^ d * s) = (u, o)) (hfC : W 11 k (C + s) = (u, p)) (hp : p = o + d)
    (hu : ∀ t : ℕ, 3 ^ b ≤ 2 ^ k * t + s → 22 < u + 3 ^ p * t) :
    shortcutStep^[8] x = shortcutStep^[4] y ∧ 2 < shortcutStep^[8] x ∧
      odds 8 x = 1 ∧ odds 4 y = 1 ∧
      shortcutStep^[13 + r + 4 * j + k] (9 * x + 2) =
        shortcutStep^[9 + r + 4 * j + k] (9 * y + 2) ∧
      2 < shortcutStep^[9 + r + 4 * j + k] (9 * y + 2) ∧
      odds (13 + r + 4 * j + k) (9 * x + 2) = odds (9 + r + 4 * j + k) (9 * y + 2) := by
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (r + 4 * j) * v := ⟨_, rfl⟩
  have hvpos : 0 < v := by omega
  have hqpos : 0 < q := by rw [hq]; exact Nat.mul_pos (by positivity) hvpos
  have hxq : 11 * x + 32 = 8192 * q := by
    rw [hx, hq, show 13 + r + 4 * j = 13 + (r + 4 * j) by ring, pow_add]; ring
  have hyq : 11 * y + 24 = 512 * q := by omega
  have hqz : (2:ℤ) ^ (13 + r + 4 * j) * v = 8192 * q := by
    rw [hq, show 13 + r + 4 * j = 13 + (r + 4 * j) by ring, pow_add]; push_cast; ring
  have hqz' : (2:ℤ) ^ (9 + r + 4 * j) * v = 512 * q := by
    rw [hq, show 9 + r + 4 * j = 9 + (r + 4 * j) by ring, pow_add]; push_cast; ring
  -- low arms
  obtain ⟨lx1, lx2⟩ := run_from (D := 11) (by norm_num) (t := 8) (z := x) (a := -32) (w := 32 * q)
    (r := 1) (c := 1) (by norm_num; omega) (by decide)
  obtain ⟨ly1, ly2⟩ := run_from (D := 11) (by norm_num) (t := 4) (z := y) (a := -24) (w := 32 * q)
    (r := 1) (c := 1) (by norm_num; omega) (by decide)
  rw [show (3:ℤ) ^ 1 = 3 by norm_num] at lx1 ly1
  -- the class variable Z = 2^k t + s
  set Z := 3 ^ (b + 3 * j) * v with hZdef
  have hZs : Z = 2 ^ k * (Z / 2 ^ k) + s := by rw [← hZ]; exact (Nat.div_add_mod Z (2 ^ k)).symm
  set t := Z / 2 ^ k with htdef
  have hZb : 3 ^ b ≤ Z :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.le_mul_of_pos_right _ hvpos)
  have hZz : ((Z:ℕ):ℤ) = 2 ^ k * (t:ℤ) + s := by exact_mod_cast hZs
  -- high arm of x up to clock N
  have hWA : W 11 (13 + r + 4 * j) (-266) = (A, eA + 3 * j) := by
    rw [W_add, hA]; simp only [W_cycle 11 A hcA j]
  have hxz : (11:ℤ) * x + 32 = 8192 * q := by exact_mod_cast hxq
  obtain ⟨hx1, hx2⟩ := run_from (D := 11) (by norm_num) (t := 13 + r + 4 * j) (z := 9 * x + 2)
    (a := -266) (w := 9 * v) (by push_cast; linear_combination 9 * hxz - 9 * hqz) hWA
  set H := shortcutStep^[13 + r + 4 * j] (9 * x + 2) with hHdef
  have e3 : (3:ℤ) ^ (eA + 3 * j) * 9 = 3 ^ d * 3 ^ (b + 3 * j) := by
    have he : eA + 3 * j + 2 = d + (b + 3 * j) := by omega
    calc (3:ℤ) ^ (eA + 3 * j) * 9 = 3 ^ (eA + 3 * j + 2) := by ring
      _ = 3 ^ (d + (b + 3 * j)) := by rw [he]
      _ = 3 ^ d * 3 ^ (b + 3 * j) := by rw [pow_add]
  have hHa : ((11:ℕ):ℤ) * (H:ℤ) = (A + 3 ^ d * s) + 2 ^ k * (3 ^ d * t) := by
    rw [hx1]
    have : (3:ℤ) ^ (eA + 3 * j) * (9 * v) = 3 ^ d * ((Z:ℕ):ℤ) := by
      rw [hZdef]; push_cast; linear_combination (v:ℤ) * e3
    rw [this, hZz]; ring
  obtain ⟨kx1, kx2⟩ := run_from (D := 11) (by norm_num) (t := k) (z := H) hHa hfA
  -- high arm of y up to clock N - 4
  have hWC : W 11 (9 + r + 4 * j) (-194) = (C, eC + 3 * j) := by
    rw [W_add, hC]; simp only [W_cycle 11 C hcC j]
  have hyz : (11:ℤ) * y + 24 = 512 * q := by exact_mod_cast hyq
  obtain ⟨hy1, hy2⟩ := run_from (D := 11) (by norm_num) (t := 9 + r + 4 * j) (z := 9 * y + 2)
    (a := -194) (w := 9 * v) (by push_cast; linear_combination 9 * hyz - 9 * hqz') hWC
  set G := shortcutStep^[9 + r + 4 * j] (9 * y + 2) with hGdef
  have hGa : ((11:ℕ):ℤ) * (G:ℤ) = (C + s) + 2 ^ k * (t:ℤ) := by
    rw [hy1]
    have : (3:ℤ) ^ (eC + 3 * j) * (9 * v) = ((Z:ℕ):ℤ) := by
      rw [hZdef]; push_cast
      rw [show b + 3 * j = eC + 3 * j + 2 by omega]; ring
    rw [this, hZz]; ring
  obtain ⟨ky1, ky2⟩ := run_from (D := 11) (by norm_num) (t := k) (z := G) hGa hfC
  have hpow : (3:ℤ) ^ o * (3 ^ d * t) = 3 ^ p * t := by rw [hp, pow_add]; ring
  rw [hpow] at kx1
  have hpos := hu t (by omega)
  refine ⟨by omega, by omega, lx2, ly2, ?_, ?_, ?_⟩
  · rw [show 13 + r + 4 * j + k = k + (13 + r + 4 * j) by ring,
      iterate_add_apply shortcutStep k (13 + r + 4 * j), ← hHdef,
      show 9 + r + 4 * j + k = k + (9 + r + 4 * j) by ring,
      iterate_add_apply shortcutStep k (9 + r + 4 * j), ← hGdef]
    have : ((11:ℕ):ℤ) * (shortcutStep^[k] H : ℕ) = ((11:ℕ):ℤ) * (shortcutStep^[k] G : ℕ) := by
      rw [kx1, ky1]
    have h11 : ((11:ℕ):ℤ) ≠ 0 := by norm_num
    exact_mod_cast mul_left_cancel₀ h11 this
  · rw [show 9 + r + 4 * j + k = k + (9 + r + 4 * j) by ring,
      iterate_add_apply shortcutStep k (9 + r + 4 * j), ← hGdef]
    omega
  · rw [odds_add (13 + r + 4 * j) k (9 * x + 2), odds_add (9 + r + 4 * j) k (9 * y + 2), ← hHdef,
      ← hGdef, hx2, hy2, kx2, ky2]
    omega

/-- **Second guard, one row.** -/
theorem row_descent {x v j n r b d k s : ℕ} {A C u : ℤ} {eA eC o p : ℕ}
    (hn : n = 13 + r) (hv : v % 2 = 1) (hx : 11 * x + 32 = 2 ^ (n + 4 * j) * v)
    (hZ : 3 ^ (b + 3 * j) * v % 2 ^ k = s)
    (hA : W 11 (13 + r) (-266) = (A, eA)) (hC : W 11 (9 + r) (-194) = (C, eC))
    (hcA : W 11 4 A = (A, 3)) (hcC : W 11 4 C = (C, 3))
    (heA : eA + 2 = d + b) (heC : eC + 2 = b)
    (hfA : W 11 k (A + 3 ^ d * s) = (u, o)) (hfC : W 11 k (C + s) = (u, p)) (hp : p = o + d)
    (hu : ∀ t : ℕ, 3 ^ b ≤ 2 ^ k * t + s → 22 < u + 3 ^ p * t) :
    ∃ y, 16 * y + 32 = x ∧ 0 < y ∧ Phi x = 0 ∧ Phi y = 0 ∧
      ∀ i, ExactlyArm i x → ExactlyArm i y ∧ LexLt (rank i y) (rank i x) := by
  subst hn
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (r + 4 * j) * v := ⟨_, rfl⟩
  have hqpos : 0 < q := by rw [hq]; exact Nat.mul_pos (by positivity) (by omega)
  have hxq : 11 * x + 32 = 8192 * q := by
    rw [hx, hq, show 13 + r + 4 * j = 13 + (r + 4 * j) by ring, pow_add]; ring
  have hy : 16 * ((x - 32) / 16) + 32 = x := by omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ :=
    row_contacts hv hx hZ hy hA hC hcA hcC heA heC hfA hfC hp hu
  have hPx : Phi x = 0 := phi_zero (by omega) (by omega)
  have hPy : Phi ((x - 32) / 16) = 0 := phi_zero (by omega) (by omega)
  refine ⟨_, hy, by omega, hPx, hPy, ?_⟩
  exact descent (ax := 8) (ay := 4) (bx := 13 + r + 4 * j + k) (b2 := 9 + r + 4 * j + k)
    rfl c1.symm c5 rfl c2 c6 (by rw [hPx, hPy]) (by omega) (by omega)

/-- The four rows `(n, b, k, s)` of the second guard. -/
def GuardTwoRow (n b k s : ℕ) : Prop :=
  (n, b, k, s) = (13, 6, 15, 7395) ∨ (n, b, k, s) = (14, 7, 5, 27) ∨
    (n, b, k, s) = (15, 8, 6, 61) ∨ (n, b, k, s) = (16, 8, 8, 167)

/-- **Second guard.** If `11 x + 32 = 2 ^ (n + 4 j) v`, `v` odd, `3 ^ (b + 3 j) v ≡ s mod 2 ^ k` for one
of the four rows, then `y = (x - 32) / 16` is a positive integer, `Φ x = Φ y = 0`, and whenever exactly
arm `i` of `x` reaches `1`, exactly arm `i` of `y` does, with strictly smaller rank (equal odd counts,
time four less). -/
theorem guard_two {x v j n b k s : ℕ} (hrow : GuardTwoRow n b k s) (hv : v % 2 = 1)
    (hx : 11 * x + 32 = 2 ^ (n + 4 * j) * v) (hZ : 3 ^ (b + 3 * j) * v % 2 ^ k = s) :
    ∃ y, 16 * y + 32 = x ∧ 0 < y ∧ Phi x = 0 ∧ Phi y = 0 ∧
      ∀ i, ExactlyArm i x → ExactlyArm i y ∧ LexLt (rank i y) (rank i x) := by
  rcases hrow with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  · exact row_descent (r := 0) (d := 3) (A := -38) (C := -23) (u := 499) (eA := 7) (eC := 4)
      (o := 4) (p := 7) rfl hv hx hZ (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide) rfl (fun t _ => by have h0 : (0:ℤ) ≤ 3 ^ 7 * (t:ℤ) := (by positivity); linarith)
  · exact row_descent (r := 1) (d := 2) (A := -19) (C := -29) (u := 7) (eA := 7) (eC := 5)
      (o := 0) (p := 2) rfl hv hx hZ (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide) rfl (fun t ht => by norm_num at ht ⊢; omega)
  · exact row_descent (r := 2) (d := 2) (A := -23) (C := -38) (u := 25) (eA := 8) (eC := 6)
      (o := 1) (p := 3) rfl hv hx hZ (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide) rfl (fun t _ => by have h0 : (0:ℤ) ≤ 3 ^ 3 * (t:ℤ) := (by positivity); linarith)
  · exact row_descent (r := 3) (d := 3) (A := -29) (C := -19) (u := 58) (eA := 9) (eC := 6)
      (o := 1) (p := 4) rfl hv hx hZ (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide) rfl (fun t _ => by have h0 : (0:ℤ) ≤ 3 ^ 4 * (t:ℤ) := (by positivity); linarith)

/-! ## The rank consumer -/

/-- A minimum of the time rank among positive inputs with exactly one successful arm. -/
def IsRankMin (x : ℕ) : Prop :=
  0 < x ∧ ∃ i, ExactlyArm i x ∧ ∀ y i', 0 < y → ExactlyArm i' y → ¬ LexLt (rank i' y) (rank i x)

/-- The first guard class. -/
def GuardOne (x : ℕ) : Prop :=
  ∃ v j, v % 2 = 1 ∧ 11 * x + 32 = 2 ^ (16 + 4 * j) * v ∧ 3 ^ (11 + 3 * j) * v % 256 = 29

/-- The second guard class. -/
def GuardTwo (x : ℕ) : Prop :=
  ∃ v j n b k s, GuardTwoRow n b k s ∧ v % 2 = 1 ∧ 11 * x + 32 = 2 ^ (n + 4 * j) * v ∧
    3 ^ (b + 3 * j) * v % 2 ^ k = s

/-- **Consumer.** No rank minimum lies in the first guard class. -/
theorem not_guardOne_of_rankMin {x : ℕ} (h : IsRankMin x) : ¬ GuardOne x := by
  rintro ⟨v, j, hv, hx, hg⟩
  obtain ⟨_, i, hi, hmin⟩ := h
  obtain ⟨y, _, hy, _, _, hd⟩ := guard_one hv hx hg
  obtain ⟨hyi, hlt⟩ := hd i hi
  exact hmin y i hy hyi hlt

/-- **Consumer.** No rank minimum lies in the second guard class. -/
theorem not_guardTwo_of_rankMin {x : ℕ} (h : IsRankMin x) : ¬ GuardTwo x := by
  rintro ⟨v, j, n, b, k, s, hrow, hv, hx, hZ⟩
  obtain ⟨_, i, hi, hmin⟩ := h
  obtain ⟨y, _, hy, _, _, hd⟩ := guard_two hrow hv hx hZ
  obtain ⟨hyi, hlt⟩ := hd i hi
  exact hmin y i hy hyi hlt

end CollatzConjecture.GuardedEvenSReturns
