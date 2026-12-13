import Collatz.Community.Ledger.GuardedEvenSReturns

/-!
# High-first and adaptive returns of `S` at `11 x + 32`, beyond the guards `29` and `157`

Formalizes the new guarded families of @erichou's notes n-4a1cdc7188 (high-first exits) and
n-e9de91fdee (adaptive `M + 14` exits) at the time rank of @anton's n-587ae2061b, reusing the
definitions of `GuardedEvenSReturns` (part lean-8deb9717779d): `T = shortcutStep`, the arms
`S_0 x = x`, `S_1 x = 9 x + 2`, `ExactlyArm`, the rank `(o + 2 i + Φ, Φ, h, x)` with `o`, `h` the odd
steps and steps before the first `1`, `Φ x = 1` iff `4 ∤ x` or `x ≡ 40 mod 64`, and `LexLt`.

* `familyA`: `11 x + 32 = 2 ^ N v`, `v` odd, `N = n + 12 t`, `L = T^N x`, `(n, L mod 2^d, d)` one of
  `(16,51,7)`, `(20,118,13)`, `(20,354,13)`, `(24,3,4)`; `128 y = 9 x - 32`. High clocks `11 / 4`,
  low clocks `N + d / N + d - 7`, two odd steps saved on both arms, `Φ x = 0`, `Φ y = 1`
  (`low_contact`, `high_A`).
* `familyB`: `n = 16`, `L ≡ 101 mod 256`, `2048 y = 243 x - 224`. High clocks `11 / 0`, low clocks
  `N + 8 / N - 3`, five odd steps saved, `Φ x = 0`, `Φ y = 1` (`low_contact`, `high_B`).
* `familyC`: `3 ^ 11 x + 473632 = 2 ^ M s`, `M ≥ 32`, `s` odd; for `(k, p, u, C)` one of
  `(4, 2, 7, 160)`, `(5, 0, 5, 32)` with `3 ^ (M - 17 - k) s ≡ 2431 mod 2^14`, `2^u y = 3^p x - C`.
  Low clocks `30 / 30 - u`, high clocks `M + 14 / M + 14 - u`, `p` odd steps saved on both arms
  (for `p = 0` both clocks drop by five), `Φ x = Φ y = 0` (`rowC_one`, `rowC_two`).

In every family the unique successful arm `i` of `x` is the unique successful arm of the positive
integer `y`, with strictly smaller rank; all contacts exceed `2`. The consumers
`not_familyA_of_rankMin`, `not_familyB_of_rankMin`, `not_familyC_of_rankMin` remove the three
whole classes from a rank minimum (`GuardedEvenSReturns.IsRankMin`).

Method (uniform in `t` and `M`, no case enumeration over them): numerators of denominator `11`
(families A, B) and `3^11` (family C) via `GuardedEvenSReturns.bridge` / `run_from`, the affine law,
twelve-step loops of the low phases (`W_loop`), and the fixed point `-1` of the signed high arm in
family C (`W_negone`). The low suffixes are read in denominator `1`.
-/

namespace CollatzConjecture.HighFirstEvenSReturns
open Function CollatzConjecture.GuardedEvenSReturns

/-! ## Generic tools -/

/-- A numerator on a `p`-step loop with `c` odd steps stays there. -/
theorem W_loop (D r : ℤ) (p c : ℕ) (h : W D p r = (r, c)) : ∀ j : ℕ, W D (p * j) r = (r, c * j)
  | 0 => by simp [W_zero]
  | j + 1 => by
    rw [show p * (j + 1) = p + p * j by ring, W_add, h]
    dsimp only
    rw [W_loop D r p c h j]
    congr 1
    all_goals (try dsimp only)
    all_goals ring

/-- The signed high value `-1` (numerator `-3^11`) is a fixed point using one odd step per step. -/
theorem W_negone : ∀ e : ℕ, W 177147 e (-177147) = (-177147, e)
  | 0 => rfl
  | e + 1 => by
    rw [W_succ, show U 177147 (-177147) = -177147 by decide, W_negone e,
      if_pos (by decide : (-177147 : ℤ) % 2 = 1)]
    exact Prod.ext rfl (by dsimp only; omega)

theorem phi_one {y : ℕ} (h : y % 2 = 1) : Phi y = 1 := by
  unfold Phi
  rw [if_pos (Or.inl (by omega))]

/-- **Descent with a `Φ` step.** Contacts above `2` on both arms; on each arm the odd count plus `Φ`
drops strictly. -/
theorem descent_phi {x y c0 c1 ax ay bx b2 : ℕ}
    (h0x : shortcutStep^[ax] x = c0) (h0y : shortcutStep^[ay] y = c0)
    (h1x : shortcutStep^[bx] (9 * x + 2) = c1) (h1y : shortcutStep^[b2] (9 * y + 2) = c1)
    (hc0 : 2 < c0) (hc1 : 2 < c1)
    (h0 : odds ay y + Phi y < odds ax x + Phi x)
    (h1 : odds b2 (9 * y + 2) + Phi y < odds bx (9 * x + 2) + Phi x) :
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
    rw [arm_zero, arm_zero, ex1, ex2, ey1, ey2]
    exact Or.inl (by dsimp only; omega)
  · rw [arm_one] at hi
    have hc : Hits c1 := i1x.mp hi
    obtain ⟨ex1, ex2⟩ := f1x hc
    obtain ⟨ey1, ey2⟩ := f1y hc
    unfold rank LexLt
    rw [arm_one, arm_one, ex1, ex2, ey1, ey2]
    exact Or.inl (by dsimp only; omega)

/-! ## Families A and B: the low arm -/

/-- **Low contact.** `11 x = -32 + 2^(n + 12 t) v`, `11 y = -5 + 2^(n' + 12 t) 3^e v`; the low
numerators run to the loop phases `A`, `B = 11 c + 3^m A` (twelve steps, four odds per loop), so
`T^(n' + 12 t) y = 3^m L + c` for `L = T^(n + 12 t) x`. If `L ≡ r mod 2^d` and the `d`-step words at
`r` and `3^m r + c` meet at `E` with `k` and `k - m` odd steps, then the low arms meet after `d` more
steps, `e` odd steps cheaper at `y`, above `2`. -/
theorem low_contact {x y v n n' t a0 b0 m d r E k k' e : ℕ} {A B c : ℤ}
    (hv : v % 2 = 1)
    (hx : 11 * x + 32 = 2 ^ (n + 12 * t) * v)
    (hy : 11 * y + 5 = 2 ^ (n' + 12 * t) * (3 ^ e * v))
    (hA : W 11 n (-32) = (A, a0)) (hcA : W 11 12 A = (A, 4))
    (hB : W 11 n' (-5) = (B, b0)) (hcB : W 11 12 B = (B, 4))
    (hBA : B = 11 * c + 3 ^ m * A) (hb : b0 + e = a0 + m)
    (hL : shortcutStep^[n + 12 * t] x % 2 ^ d = r)
    (hr : W 1 d (r : ℤ) = ((E : ℤ), k)) (hr' : W 1 d (3 ^ m * (r : ℤ) + c) = ((E : ℤ), k'))
    (hk : k' + m = k)
    (hcont : ∀ w : ℤ, 0 ≤ w → A + 3 ^ a0 ≤ 11 * ((r : ℤ) + 2 ^ d * w) →
      2 < (E : ℤ) + 3 ^ k * w) :
    shortcutStep^[n + 12 * t + d] x = shortcutStep^[n' + 12 * t + d] y ∧
      2 < shortcutStep^[n + 12 * t + d] x ∧
      odds (n' + 12 * t + d) y + e = odds (n + 12 * t + d) x := by
  have hWA : W 11 (n + 12 * t) (-32) = (A, a0 + 4 * t) := by
    rw [W_add, hA]; simp only [W_loop 11 A 12 4 hcA t]
  have hWB : W 11 (n' + 12 * t) (-5) = (B, b0 + 4 * t) := by
    rw [W_add, hB]; simp only [W_loop 11 B 12 4 hcB t]
  have hxz : (11 : ℤ) * x + 32 = 2 ^ (n + 12 * t) * v := by exact_mod_cast hx
  have hyz : (11 : ℤ) * y + 5 = 2 ^ (n' + 12 * t) * (3 ^ e * v) := by exact_mod_cast hy
  obtain ⟨lx1, lx2⟩ := run_from (D := 11) (by norm_num) (t := n + 12 * t) (z := x) (a := -32)
    (w := (v : ℤ)) (by push_cast; linear_combination hxz) hWA
  obtain ⟨ly1, ly2⟩ := run_from (D := 11) (by norm_num) (t := n' + 12 * t) (z := y) (a := -5)
    (w := 3 ^ e * (v : ℤ)) (by push_cast; linear_combination hyz) hWB
  obtain ⟨L, hLdef⟩ : ∃ L, shortcutStep^[n + 12 * t] x = L := ⟨_, rfl⟩
  obtain ⟨Ly, hLydef⟩ : ∃ Ly, shortcutStep^[n' + 12 * t] y = Ly := ⟨_, rfl⟩
  rw [hLdef] at lx1 hL
  rw [hLydef] at ly1
  push_cast at lx1 ly1
  obtain ⟨w, hw⟩ : ∃ w, L = r + 2 ^ d * w :=
    ⟨L / 2 ^ d, by rw [← hL]; exact (Nat.mod_add_div L (2 ^ d)).symm⟩
  have e1 : (3 : ℤ) ^ (b0 + 4 * t) * (3 ^ e * v) = 3 ^ m * (3 ^ (a0 + 4 * t) * v) := by
    have : (3 : ℤ) ^ (b0 + 4 * t) * 3 ^ e = 3 ^ m * 3 ^ (a0 + 4 * t) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    linear_combination (v : ℤ) * this
  have h11 : (11 : ℤ) * Ly = 11 * (3 ^ m * L + c) := by
    linear_combination ly1 + e1 - 3 ^ m * lx1 + hBA
  have hLy : (Ly : ℤ) = 3 ^ m * L + c := mul_left_cancel₀ (by norm_num : (11 : ℤ) ≠ 0) h11
  have hLz : ((1 : ℕ) : ℤ) * (L : ℤ) = (r : ℤ) + 2 ^ d * (w : ℤ) := by rw [hw]; push_cast; ring
  obtain ⟨tx1, tx2⟩ := run_from (D := 1) (by norm_num) (t := d) (z := L) (a := r) (w := w) hLz hr
  have hLyz : ((1 : ℕ) : ℤ) * (Ly : ℤ) = (3 ^ m * (r : ℤ) + c) + 2 ^ d * (3 ^ m * (w : ℤ)) := by
    rw [hLy, hw]; push_cast; ring
  obtain ⟨ty1, ty2⟩ := run_from (D := 1) (by norm_num) (t := d) (z := Ly)
    (a := 3 ^ m * (r : ℤ) + c) (w := 3 ^ m * (w : ℤ)) hLyz hr'
  have e3 : (3 : ℤ) ^ k' * (3 ^ m * w) = 3 ^ k * w := by rw [← hk, pow_add]; ring
  push_cast at tx1 ty1
  have hfin : ((shortcutStep^[d] L : ℕ) : ℤ) = ((shortcutStep^[d] Ly : ℕ) : ℤ) := by
    linear_combination tx1 - ty1 - e3
  have hv1 : (1 : ℤ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hp : (3 : ℤ) ^ a0 ≤ 3 ^ (a0 + 4 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp' : (3 : ℤ) ^ a0 ≤ 3 ^ (a0 + 4 * t) * v := by
    have : (0 : ℤ) ≤ 3 ^ (a0 + 4 * t) := by positivity
    nlinarith
  have hwL : (L : ℤ) = r + 2 ^ d * w := by rw [hw]; push_cast; ring
  have hc2 := hcont w (by positivity) (by rw [← hwL]; linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [show n + 12 * t + d = d + (n + 12 * t) by ring, iterate_add_apply, hLdef,
      show n' + 12 * t + d = d + (n' + 12 * t) by ring, iterate_add_apply, hLydef]
    exact_mod_cast hfin
  · rw [show n + 12 * t + d = d + (n + 12 * t) by ring, iterate_add_apply, hLdef]
    have : (2 : ℤ) < ((shortcutStep^[d] L : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  · rw [odds_add (n' + 12 * t) d y, odds_add (n + 12 * t) d x, hLdef, hLydef, lx2, ly2, tx2, ty2]
    omega

/-! ## Families A and B: the high arm -/

/-- **High contact, family A.** High clocks `11 / 4`, odd counts `5 / 3`, contact above `2`. -/
theorem high_A {x y q : ℕ} (hx : 11 * x + 32 = 2048 * q) (hy : 11 * y + 5 = 144 * q)
    (hq : 0 < q) :
    shortcutStep^[11] (9 * x + 2) = shortcutStep^[4] (9 * y + 2) ∧
      2 < shortcutStep^[4] (9 * y + 2) ∧
      odds 11 (9 * x + 2) = 5 ∧ odds 4 (9 * y + 2) = 3 := by
  have hxz : (11 : ℤ) * x + 32 = 2048 * q := by exact_mod_cast hx
  have hyz : (11 : ℤ) * y + 5 = 144 * q := by exact_mod_cast hy
  obtain ⟨a1, a2⟩ := run_from (D := 11) (by norm_num) (t := 11) (z := 9 * x + 2) (a := -266)
    (w := 9 * (q : ℤ)) (r := -23) (c := 5) (by push_cast; linear_combination 9 * hxz) (by decide)
  obtain ⟨b1, b2⟩ := run_from (D := 11) (by norm_num) (t := 4) (z := 9 * y + 2) (a := -23)
    (w := 81 * (q : ℤ)) (r := -23) (c := 3) (by push_cast; linear_combination 9 * hyz) (by decide)
  rw [show (3 : ℤ) ^ 5 = 243 by norm_num] at a1
  rw [show (3 : ℤ) ^ 3 = 27 by norm_num] at b1
  push_cast at a1 b1
  exact ⟨by omega, by omega, a2, b2⟩

/-- **High contact, family B.** `T^11 (9 x + 2) = 9 y + 2` (target clock `0`), five odd steps. -/
theorem high_B {x y q : ℕ} (hx : 11 * x + 32 = 2048 * q) (hy : 11 * y + 5 = 243 * q)
    (hq : 0 < q) :
    shortcutStep^[11] (9 * x + 2) = 9 * y + 2 ∧ 2 < 9 * y + 2 ∧ odds 11 (9 * x + 2) = 5 := by
  have hxz : (11 : ℤ) * x + 32 = 2048 * q := by exact_mod_cast hx
  obtain ⟨a1, a2⟩ := run_from (D := 11) (by norm_num) (t := 11) (z := 9 * x + 2) (a := -266)
    (w := 9 * (q : ℤ)) (r := -23) (c := 5) (by push_cast; linear_combination 9 * hxz) (by decide)
  rw [show (3 : ℤ) ^ 5 = 243 by norm_num] at a1
  push_cast at a1
  exact ⟨by omega, by omega, a2⟩

/-! ## Family A: `128 y = 9 x - 32` -/

/-- **Family A, one row.** -/
theorem rowA_descent {x v t n s r d a0 b0 m E k k' : ℕ} {A B c : ℤ} (hn : n = 11 + s)
    (hv : v % 2 = 1) (hx : 11 * x + 32 = 2 ^ (n + 12 * t) * v)
    (hL : shortcutStep^[n + 12 * t] x % 2 ^ d = r)
    (hA : W 11 n (-32) = (A, a0)) (hcA : W 11 12 A = (A, 4))
    (hB : W 11 (4 + s) (-5) = (B, b0)) (hcB : W 11 12 B = (B, 4))
    (hBA : B = 11 * c + 3 ^ m * A) (hb : b0 + 2 = a0 + m)
    (hr : W 1 d (r : ℤ) = ((E : ℤ), k)) (hr' : W 1 d (3 ^ m * (r : ℤ) + c) = ((E : ℤ), k'))
    (hk : k' + m = k)
    (hcont : ∀ w : ℤ, 0 ≤ w → A + 3 ^ a0 ≤ 11 * ((r : ℤ) + 2 ^ d * w) →
      2 < (E : ℤ) + 3 ^ k * w) :
    ∃ y, 128 * y + 32 = 9 * x ∧ 0 < y ∧ Phi x = 0 ∧ Phi y = 1 ∧
      ∀ i, ExactlyArm i x → ExactlyArm i y ∧ LexLt (rank i y) (rank i x) := by
  subst hn
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (s + 12 * t) * v := ⟨_, rfl⟩
  have hqpos : 0 < q := by rw [hq]; exact Nat.mul_pos (by positivity) (by omega)
  have hxq : 11 * x + 32 = 2048 * q := by rw [hx, hq]; ring
  obtain ⟨y, hy⟩ : ∃ y, 128 * y + 32 = 9 * x := ⟨(9 * x - 32) / 128, by omega⟩
  have hyq : 11 * y + 5 = 144 * q := by omega
  have hy' : 11 * y + 5 = 2 ^ (4 + s + 12 * t) * (3 ^ 2 * v) := by rw [hyq, hq]; ring
  obtain ⟨l1, l2, l3⟩ :=
    low_contact (e := 2) hv hx hy' hA hcA hB hcB hBA hb hL hr hr' hk hcont
  obtain ⟨h1, h2, h3, h4⟩ := high_A hxq hyq hqpos
  have hPx : Phi x = 0 := phi_zero (by omega) (by omega)
  have hPy : Phi y = 1 := phi_one (by omega)
  refine ⟨y, hy, by omega, hPx, hPy, ?_⟩
  exact descent_phi (ax := 11 + s + 12 * t + d) (ay := 4 + s + 12 * t + d) (bx := 11) (b2 := 4)
    rfl l1.symm h1 rfl l2 h2 (by rw [hPx, hPy]; omega) (by rw [hPx, hPy]; omega)

/-- The four rows `(n, r, d)` of family A. -/
def RowA (n r d : ℕ) : Prop :=
  (n, r, d) = (16, 51, 7) ∨ (n, r, d) = (20, 118, 13) ∨ (n, r, d) = (20, 354, 13) ∨
    (n, r, d) = (24, 3, 4)

/-- **Family A.** If `11 x + 32 = 2 ^ (n + 12 t) v`, `v` odd, and `L = T^(n + 12 t) x ≡ r mod 2^d`
for one of the four rows, then `y = (9 x - 32) / 128` is a positive integer, `Φ x = 0`, `Φ y = 1`, and
whenever exactly arm `i` of `x` reaches `1`, exactly arm `i` of `y` does, with strictly smaller rank
(high clocks `11 / 4`, low clocks `N + d / N + d - 7`, two odd steps saved on both arms). -/
theorem familyA {x v t n r d : ℕ} (hrow : RowA n r d) (hv : v % 2 = 1)
    (hx : 11 * x + 32 = 2 ^ (n + 12 * t) * v) (hL : shortcutStep^[n + 12 * t] x % 2 ^ d = r) :
    ∃ y, 128 * y + 32 = 9 * x ∧ 0 < y ∧ Phi x = 0 ∧ Phi y = 1 ∧
      ∀ i, ExactlyArm i x → ExactlyArm i y ∧ LexLt (rank i y) (rank i x) := by
  rcases hrow with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h
  · exact rowA_descent (n := 16) (s := 5) (a0 := 5) (b0 := 4) (m := 1) (E := 11) (k := 3) (k' := 2)
      (A := 16) (B := 4) (c := -4) rfl hv hx hL (by decide) (by decide) (by decide) (by decide)
      (by norm_num) rfl (by decide) (by decide) rfl
      (fun w hw _ => by have : (0 : ℤ) ≤ 3 ^ 3 * w := by positivity
                        push_cast; linarith)
  · exact rowA_descent (n := 20) (s := 9) (a0 := 5) (b0 := 6) (m := 3) (E := 11) (k := 6) (k' := 3)
      (A := 1) (B := 16) (c := -1) rfl hv hx hL (by decide) (by decide) (by decide) (by decide)
      (by norm_num) rfl (by decide) (by decide) rfl
      (fun w hw _ => by have : (0 : ℤ) ≤ 3 ^ 6 * w := by positivity
                        push_cast; linarith)
  · exact rowA_descent (n := 20) (s := 9) (a0 := 5) (b0 := 6) (m := 3) (E := 11) (k := 5) (k' := 2)
      (A := 1) (B := 16) (c := -1) rfl hv hx hL (by decide) (by decide) (by decide) (by decide)
      (by norm_num) rfl (by decide) (by decide) rfl
      (fun w hw _ => by have : (0 : ℤ) ≤ 3 ^ 5 * w := by positivity
                        push_cast; linarith)
  · exact rowA_descent (n := 24) (s := 13) (a0 := 7) (b0 := 6) (m := 1) (E := 2) (k := 2) (k' := 1)
      (A := 4) (B := 1) (c := -1) rfl hv hx hL (by decide) (by decide) (by decide) (by decide)
      (by norm_num) rfl (by decide) (by decide) rfl
      (fun w hw h => by push_cast at h ⊢; norm_num at h ⊢; omega)

/-! ## Family B: `n = 16`, `L ≡ 101 mod 256`, `2048 y = 243 x - 224` -/

/-- **Family B.** If `11 x + 32 = 2 ^ (16 + 12 t) v`, `v` odd, and `T^(16 + 12 t) x ≡ 101 mod 256`,
then `y = (243 x - 224) / 2048` is a positive integer, `Φ x = 0`, `Φ y = 1`, and whenever exactly arm
`i` of `x` reaches `1`, exactly arm `i` of `y` does, with strictly smaller rank (high clocks `11 / 0`,
low clocks `N + 8 / N - 3`, five odd steps saved on both arms). -/
theorem familyB {x v t : ℕ} (hv : v % 2 = 1) (hx : 11 * x + 32 = 2 ^ (16 + 12 * t) * v)
    (hL : shortcutStep^[16 + 12 * t] x % 256 = 101) :
    ∃ y, 2048 * y + 224 = 243 * x ∧ 0 < y ∧ Phi x = 0 ∧ Phi y = 1 ∧
      ∀ i, ExactlyArm i x → ExactlyArm i y ∧ LexLt (rank i y) (rank i x) := by
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (12 * t) * v := ⟨_, rfl⟩
  have hqpos : 0 < q := by rw [hq]; exact Nat.mul_pos (by positivity) (by omega)
  have hxq : 11 * x + 32 = 65536 * q := by rw [hx, hq]; ring
  obtain ⟨y, hy⟩ : ∃ y, 2048 * y + 224 = 243 * x := ⟨(243 * x - 224) / 2048, by omega⟩
  have hyq : 11 * y + 5 = 7776 * q := by omega
  have hy' : 11 * y + 5 = 2 ^ (5 + 12 * t) * (3 ^ 5 * v) := by rw [hyq, hq]; ring
  have hL' : shortcutStep^[16 + 12 * t] x % 2 ^ 8 = 101 := by
    rw [show (2 : ℕ) ^ 8 = 256 by norm_num]; exact hL
  obtain ⟨l1, l2, l3⟩ :=
    low_contact (n := 16) (n' := 5) (e := 5) (a0 := 5) (b0 := 2) (m := 2) (d := 8) (r := 101)
      (E := 11) (k := 3) (k' := 1) (A := 16) (B := 1) (c := -13) hv hx hy'
      (by decide) (by decide) (by decide) (by decide) (by norm_num) rfl hL' (by decide)
      (by decide) rfl
      (fun w hw _ => by have : (0 : ℤ) ≤ 3 ^ 3 * w := by positivity
                        push_cast; linarith)
  obtain ⟨h1, h2, h3⟩ := high_B (x := x) (y := y) (q := 32 * q) (by omega) (by omega) (by omega)
  have hPx : Phi x = 0 := phi_zero (by omega) (by omega)
  have hPy : Phi y = 1 := phi_one (by omega)
  refine ⟨y, hy, by omega, hPx, hPy, ?_⟩
  exact descent_phi (ax := 16 + 12 * t + 8) (ay := 5 + 12 * t + 8) (bx := 11) (b2 := 0)
    rfl l1.symm h1 rfl l2 h2 (by rw [hPx, hPy]; omega)
    (by rw [hPx, hPy, h3, odds_zero]; omega)

/-! ## Family C: `3 ^ 11 x + 473632 = 2 ^ M s`, adaptive `M + 14` exits -/

/-! ### Family C: certificates (kernel-checked numerator runs) -/

theorem cW30 : W 177147 30 (-473632) = (177147, 11) := by decide +kernel
theorem cW23 : W 177147 23 (-254736) = (177147, 9) := by decide +kernel
theorem cW25 : W 177147 25 (-191948) = (177147, 11) := by decide +kernel
theorem cW17 : W 177147 17 (-3908394) = (-177147, 9) := by decide +kernel
theorem cW14 : W 177147 14 (-1938330) = (-177147, 7) := by decide +kernel
theorem cW18 : W 177147 18 (-1373238) = (-177147, 10) := by decide +kernel
theorem cT81 : W 1 14 196910 = (974, 4) := by decide +kernel
theorem cT243 : W 1 14 590732 = (974, 3) := by decide +kernel
theorem cT1 : W 1 14 2430 = (974, 8) := by decide +kernel

theorem cancel3 {a b : ℕ} (h : (177147 : ℤ) * a = 177147 * b) : a = b := by
  have := mul_left_cancel₀ (by norm_num : (177147 : ℤ) ≠ 0) h
  exact_mod_cast this

/-! ### Family C: arithmetic of the two rows -/

/-- The residue of `x` modulo `2^13`, through the inverse `7987` of `3^11` modulo `2^13`. -/
theorem xres {x P : ℕ} (h : 177147 * x + 473632 = 4294967296 * P) : x % 8192 = 2976 := by
  have hz : (177147 : ℤ) * x + 473632 = 4294967296 * P := by exact_mod_cast h
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = 172714 * x := ⟨_, rfl⟩
  have h2 : (x : ℤ) + 8192 * Y + 3782898784 = 8192 * (4187488256 * P) := by
    linear_combination 7987 * hz + 8192 * hY
  clear hY hz h
  omega

theorem arithC1 {x P : ℕ} (h : 177147 * x + 473632 = 4294967296 * P) :
    ∃ y, 128 * y + 160 = 9 * x ∧ 177147 * y + 254736 = 301989888 * P ∧ 0 < y ∧
      x % 4 = 0 ∧ x % 64 = 32 ∧ y % 4 = 0 ∧ y % 64 = 16 := by
  have hx := xres h
  obtain ⟨y, hy⟩ : ∃ y, 128 * y + 160 = 9 * x := ⟨(9 * x - 160) / 128, by clear h; omega⟩
  have hyP : 177147 * y + 254736 = 301989888 * P := by
    have hz : (177147 : ℤ) * x + 473632 = 4294967296 * P := by exact_mod_cast h
    have hyz : (128 : ℤ) * y + 160 = 9 * x := by exact_mod_cast hy
    have e : (128 : ℤ) * (177147 * y + 254736) = 128 * (301989888 * P) := by
      linear_combination 177147 * hyz + 9 * hz
    have := mul_left_cancel₀ (by norm_num : (128 : ℤ) ≠ 0) e
    exact_mod_cast this
  refine ⟨y, hy, hyP, ?_⟩
  clear h hyP
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem arithC2 {x P : ℕ} (h : 177147 * x + 473632 = 4294967296 * P) :
    ∃ y, 32 * y + 32 = x ∧ 177147 * y + 191948 = 134217728 * P ∧ 0 < y ∧
      x % 4 = 0 ∧ x % 64 = 32 ∧ y % 4 = 0 ∧ y % 64 = 28 := by
  have hx := xres h
  obtain ⟨y, hy⟩ : ∃ y, 32 * y + 32 = x := ⟨(x - 32) / 32, by clear h; omega⟩
  have hyP : 177147 * y + 191948 = 134217728 * P := by
    have hz : (177147 : ℤ) * x + 473632 = 4294967296 * P := by exact_mod_cast h
    have hyz : (32 : ℤ) * y + 32 = x := by exact_mod_cast hy
    have e : (32 : ℤ) * (177147 * y + 191948) = 32 * (134217728 * P) := by
      linear_combination 177147 * hyz + hz
    have := mul_left_cancel₀ (by norm_num : (32 : ℤ) ≠ 0) e
    exact_mod_cast this
  refine ⟨y, hy, hyP, ?_⟩
  clear h hyP
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ### Family C: the arms -/

theorem C_low_x {x P : ℕ} (h : 177147 * x + 473632 = 4294967296 * P) :
    shortcutStep^[30] x = 1 + 4 * P ∧ odds 30 x = 11 := by
  have hz : (177147 : ℤ) * x + 473632 = 4294967296 * P := by exact_mod_cast h
  obtain ⟨l1, l2⟩ := run_from (D := 177147) (by norm_num) (t := 30) (z := x) (a := -473632)
    (w := 4 * (P : ℤ)) (r := 177147) (c := 11) (by push_cast; linear_combination hz) cW30
  refine ⟨cancel3 ?_, l2⟩
  push_cast at l1 ⊢
  linear_combination l1

theorem C_low_y1 {y P : ℕ} (h : 177147 * y + 254736 = 301989888 * P) :
    shortcutStep^[23] y = 1 + 4 * P ∧ odds 23 y = 9 := by
  have hz : (177147 : ℤ) * y + 254736 = 301989888 * P := by exact_mod_cast h
  obtain ⟨l1, l2⟩ := run_from (D := 177147) (by norm_num) (t := 23) (z := y) (a := -254736)
    (w := 36 * (P : ℤ)) (r := 177147) (c := 9) (by push_cast; linear_combination hz) cW23
  refine ⟨cancel3 ?_, l2⟩
  push_cast at l1 ⊢
  linear_combination l1

theorem C_low_y2 {y P : ℕ} (h : 177147 * y + 191948 = 134217728 * P) :
    shortcutStep^[25] y = 1 + 4 * P ∧ odds 25 y = 11 := by
  have hz : (177147 : ℤ) * y + 191948 = 134217728 * P := by exact_mod_cast h
  obtain ⟨l1, l2⟩ := run_from (D := 177147) (by norm_num) (t := 25) (z := y) (a := -191948)
    (w := 4 * (P : ℤ)) (r := 177147) (c := 11) (by push_cast; linear_combination hz) cW25
  refine ⟨cancel3 ?_, l2⟩
  push_cast at l1 ⊢
  linear_combination l1

/-- The high arm of `x` at clock `M = 32 + M'`: the signed value is `-1` from step `17` on. -/
theorem C_high_x {x s M' : ℕ} (h : 177147 * x + 473632 = 2 ^ (32 + M') * s) :
    shortcutStep^[32 + M'] (9 * x + 2) + 1 = 3 ^ (15 + M') * s ∧
      odds (32 + M') (9 * x + 2) = 24 + M' := by
  have hz : (177147 : ℤ) * x + 473632 = 2 ^ (32 + M') * s := by exact_mod_cast h
  have hW : W 177147 (32 + M') (-3908394) = (-177147, 24 + M') := by
    rw [show 32 + M' = 17 + (15 + M') by ring, W_add, cW17]
    simp only [W_negone]
    exact Prod.ext rfl (by dsimp only; omega)
  obtain ⟨l1, l2⟩ := run_from (D := 177147) (by norm_num) (t := 32 + M') (z := 9 * x + 2)
    (a := -3908394) (w := 9 * (s : ℤ)) (by push_cast; linear_combination 9 * hz) hW
  refine ⟨cancel3 ?_, l2⟩
  push_cast at l1 ⊢
  linear_combination l1

/-- The high arm of `y` in row `(4, 2, 7, 160)` at clock `M - 7`. -/
theorem C_high_y1 {y s M' : ℕ} (h : 177147 * y + 254736 = 2 ^ (25 + M') * (9 * s)) :
    shortcutStep^[25 + M'] (9 * y + 2) + 1 = 3 ^ (11 + M') * s ∧
      odds (25 + M') (9 * y + 2) = 18 + M' := by
  have hz : (177147 : ℤ) * y + 254736 = 2 ^ (25 + M') * (9 * s) := by exact_mod_cast h
  have hW : W 177147 (25 + M') (-1938330) = (-177147, 18 + M') := by
    rw [show 25 + M' = 14 + (11 + M') by ring, W_add, cW14]
    simp only [W_negone]
    exact Prod.ext rfl (by dsimp only; omega)
  obtain ⟨l1, l2⟩ := run_from (D := 177147) (by norm_num) (t := 25 + M') (z := 9 * y + 2)
    (a := -1938330) (w := 81 * (s : ℤ)) (by push_cast; linear_combination 9 * hz) hW
  refine ⟨cancel3 ?_, l2⟩
  push_cast at l1 ⊢
  linear_combination l1

/-- The high arm of `y` in row `(5, 0, 5, 32)` at clock `M - 5`. -/
theorem C_high_y2 {y s M' : ℕ} (h : 177147 * y + 191948 = 2 ^ (27 + M') * s) :
    shortcutStep^[27 + M'] (9 * y + 2) + 1 = 3 ^ (10 + M') * s ∧
      odds (27 + M') (9 * y + 2) = 19 + M' := by
  have hz : (177147 : ℤ) * y + 191948 = 2 ^ (27 + M') * s := by exact_mod_cast h
  have hW : W 177147 (27 + M') (-1373238) = (-177147, 19 + M') := by
    rw [show 27 + M' = 18 + (9 + M') by ring, W_add, cW18]
    simp only [W_negone]
    exact Prod.ext rfl (by dsimp only; omega)
  obtain ⟨l1, l2⟩ := run_from (D := 177147) (by norm_num) (t := 27 + M') (z := 9 * y + 2)
    (a := -1373238) (w := 9 * (s : ℤ)) (by push_cast; linear_combination 9 * hz) hW
  refine ⟨cancel3 ?_, l2⟩
  push_cast at l1 ⊢
  linear_combination l1

/-! ### Family C: the fourteen-step tails from `3^k z - 1` and `z - 1`, `z = 2431 + 2^14 a` -/

theorem tail81 {H a : ℕ} (h : H + 1 = 81 * (2431 + 16384 * a)) :
    shortcutStep^[14] H = 974 + 6561 * a ∧ odds 14 H = 4 := by
  have hz : (H : ℤ) + 1 = 81 * (2431 + 16384 * a) := by exact_mod_cast h
  obtain ⟨l1, l2⟩ := run_from (D := 1) (by norm_num) (t := 14) (z := H) (a := 196910)
    (w := 81 * (a : ℤ)) (r := 974) (c := 4) (by push_cast; linear_combination hz) cT81
  refine ⟨?_, l2⟩
  have : ((shortcutStep^[14] H : ℕ) : ℤ) = 974 + 6561 * a := by
    push_cast at l1; linear_combination l1
  exact_mod_cast this

theorem tail243 {H a : ℕ} (h : H + 1 = 243 * (2431 + 16384 * a)) :
    shortcutStep^[14] H = 974 + 6561 * a ∧ odds 14 H = 3 := by
  have hz : (H : ℤ) + 1 = 243 * (2431 + 16384 * a) := by exact_mod_cast h
  obtain ⟨l1, l2⟩ := run_from (D := 1) (by norm_num) (t := 14) (z := H) (a := 590732)
    (w := 243 * (a : ℤ)) (r := 974) (c := 3) (by push_cast; linear_combination hz) cT243
  refine ⟨?_, l2⟩
  have : ((shortcutStep^[14] H : ℕ) : ℤ) = 974 + 6561 * a := by
    push_cast at l1; linear_combination l1
  exact_mod_cast this

theorem tail1 {G a : ℕ} (h : G + 1 = 2431 + 16384 * a) :
    shortcutStep^[14] G = 974 + 6561 * a ∧ odds 14 G = 8 := by
  have hz : (G : ℤ) + 1 = 2431 + 16384 * a := by exact_mod_cast h
  obtain ⟨l1, l2⟩ := run_from (D := 1) (by norm_num) (t := 14) (z := G) (a := 2430)
    (w := (a : ℤ)) (r := 974) (c := 8) (by push_cast; linear_combination hz) cT1
  refine ⟨?_, l2⟩
  have : ((shortcutStep^[14] G : ℕ) : ℤ) = 974 + 6561 * a := by
    push_cast at l1; linear_combination l1
  exact_mod_cast this

/-! ### Family C: the two rows -/

set_option maxHeartbeats 400000 in
/-- **Family C, row `(k, p, u, C) = (4, 2, 7, 160)`**, with `M = 32 + M'`. -/
theorem rowC_one {x s M' : ℕ} (hs : s % 2 = 1) (hx : 177147 * x + 473632 = 2 ^ (32 + M') * s)
    (hz : 3 ^ (11 + M') * s % 16384 = 2431) :
    ∃ y, 2 ^ 7 * y + 160 = 3 ^ 2 * x ∧ 0 < y ∧ Phi x = 0 ∧ Phi y = 0 ∧
      ∀ i, ExactlyArm i x → ExactlyArm i y ∧ LexLt (rank i y) (rank i x) := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ M' * s := ⟨_, rfl⟩
  have hPpos : 0 < P := by rw [hP]; exact Nat.mul_pos (by positivity) (by omega)
  have hxP : 177147 * x + 473632 = 4294967296 * P := by rw [hx, hP]; ring
  obtain ⟨y, hy, hyP, hy0, hx4, hx64, hy4, hy64⟩ := arithC1 hxP
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 3 ^ (11 + M') * s := ⟨_, rfl⟩
  rw [← hZ] at hz
  obtain ⟨a, ha⟩ : ∃ a, Z = 2431 + 16384 * a := ⟨Z / 16384, by omega⟩
  obtain ⟨lx1, lx2⟩ := C_low_x hxP
  obtain ⟨ly1, ly2⟩ := C_low_y1 hyP
  obtain ⟨hx1, hx2⟩ := C_high_x hx
  obtain ⟨hy1, hy2⟩ := C_high_y1 (s := s) (M' := M') (by rw [hyP, hP]; ring)
  clear hx hxP hyP hP
  have hH : shortcutStep^[32 + M'] (9 * x + 2) + 1 = 81 * (2431 + 16384 * a) := by
    rw [hx1, ← ha, hZ]; ring
  have hG : shortcutStep^[25 + M'] (9 * y + 2) + 1 = 2431 + 16384 * a := by
    rw [hy1, ← ha, hZ]
  obtain ⟨tx1, tx2⟩ := tail81 hH
  obtain ⟨ty1, ty2⟩ := tail1 hG
  have hcx : shortcutStep^[32 + M' + 14] (9 * x + 2) = 974 + 6561 * a := by
    rw [show 32 + M' + 14 = 14 + (32 + M') by ring, iterate_add_apply, tx1]
  have hcy : shortcutStep^[25 + M' + 14] (9 * y + 2) = 974 + 6561 * a := by
    rw [show 25 + M' + 14 = 14 + (25 + M') by ring, iterate_add_apply, ty1]
  have hox : odds (32 + M' + 14) (9 * x + 2) = 28 + M' := by
    rw [odds_add, hx2, tx2]; omega
  have hoy : odds (25 + M' + 14) (9 * y + 2) = 26 + M' := by
    rw [odds_add, hy2, ty2]; omega
  have hPx : Phi x = 0 := phi_zero hx4 (by omega)
  have hPy : Phi y = 0 := phi_zero hy4 (by omega)
  refine ⟨y, by rw [show (2 : ℕ) ^ 7 = 128 by norm_num, show (3 : ℕ) ^ 2 = 9 by norm_num]; exact hy,
    hy0, hPx, hPy, ?_⟩
  exact descent (ax := 30) (ay := 23) (bx := 32 + M' + 14) (b2 := 25 + M' + 14)
    lx1 ly1 hcx hcy (by omega) (by omega) (by rw [hPx, hPy])
    (Or.inl (by omega)) (Or.inl (by omega))

set_option maxHeartbeats 400000 in
/-- **Family C, row `(k, p, u, C) = (5, 0, 5, 32)`**, with `M = 32 + M'`. -/
theorem rowC_two {x s M' : ℕ} (hs : s % 2 = 1) (hx : 177147 * x + 473632 = 2 ^ (32 + M') * s)
    (hz : 3 ^ (10 + M') * s % 16384 = 2431) :
    ∃ y, 2 ^ 5 * y + 32 = 3 ^ 0 * x ∧ 0 < y ∧ Phi x = 0 ∧ Phi y = 0 ∧
      ∀ i, ExactlyArm i x → ExactlyArm i y ∧ LexLt (rank i y) (rank i x) := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ M' * s := ⟨_, rfl⟩
  have hPpos : 0 < P := by rw [hP]; exact Nat.mul_pos (by positivity) (by omega)
  have hxP : 177147 * x + 473632 = 4294967296 * P := by rw [hx, hP]; ring
  obtain ⟨y, hy, hyP, hy0, hx4, hx64, hy4, hy64⟩ := arithC2 hxP
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 3 ^ (10 + M') * s := ⟨_, rfl⟩
  rw [← hZ] at hz
  obtain ⟨a, ha⟩ : ∃ a, Z = 2431 + 16384 * a := ⟨Z / 16384, by omega⟩
  obtain ⟨lx1, lx2⟩ := C_low_x hxP
  obtain ⟨ly1, ly2⟩ := C_low_y2 hyP
  obtain ⟨hx1, hx2⟩ := C_high_x hx
  obtain ⟨hy1, hy2⟩ := C_high_y2 (s := s) (M' := M') (by rw [hyP, hP]; ring)
  clear hx hxP hyP hP
  have hH : shortcutStep^[32 + M'] (9 * x + 2) + 1 = 243 * (2431 + 16384 * a) := by
    rw [hx1, ← ha, hZ]; ring
  have hG : shortcutStep^[27 + M'] (9 * y + 2) + 1 = 2431 + 16384 * a := by
    rw [hy1, ← ha, hZ]
  obtain ⟨tx1, tx2⟩ := tail243 hH
  obtain ⟨ty1, ty2⟩ := tail1 hG
  have hcx : shortcutStep^[32 + M' + 14] (9 * x + 2) = 974 + 6561 * a := by
    rw [show 32 + M' + 14 = 14 + (32 + M') by ring, iterate_add_apply, tx1]
  have hcy : shortcutStep^[27 + M' + 14] (9 * y + 2) = 974 + 6561 * a := by
    rw [show 27 + M' + 14 = 14 + (27 + M') by ring, iterate_add_apply, ty1]
  have hox : odds (32 + M' + 14) (9 * x + 2) = 27 + M' := by
    rw [odds_add, hx2, tx2]; omega
  have hoy : odds (27 + M' + 14) (9 * y + 2) = 27 + M' := by
    rw [odds_add, hy2, ty2]; omega
  have hPx : Phi x = 0 := phi_zero hx4 (by omega)
  have hPy : Phi y = 0 := phi_zero hy4 (by omega)
  refine ⟨y, by rw [show (2 : ℕ) ^ 5 = 32 by norm_num, show (3 : ℕ) ^ 0 = 1 by norm_num]; omega,
    hy0, hPx, hPy, ?_⟩
  exact descent (ax := 30) (ay := 25) (bx := 32 + M' + 14) (b2 := 27 + M' + 14)
    lx1 ly1 hcx hcy (by omega) (by omega) (by rw [hPx, hPy])
    (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)

/-- The two rows `(k, p, u, C)` of family C. -/
def RowC (k p u C : ℕ) : Prop :=
  (k, p, u, C) = (4, 2, 7, 160) ∨ (k, p, u, C) = (5, 0, 5, 32)

/-- **Family C.** If `3 ^ 11 x + 473632 = 2 ^ M s`, `M ≥ 32`, `s` odd, and
`3 ^ (M - 17 - k) s ≡ 2431 mod 2^14` for one of the two rows, then `y = (3 ^ p x - C) / 2 ^ u` is a
positive integer, `Φ x = Φ y = 0`, and whenever exactly arm `i` of `x` reaches `1`, exactly arm `i` of
`y` does, with strictly smaller rank (low clocks `30 / 30 - u`, high clocks `M + 14 / M + 14 - u`,
`p` odd steps saved on both arms). -/
theorem familyC {x s M k p u C : ℕ} (hrow : RowC k p u C) (hs : s % 2 = 1) (hM : 32 ≤ M)
    (hx : 3 ^ 11 * x + 473632 = 2 ^ M * s) (hz : 3 ^ (M - 17 - k) * s % 16384 = 2431) :
    ∃ y, 2 ^ u * y + C = 3 ^ p * x ∧ 0 < y ∧ Phi x = 0 ∧ Phi y = 0 ∧
      ∀ i, ExactlyArm i x → ExactlyArm i y ∧ LexLt (rank i y) (rank i x) := by
  obtain ⟨M', rfl⟩ : ∃ M', M = 32 + M' := ⟨M - 32, by omega⟩
  have hx' : 177147 * x + 473632 = 2 ^ (32 + M') * s := by rw [← hx]; norm_num
  rcases hrow with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  · rw [show 32 + M' - 17 - 4 = 11 + M' by omega] at hz
    exact rowC_one hs hx' hz
  · rw [show 32 + M' - 17 - 5 = 10 + M' by omega] at hz
    exact rowC_two hs hx' hz

/-! ## The rank consumers -/

/-- Family A as a class of inputs. -/
def FamilyA (x : ℕ) : Prop :=
  ∃ v t n r d, RowA n r d ∧ v % 2 = 1 ∧ 11 * x + 32 = 2 ^ (n + 12 * t) * v ∧
    shortcutStep^[n + 12 * t] x % 2 ^ d = r

/-- Family B as a class of inputs. -/
def FamilyB (x : ℕ) : Prop :=
  ∃ v t, v % 2 = 1 ∧ 11 * x + 32 = 2 ^ (16 + 12 * t) * v ∧
    shortcutStep^[16 + 12 * t] x % 256 = 101

/-- Family C as a class of inputs. -/
def FamilyC (x : ℕ) : Prop :=
  ∃ s M k p u C, RowC k p u C ∧ s % 2 = 1 ∧ 32 ≤ M ∧ 3 ^ 11 * x + 473632 = 2 ^ M * s ∧
    3 ^ (M - 17 - k) * s % 16384 = 2431

/-- **Consumer.** No rank minimum lies in family A. -/
theorem not_familyA_of_rankMin {x : ℕ} (h : IsRankMin x) : ¬ FamilyA x := by
  rintro ⟨v, t, n, r, d, hrow, hv, hx, hL⟩
  obtain ⟨_, i, hi, hmin⟩ := h
  obtain ⟨y, _, hy, _, _, hd⟩ := familyA hrow hv hx hL
  obtain ⟨hyi, hlt⟩ := hd i hi
  exact hmin y i hy hyi hlt

/-- **Consumer.** No rank minimum lies in family B. -/
theorem not_familyB_of_rankMin {x : ℕ} (h : IsRankMin x) : ¬ FamilyB x := by
  rintro ⟨v, t, hv, hx, hL⟩
  obtain ⟨_, i, hi, hmin⟩ := h
  obtain ⟨y, _, hy, _, _, hd⟩ := familyB hv hx hL
  obtain ⟨hyi, hlt⟩ := hd i hi
  exact hmin y i hy hyi hlt

/-- **Consumer.** No rank minimum lies in family C. -/
theorem not_familyC_of_rankMin {x : ℕ} (h : IsRankMin x) : ¬ FamilyC x := by
  rintro ⟨s, M, k, p, u, C, hrow, hs, hM, hx, hz⟩
  obtain ⟨_, i, hi, hmin⟩ := h
  obtain ⟨y, _, hy, _, _, hd⟩ := familyC hrow hs hM hx hz
  obtain ⟨hyi, hlt⟩ := hd i hi
  exact hmin y i hy hyi hlt

end CollatzConjecture.HighFirstEvenSReturns
