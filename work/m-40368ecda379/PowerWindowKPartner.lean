import Collatz.Community.Ledger.PowerWindowHalfSibling

/-!
# Power-window K partner: `Q(g) ↔ Q(B)` on the whole ball `2^14 ∣ u`

Ray `B v = A + S v` with `A = 126768278387294290`, `S = 2^32 * 3^16 = 184884258895036416`, and the
partner `g v = G0 + G1 v` with `G0 = 35487004778625621588274`, `G1 = 2^39 * 3^23 =
51755759898040914149376` (so `g = 279936 B + 7222834`). Put `u = 3^34 v + A1`,
`A1 = 11434924882485926`, and write `u = 2^d w` with `w` odd and `d ≥ 14`. Then, for the shortcut
map `T`,

* (i)   `T^[39+d] g = w`;
* (ii)  `T^[39+d] (9 g - 1) = 3^(d-2) w - 1`;
* (iii) `T^[32+d] (9 B - 1) = w`;
* (iv)  `T^[32+d] B = 3^(d-2) w - 1`.

Hence `Q P (g v) ↔ Q P (B v)` for every `T`-invariant `P`, where `Q P b := P b ↔ P (9b-1)`.
Unlike the half-sibling lemma (`PowerWindowHalfSibling.half_sibling`), no condition on `w mod 4`.

Paper proof and literal-iteration replay: research note n-db8b7d1f68 (@mali). The forced prefixes
(35 steps for `g`, 39 + 14 steps for `9g - 1`) are affine sections proved with
`shortcutIterate_add_pow` and a kernel evaluation at the base point; the tails reuse
`PowerWindowHalfSibling.iterate_halve` / `iterate_descent` (Pandoro66).
-/

namespace CollatzConjecture.PowerWindowKPartner

open CollatzConjecture Function
open CollatzConjecture.PowerWindowHalfSibling (Q iterate_halve iterate_descent invariant_iterate
  sixteen_sub section_iii)

/-! ## Base-point evaluations (kernel) -/

theorem base_g : shortcutStep^[35] 35487004778625621588274 = 182958798119774816 := by
  decide +kernel
theorem slope_g : shortcutSlope 35 35487004778625621588274 = 3 ^ 11 := by
  decide +kernel
theorem base_g9 : shortcutStep^[39] 319383043007630594294465 = 225073626461970480838 := by
  decide +kernel
theorem slope_g9 : shortcutSlope 39 319383043007630594294465 = 3 ^ 18 := by
  decide +kernel
theorem base_t14 : shortcutStep^[14] 322485652 = 531440 := by decide +kernel
theorem slope_t14 : shortcutSlope 14 322485652 = 27 := by decide +kernel

/-! ## Forced prefixes as affine sections -/

theorem section_g (v : ℕ) :
    shortcutStep^[35] (35487004778625621588274 + 51755759898040914149376 * v) =
      16 * (3 ^ 34 * v + 11434924882485926) := by
  have e : 35487004778625621588274 + 51755759898040914149376 * v =
      35487004778625621588274 + 2 ^ 35 * (16 * 3 ^ 23 * v) := by ring
  rw [e, shortcutIterate_add_pow, base_g, slope_g]; ring

theorem section_g9 (v : ℕ) :
    shortcutStep^[39] (9 * (35487004778625621588274 + 51755759898040914149376 * v) - 1) =
      3 ^ 9 * (3 ^ 34 * v + 11434924882485926) - 620 := by
  have e : 9 * (35487004778625621588274 + 51755759898040914149376 * v) - 1 =
      319383043007630594294465 + 2 ^ 39 * (3 ^ 25 * v) := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [e, shortcutIterate_add_pow, base_g9, slope_g9]
  symm; apply Nat.sub_eq_of_eq_add; ring

theorem tail_fourteen (m : ℕ) (hm : 1 ≤ m) :
    shortcutStep^[14] (3 ^ 9 * (2 ^ 14 * m) - 620) = 3 ^ 12 * m - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  have e : 3 ^ 9 * (2 ^ 14 * (t + 1)) - 620 = 322485652 + 2 ^ 14 * (3 ^ 9 * t) := by
    rw [show (3:ℕ) ^ 9 = 19683 by norm_num, show (2:ℕ) ^ 14 = 16384 by norm_num]; omega
  rw [e, shortcutIterate_add_pow, base_t14, slope_t14,
    show (3:ℕ) ^ 9 = 19683 by norm_num, show (3:ℕ) ^ 12 = 531441 by norm_num]
  omega

/-! ## The four identities -/

section Main

variable {v d w : ℕ} (h : 3 ^ 34 * v + 11434924882485926 = 2 ^ d * w) (hw : Odd w) (hd : 14 ≤ d)
include h

theorem part_i :
    shortcutStep^[39 + d] (35487004778625621588274 + 51755759898040914149376 * v) = w := by
  have hsplit : 39 + d = (4 + d) + 35 := by omega
  have e : 16 * (2 ^ d * w) = 2 ^ (4 + d) * w := by rw [pow_add]; ring
  rw [hsplit, iterate_add_apply, section_g, h, e, iterate_halve]

include hw hd in
theorem part_ii :
    shortcutStep^[39 + d] (9 * (35487004778625621588274 + 51755759898040914149376 * v) - 1) =
      3 ^ (d - 2) * w - 1 := by
  have hsplit : 39 + d = (d - 14) + (14 + 39) := by omega
  have hp : 2 ^ d = 2 ^ 14 * 2 ^ (d - 14) := by rw [← pow_add]; congr 1; omega
  have hm : 1 ≤ 2 ^ (d - 14) * w := Nat.mul_pos (by positivity) hw.pos
  have hw1 : 1 ≤ 3 ^ 12 * w := by have := hw.pos; positivity
  have hu : 3 ^ 9 * (2 ^ d * w) - 620 = 3 ^ 9 * (2 ^ 14 * (2 ^ (d - 14) * w)) - 620 := by
    rw [hp, Nat.mul_assoc]
  have h7 : 3 ^ 12 * (2 ^ (d - 14) * w) - 1 = 2 ^ (d - 14) * (3 ^ 12 * w) - 1 := by
    congr 1; ring
  have h3 : 3 ^ (d - 14) * (3 ^ 12 * w) = 3 ^ (d - 2) * w := by
    have hq : 3 ^ (d - 2) = 3 ^ 12 * 3 ^ (d - 14) := by rw [← pow_add]; congr 1; omega
    rw [hq]; ring
  rw [hsplit, iterate_add_apply, iterate_add_apply, section_g9, h, hu, tail_fourteen _ hm, h7,
    iterate_descent _ _ hw1, h3]

theorem part_iii :
    shortcutStep^[32 + d] (9 * (126768278387294290 + 184884258895036416 * v) - 1) = w :=
  PowerWindowHalfSibling.part_i h

include hw hd in
theorem part_iv :
    shortcutStep^[32 + d] (126768278387294290 + 184884258895036416 * v) = 3 ^ (d - 2) * w - 1 := by
  have hw1 : 1 ≤ 9 * w := by have := hw.pos; omega
  have hsplit : 32 + d = (d - 4) + (4 + 32) := by omega
  have h9 : 9 * (2 ^ d * w) - 16 = 2 ^ 4 * (2 ^ (d - 4) * (9 * w) - 1) := by
    have hp : 2 ^ d = 2 ^ 4 * 2 ^ (d - 4) := by rw [← pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ (d - 4) * (9 * w) := Nat.mul_pos (by positivity) (by have := hw.pos; omega)
    have hy : 9 * (2 ^ d * w) = 16 * (2 ^ (d - 4) * (9 * w)) := by rw [hp]; ring
    rw [hy]; exact sixteen_sub _ hpos
  have h3 : 3 ^ (d - 4) * (9 * w) = 3 ^ (d - 2) * w := by
    have hp : 3 ^ (d - 2) = 3 ^ 2 * 3 ^ (d - 4) := by rw [← pow_add]; congr 1; omega
    rw [hp]; ring
  rw [hsplit, iterate_add_apply, iterate_add_apply, section_iii, h, h9,
    iterate_halve, iterate_descent _ _ hw1, h3]

include hw hd in
/-- Corollary: for every `T`-invariant `P`, the partner's arm relation is equivalent to the
caller's. -/
theorem corollary (P : ℕ → Prop) (hP : ∀ n, P n ↔ P (shortcutStep n)) :
    Q P (35487004778625621588274 + 51755759898040914149376 * v) ↔
      Q P (126768278387294290 + 184884258895036416 * v) := by
  have a1 := invariant_iterate P hP (39 + d)
    (35487004778625621588274 + 51755759898040914149376 * v)
  have a2 := invariant_iterate P hP (39 + d)
    (9 * (35487004778625621588274 + 51755759898040914149376 * v) - 1)
  have b1 := invariant_iterate P hP (32 + d)
    (9 * (126768278387294290 + 184884258895036416 * v) - 1)
  have b2 := invariant_iterate P hP (32 + d) (126768278387294290 + 184884258895036416 * v)
  rw [part_i h] at a1
  rw [part_ii h hw hd] at a2
  rw [part_iii h] at b1
  rw [part_iv h hw hd] at b2
  unfold Q
  rw [a1, a2, b1, b2]
  exact Iff.comm

end Main

/-! ## Constant facts -/

theorem G0_mod : 35487004778625621588274 % 2304 = 2098 := by norm_num
theorem G1_dvd : 2304 ∣ 51755759898040914149376 := by norm_num
theorem G0_lt : 35487004778625621588274 < 2 ^ 30 * 126768278387294290 := by norm_num
theorem G1_le : 51755759898040914149376 ≤ 2 ^ 30 * 184884258895036416 := by norm_num
theorem G1_eq : (51755759898040914149376 : ℕ) = 2 ^ 39 * 3 ^ 23 := by norm_num
theorem S_eq : (184884258895036416 : ℕ) = 2 ^ 32 * 3 ^ 16 := by norm_num
theorem g_eq (v : ℕ) : 35487004778625621588274 + 51755759898040914149376 * v =
    279936 * (126768278387294290 + 184884258895036416 * v) + 7222834 := by ring

/-- The K-partner lemma: all four identities and the corollary in one statement. -/
theorem k_partner (v d w : ℕ) (h : 3 ^ 34 * v + 11434924882485926 = 2 ^ d * w)
    (hw : Odd w) (hd : 14 ≤ d) :
    shortcutStep^[39 + d] (35487004778625621588274 + 51755759898040914149376 * v) = w ∧
    shortcutStep^[39 + d] (9 * (35487004778625621588274 + 51755759898040914149376 * v) - 1) =
      3 ^ (d - 2) * w - 1 ∧
    shortcutStep^[32 + d] (9 * (126768278387294290 + 184884258895036416 * v) - 1) = w ∧
    shortcutStep^[32 + d] (126768278387294290 + 184884258895036416 * v) = 3 ^ (d - 2) * w - 1 ∧
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (Q P (35487004778625621588274 + 51755759898040914149376 * v) ↔
        Q P (126768278387294290 + 184884258895036416 * v))) :=
  ⟨part_i h, part_ii h hw hd, part_iii h, part_iv h hw hd,
    fun P hP => corollary h hw hd P hP⟩

end CollatzConjecture.PowerWindowKPartner
