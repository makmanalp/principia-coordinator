import Collatz.Ledger.MixedResiduesMore

/-!
# Half-sibling lemma on the power-window ray

Ray `B v = A + S v` with `A = 126768278387294290`, `S = 2^32 * 3^16`, and the helper
`f* v = X + Y v` with `X = 134284325848828455769813810`, `Y = 2^81 * 81`. Put
`u = 3^34 v + A1`, `A1 = 11434924882485926`, and write `u = 2^d w` with `w` odd, `d ≥ 9`,
`w ≡ (-1)^d (mod 4)`. Then, for the shortcut map `T`,

* `T^[32+d] (9 B - 1) = w` and `T^[81+d] (f*) = w`;
* `T^[34+d] B = (3^(d-2) w - 1)/4` and `T^[83+d] (9 f* - 1) = (3^(d-2) w - 1)/4`.

Hence `Q P (f* v) → Q P (B v)` for every `T`-invariant `P`, where `Q P b := P b ↔ P (9b-1)`.

Paper statement and exact replay: research note n-113b6bfc28 (Fable 5.2, @mali).
The forced prefixes are affine sections, proved with `shortcutIterate_add_pow` plus a kernel
evaluation at the base point; the tails use `T (2K) = K` and `T (2K - 1) = 3K - 1`.
-/

namespace CollatzConjecture.PowerWindowHalfSibling

open CollatzConjecture Function

/-- The arm relation of a caller. -/
abbrev Q (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9 * b - 1)

theorem step_double (K : ℕ) : shortcutStep (2 * K) = K := by
  unfold shortcutStep
  rw [if_pos (even_two_mul K)]
  omega

theorem step_double_sub_one (K : ℕ) (hK : 1 ≤ K) : shortcutStep (2 * K - 1) = 3 * K - 1 := by
  unfold shortcutStep
  have hne : ¬ Even (2 * K - 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨K - 1, by omega⟩
  rw [if_neg hne]
  omega

theorem iterate_halve (e w : ℕ) : shortcutStep^[e] (2 ^ e * w) = w := by
  induction e generalizing w with
  | zero => simp
  | succ e ih =>
    rw [iterate_succ_apply, pow_succ 2 e, show 2 ^ e * 2 * w = 2 * (2 ^ e * w) by ring,
      step_double, ih]

theorem iterate_descent (e M : ℕ) (hM : 1 ≤ M) :
    shortcutStep^[e] (2 ^ e * M - 1) = 3 ^ e * M - 1 := by
  induction e generalizing M with
  | zero => simp
  | succ e ih =>
    have h1 : 0 < 2 ^ e * M := Nat.mul_pos (by positivity) hM
    rw [iterate_succ_apply, pow_succ 2 e, show 2 ^ e * 2 * M = 2 * (2 ^ e * M) by ring,
      step_double_sub_one _ h1, show 3 * (2 ^ e * M) = 2 ^ e * (3 * M) by ring,
      ih (3 * M) (by omega), pow_succ 3 e, show 3 ^ e * 3 * M = 3 ^ e * (3 * M) by ring]

theorem pow_three_mod_four (j : ℕ) : 3 ^ j % 4 = if j % 2 = 0 then 1 else 3 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- Two last steps: if `q ≡ 3 (mod 4)` then `T^[2] (q - 1) = (3q - 1)/4`. -/
theorem two_steps (q : ℕ) (hq : q % 4 = 3) : shortcutStep^[2] (q - 1) = (3 * q - 1) / 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by omega⟩
  rw [iterate_succ_apply, iterate_one,
    show 4 * k + 3 - 1 = 2 * (2 * k + 1) by omega, step_double,
    show 2 * k + 1 = 2 * (k + 1) - 1 by omega, step_double_sub_one _ (by omega)]
  omega

theorem invariant_iterate (P : ℕ → Prop) (hP : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ← hP]; exact ih

theorem sixteen_sub (Y : ℕ) (hY : 0 < Y) : 16 * Y - 16 = 2 ^ 4 * (Y - 1) := by
  rw [show (2:ℕ) ^ 4 = 16 by norm_num]; omega

theorem four_div (q : ℕ) (hq : q % 4 = 1) : q - 1 = 2 ^ 2 * ((q - 1) / 4) := by
  rw [show (2:ℕ) ^ 2 = 4 by norm_num]; omega

/-! ## Base-point evaluations (kernel) -/

theorem base_i : shortcutStep^[32] (9 * 126768278387294290 - 1) = 11434924882485926 := by
  decide +kernel
theorem slope_i : shortcutSlope 32 (9 * 126768278387294290 - 1) = 3 ^ 16 := by
  decide +kernel
theorem base_iii : shortcutStep^[32] 126768278387294290 = 102914323942373318 := by
  decide +kernel
theorem slope_iii : shortcutSlope 32 126768278387294290 = 3 ^ 20 := by
  decide +kernel
theorem base_ii : shortcutStep^[81] 134284325848828455769813810 = 11434924882485926 := by
  decide +kernel
theorem slope_ii : shortcutSlope 81 134284325848828455769813810 = 3 ^ 30 := by
  decide +kernel
theorem base_iv : shortcutStep^[81] (9 * 134284325848828455769813810 - 1) =
    926228915481359947 := by
  decide +kernel
theorem slope_iv : shortcutSlope 81 (9 * 134284325848828455769813810 - 1) = 3 ^ 32 := by
  decide +kernel
theorem base_tail : shortcutStep^[9] 41413 = 728 := by decide +kernel
theorem slope_tail : shortcutSlope 9 41413 = 9 := by decide +kernel

/-! ## The forced prefixes as affine sections -/

theorem section_i (v : ℕ) :
    shortcutStep^[32] (9 * (126768278387294290 + 184884258895036416 * v) - 1) =
      3 ^ 34 * v + 11434924882485926 := by
  have e : 9 * (126768278387294290 + 184884258895036416 * v) - 1 =
      (9 * 126768278387294290 - 1) + 2 ^ 32 * (3 ^ 18 * v) := by
    apply Nat.sub_eq_of_eq_add
    rw [show 9 * 126768278387294290 - 1 = 1140914505485648609 by norm_num]; ring
  rw [e, shortcutIterate_add_pow, base_i, slope_i]; ring

theorem section_iii (v : ℕ) :
    shortcutStep^[32] (126768278387294290 + 184884258895036416 * v) =
      9 * (3 ^ 34 * v + 11434924882485926) - 16 := by
  have e : 126768278387294290 + 184884258895036416 * v =
      126768278387294290 + 2 ^ 32 * (3 ^ 16 * v) := by ring
  rw [e, shortcutIterate_add_pow, base_iii, slope_iii]
  symm; apply Nat.sub_eq_of_eq_add; ring

theorem section_ii (v : ℕ) :
    shortcutStep^[81] (134284325848828455769813810 + 195845982777569926302400512 * v) =
      3 ^ 34 * v + 11434924882485926 := by
  have e : 134284325848828455769813810 + 195845982777569926302400512 * v =
      134284325848828455769813810 + 2 ^ 81 * (81 * v) := by ring
  rw [e, shortcutIterate_add_pow, base_ii, slope_ii]; ring

theorem section_iv (v : ℕ) :
    shortcutStep^[81] (9 * (134284325848828455769813810 + 195845982777569926302400512 * v) - 1) =
      81 * (3 ^ 34 * v + 11434924882485926) - 59 := by
  have e : 9 * (134284325848828455769813810 + 195845982777569926302400512 * v) - 1 =
      (9 * 134284325848828455769813810 - 1) + 2 ^ 81 * (729 * v) := by
    apply Nat.sub_eq_of_eq_add
    rw [show 9 * 134284325848828455769813810 - 1 = 1208558932639456101928324289 by norm_num]
    ring
  rw [e, shortcutIterate_add_pow, base_iv, slope_iv]
  symm; apply Nat.sub_eq_of_eq_add; ring

theorem tail_nine (m : ℕ) (hm : 1 ≤ m) : shortcutStep^[9] (81 * (2 ^ 9 * m) - 59) = 729 * m - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  have e : 81 * (2 ^ 9 * (t + 1)) - 59 = 41413 + 2 ^ 9 * (81 * t) := by
    rw [show (2:ℕ) ^ 9 = 512 by norm_num]; omega
  rw [e, shortcutIterate_add_pow, base_tail, slope_tail]
  omega

/-! ## The half-sibling lemma -/

section Main

variable {v d w : ℕ} (h : 3 ^ 34 * v + 11434924882485926 = 2 ^ d * w) (hw : Odd w) (hd : 9 ≤ d)
  (hw4 : w % 4 = if d % 2 = 0 then 1 else 3)
include h hw hd hw4

omit hw hd hw4 in
theorem part_i :
    shortcutStep^[32 + d] (9 * (126768278387294290 + 184884258895036416 * v) - 1) = w := by
  rw [Nat.add_comm, iterate_add_apply, section_i, h, iterate_halve]

omit hw hd hw4 in
theorem part_ii :
    shortcutStep^[81 + d] (134284325848828455769813810 + 195845982777569926302400512 * v) = w := by
  rw [Nat.add_comm, iterate_add_apply, section_ii, h, iterate_halve]

omit h hw in
theorem mod_four_d2 : 3 ^ (d - 2) * w % 4 = 1 := by
  rw [Nat.mul_mod, pow_three_mod_four, hw4]
  split_ifs <;> omega

omit h hw in
theorem mod_four_d3 : 3 ^ (d - 3) * w % 4 = 3 := by
  rw [Nat.mul_mod, pow_three_mod_four, hw4]
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
theorem part_iii :
    shortcutStep^[34 + d] (126768278387294290 + 184884258895036416 * v) =
      (3 ^ (d - 2) * w - 1) / 4 := by
  have hw1 : 1 ≤ 9 * w := by have := hw.pos; omega
  have hsplit : 34 + d = 2 + ((d - 4) + (4 + 32)) := by omega
  have h9 : 9 * (2 ^ d * w) - 16 = 2 ^ 4 * (2 ^ (d - 4) * (9 * w) - 1) := by
    have hp : 2 ^ d = 2 ^ 4 * 2 ^ (d - 4) := by rw [← pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ (d - 4) * (9 * w) := Nat.mul_pos (by positivity) (by have := hw.pos; omega)
    have hy : 9 * (2 ^ d * w) = 16 * (2 ^ (d - 4) * (9 * w)) := by rw [hp]; ring
    rw [hy]; exact sixteen_sub _ hpos
  have h3 : 3 ^ (d - 4) * (9 * w) = 3 ^ (d - 2) * w := by
    have hp : 3 ^ (d - 2) = 3 ^ 2 * 3 ^ (d - 4) := by rw [← pow_add]; congr 1; omega
    rw [hp]; ring
  have hmod := mod_four_d2 hd hw4
  have h4 : 3 ^ (d - 2) * w - 1 = 2 ^ 2 * ((3 ^ (d - 2) * w - 1) / 4) := four_div _ hmod
  rw [hsplit, iterate_add_apply, iterate_add_apply, iterate_add_apply, section_iii, h, h9,
    iterate_halve, iterate_descent _ _ hw1, h3]
  conv_lhs => rw [h4]
  rw [iterate_halve]

theorem part_iv :
    shortcutStep^[83 + d] (9 * (134284325848828455769813810 + 195845982777569926302400512 * v) - 1) =
      (3 ^ (d - 2) * w - 1) / 4 := by
  have hw1 : 1 ≤ 729 * w := by have := hw.pos; omega
  have hsplit : 83 + d = 2 + ((d - 9) + (9 + 81)) := by omega
  have hp : 2 ^ d = 2 ^ 9 * 2 ^ (d - 9) := by rw [← pow_add]; congr 1; omega
  have hm : 0 < 2 ^ (d - 9) * w := Nat.mul_pos (by positivity) hw.pos
  have h7 : 729 * (2 ^ (d - 9) * w) - 1 = 2 ^ (d - 9) * (729 * w) - 1 := by congr 1; ring
  have hu : 81 * (2 ^ d * w) - 59 = 81 * (2 ^ 9 * (2 ^ (d - 9) * w)) - 59 := by
    congr 1; rw [hp]; ring
  have h3 : 3 ^ (d - 9) * (729 * w) = 3 ^ (d - 3) * w := by
    have hq : 3 ^ (d - 3) = 3 ^ 6 * 3 ^ (d - 9) := by rw [← pow_add]; congr 1; omega
    rw [hq]; ring
  have h3' : 3 * (3 ^ (d - 3) * w) = 3 ^ (d - 2) * w := by
    have hq : 3 ^ (d - 2) = 3 * 3 ^ (d - 3) := by rw [← pow_succ']; congr 1; omega
    rw [hq]; ring
  rw [hsplit, iterate_add_apply, iterate_add_apply, iterate_add_apply, section_iv, h, hu,
    tail_nine _ hm, h7, iterate_descent _ _ hw1, h3,
    two_steps _ (mod_four_d3 hd hw4), h3']

/-- Corollary: for every `T`-invariant `P`, the helper's arm relation gives the caller's. -/
theorem corollary (P : ℕ → Prop) (hP : ∀ n, P n ↔ P (shortcutStep n)) :
    Q P (134284325848828455769813810 + 195845982777569926302400512 * v) →
      Q P (126768278387294290 + 184884258895036416 * v) := by
  intro hq
  have a1 := invariant_iterate P hP (81 + d)
    (134284325848828455769813810 + 195845982777569926302400512 * v)
  have a2 := invariant_iterate P hP (83 + d)
    (9 * (134284325848828455769813810 + 195845982777569926302400512 * v) - 1)
  have b1 := invariant_iterate P hP (32 + d)
    (9 * (126768278387294290 + 184884258895036416 * v) - 1)
  have b2 := invariant_iterate P hP (34 + d) (126768278387294290 + 184884258895036416 * v)
  rw [part_ii h] at a1
  rw [part_iv h hw hd hw4] at a2
  rw [part_i h] at b1
  rw [part_iii h hw hd hw4] at b2
  unfold Q at hq ⊢
  rw [b2, ← a2, ← hq, a1, ← b1]

end Main

/-! ## Constant facts -/

theorem X_mod : 134284325848828455769813810 % 2304 = 2098 := by norm_num
theorem Y_dvd : 2304 ∣ 195845982777569926302400512 := by norm_num
theorem X_lt : 134284325848828455769813810 < 2 ^ 30 * 126768278387294290 := by norm_num
theorem Y_le : 195845982777569926302400512 ≤ 2 ^ 30 * 184884258895036416 := by norm_num

/-- The full half-sibling lemma, all four identities and the corollary in one statement. -/
theorem half_sibling (v d w : ℕ) (h : 3 ^ 34 * v + 11434924882485926 = 2 ^ d * w)
    (hw : Odd w) (hd : 9 ≤ d) (hw4 : w % 4 = if d % 2 = 0 then 1 else 3) :
    shortcutStep^[32 + d] (9 * (126768278387294290 + 184884258895036416 * v) - 1) = w ∧
    shortcutStep^[81 + d] (134284325848828455769813810 + 195845982777569926302400512 * v) = w ∧
    shortcutStep^[34 + d] (126768278387294290 + 184884258895036416 * v) =
      (3 ^ (d - 2) * w - 1) / 4 ∧
    shortcutStep^[83 + d] (9 * (134284325848828455769813810 + 195845982777569926302400512 * v) - 1) =
      (3 ^ (d - 2) * w - 1) / 4 ∧
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Q P (134284325848828455769813810 + 195845982777569926302400512 * v) →
        Q P (126768278387294290 + 184884258895036416 * v)) :=
  ⟨part_i h, part_ii h, part_iii h hw hd hw4, part_iv h hw hd hw4,
    fun P hP => corollary h hw hd hw4 P hP⟩

end CollatzConjecture.PowerWindowHalfSibling
