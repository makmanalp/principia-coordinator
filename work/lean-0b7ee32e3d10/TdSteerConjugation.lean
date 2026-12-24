import Mathlib

/-!
# T_d steering: relative offsets stay in dZ, and the T_d division charging

Source: findings note n-6a7b6b091a (Lemma 1 and §2), part lean-0b7ee32e3d10 (Pandoro390, Opus 5.5).

For an integer `d` (the part assumes `0 < d`, `d` odd, `¬ 3 ∣ d`) let
`T_d x = x / 2` for even `x` and `(3x + d) / 2` for odd `x`.

* (i) The four relative-offset identities for `b = v1 - 3^h * v0` under one `T_d` step, and in each case
  `d ∣ b` implies `d` divides the new offset (so offsets started in `dZ` stay in `dZ`).
* (ii) `T_d (T_d (4n)) = n`, `T_d (T_d (12n + 2d)) = 9n + 2d`, `(9n + 2d + 4d)/3 = 3n + 2d`.
* (iii) Charging: if `g` is `T_d`-invariant above `D0` and `n ≥ max D0 0`, a disagreement
  `g (9n+2d) ≠ g (3n+2d)` is charged to `g n ≠ g (3n+2d)` or `g (4n) ≠ g (12n+2d)`.

Each theorem carries only the hypotheses on `d` its proof uses (`d` odd, and `0 < d` for (iii));
the part's other assumptions (`0 < d`, `¬ 3 ∣ d`) may be added freely, so the statements are at least
as strong as the part asks.
-/

namespace TdSteerConjugation

/-- The map `T_d`: `x / 2` for even `x`, `(3x + d) / 2` for odd `x`. -/
def Td (d x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + d) / 2

theorem two_mul_Td_even {d x : ℤ} (hx : x % 2 = 0) : 2 * Td d x = x := by
  unfold Td; rw [if_pos hx]; omega

theorem two_mul_Td_odd {d x : ℤ} (hd : d % 2 = 1) (hx : x % 2 = 1) :
    2 * Td d x = 3 * x + d := by
  unfold Td; rw [if_neg (by omega)]; omega

/-- An odd `d` dividing `2 * x` divides `x`. -/
theorem dvd_of_dvd_two_mul {d x : ℤ} (hd : d % 2 = 1) (h : d ∣ 2 * x) : d ∣ x := by
  obtain ⟨e, he⟩ : ∃ e, d = 2 * e + 1 := ⟨d / 2, by omega⟩
  have key : d ∣ (2 * x) * (e + 1) - x * d := dvd_sub (Dvd.dvd.mul_right h _) (dvd_mul_left d x)
  have hx : (2 * x) * (e + 1) - x * d = x := by rw [he]; ring
  rwa [hx] at key

/-- (i), both arms even: the new offset is `b / 2`, and `d ∣ b → d ∣ b / 2`. -/
theorem offset_even_even {d : ℤ} (hd : d % 2 = 1) (v0 v1 b : ℤ) (h : ℕ)
    (hb : b = v1 - 3 ^ h * v0) (h0 : v0 % 2 = 0) (h1 : v1 % 2 = 0) :
    Td d v1 - 3 ^ h * Td d v0 = b / 2 ∧ (d ∣ b → d ∣ Td d v1 - 3 ^ h * Td d v0) := by
  have e0 := two_mul_Td_even (d := d) h0
  have e1 := two_mul_Td_even (d := d) h1
  have hb2 : b = 2 * (Td d v1 - 3 ^ h * Td d v0) := by
    rw [hb]; linear_combination 3 ^ h * e0 - e1
  refine ⟨?_, fun hdb => ?_⟩
  · rw [hb2]; generalize Td d v1 - 3 ^ h * Td d v0 = t; omega
  · rw [hb2] at hdb; exact dvd_of_dvd_two_mul hd hdb

/-- (i), both arms odd: `2 * (T_d v1 - 3^h T_d v0) = 3b + d(1 - 3^h)`. -/
theorem offset_odd_odd {d : ℤ} (hd : d % 2 = 1) (v0 v1 b : ℤ) (h : ℕ)
    (hb : b = v1 - 3 ^ h * v0) (h0 : v0 % 2 = 1) (h1 : v1 % 2 = 1) :
    2 * (Td d v1 - 3 ^ h * Td d v0) = 3 * b + d * (1 - 3 ^ h) ∧
      (d ∣ b → d ∣ Td d v1 - 3 ^ h * Td d v0) := by
  have e0 := two_mul_Td_odd hd h0
  have e1 := two_mul_Td_odd hd h1
  have key : 2 * (Td d v1 - 3 ^ h * Td d v0) = 3 * b + d * (1 - 3 ^ h) := by
    rw [hb]; linear_combination e1 - 3 ^ h * e0
  refine ⟨key, fun hdb => dvd_of_dvd_two_mul hd ?_⟩
  rw [key]; exact dvd_add (Dvd.dvd.mul_left hdb 3) (dvd_mul_right d _)

/-- (i), `v1` odd and `v0` even: `2 * (T_d v1 - 3^(h+1) T_d v0) = 3b + d`. -/
theorem offset_odd_even {d : ℤ} (hd : d % 2 = 1) (v0 v1 b : ℤ) (h : ℕ)
    (hb : b = v1 - 3 ^ h * v0) (h0 : v0 % 2 = 0) (h1 : v1 % 2 = 1) :
    2 * (Td d v1 - 3 ^ (h + 1) * Td d v0) = 3 * b + d ∧
      (d ∣ b → d ∣ Td d v1 - 3 ^ (h + 1) * Td d v0) := by
  have e0 := two_mul_Td_even (d := d) h0
  have e1 := two_mul_Td_odd hd h1
  have key : 2 * (Td d v1 - 3 ^ (h + 1) * Td d v0) = 3 * b + d := by
    rw [hb]; linear_combination e1 - 3 ^ (h + 1) * e0
  refine ⟨key, fun hdb => dvd_of_dvd_two_mul hd ?_⟩
  rw [key]; exact dvd_add (Dvd.dvd.mul_left hdb 3) (dvd_refl d)

/-- (i), `v1` even, `v0` odd, `1 ≤ h`: `2 * (T_d v1 - 3^(h-1) T_d v0) = b - d * 3^(h-1)`. -/
theorem offset_even_odd {d : ℤ} (hd : d % 2 = 1) (v0 v1 b : ℤ) (h : ℕ)
    (hb : b = v1 - 3 ^ h * v0) (h0 : v0 % 2 = 1) (h1 : v1 % 2 = 0) (hh : 1 ≤ h) :
    2 * (Td d v1 - 3 ^ (h - 1) * Td d v0) = b - d * 3 ^ (h - 1) ∧
      (d ∣ b → d ∣ Td d v1 - 3 ^ (h - 1) * Td d v0) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have e0 := two_mul_Td_odd hd h0
  have e1 := two_mul_Td_even (d := d) h1
  have key : 2 * (Td d v1 - 3 ^ k * Td d v0) = b - d * 3 ^ k := by
    rw [hb]; linear_combination e1 - 3 ^ k * e0
  refine ⟨key, fun hdb => dvd_of_dvd_two_mul hd ?_⟩
  rw [key]; exact dvd_sub hdb (dvd_mul_right d _)

/-- (ii) The two-step arm identities and the division by 3. -/
theorem two_step {d : ℤ} (hd : d % 2 = 1) :
    ∀ n : ℤ, Td d (Td d (4 * n)) = n ∧ Td d (Td d (12 * n + 2 * d)) = 9 * n + 2 * d ∧
      (9 * n + 2 * d + 4 * d) / 3 = 3 * n + 2 * d := by
  intro n
  have s1 : Td d (4 * n) = 2 * n := by unfold Td; rw [if_pos (by omega)]; omega
  have s2 : Td d (2 * n) = n := by unfold Td; rw [if_pos (by omega)]; omega
  have s3 : Td d (12 * n + 2 * d) = 6 * n + d := by unfold Td; rw [if_pos (by omega)]; omega
  have s4 : Td d (6 * n + d) = 9 * n + 2 * d := by unfold Td; rw [if_neg (by omega)]; omega
  refine ⟨by rw [s1, s2], by rw [s3, s4], by omega⟩

/-- (iii) The T_d division charging. -/
theorem charging {d : ℤ} (hd0 : 0 < d) (hd : d % 2 = 1) (g : ℤ → Bool) (D0 : ℤ)
    (hg : ∀ x, D0 ≤ x → g (Td d x) = g x) (n : ℤ) (hn : max D0 0 ≤ n)
    (hne : g (9 * n + 2 * d) ≠ g (3 * n + 2 * d)) :
    g n ≠ g (3 * n + 2 * d) ∨ g (4 * n) ≠ g (12 * n + 2 * d) := by
  have m1 := le_max_left D0 0
  have m2 := le_max_right D0 0
  obtain ⟨s1, s2, -⟩ := two_step hd n
  have s1' : Td d (4 * n) = 2 * n := by unfold Td; rw [if_pos (by omega)]; omega
  have s3 : Td d (12 * n + 2 * d) = 6 * n + d := by unfold Td; rw [if_pos (by omega)]; omega
  have s4 : Td d (6 * n + d) = 9 * n + 2 * d := by unfold Td; rw [if_neg (by omega)]; omega
  have s2' : Td d (2 * n) = n := by rw [← s1']; exact s1
  have e1 := hg (4 * n) (by omega)
  rw [s1'] at e1
  have e2 := hg (2 * n) (by omega)
  rw [s2'] at e2
  have e3 := hg (12 * n + 2 * d) (by omega)
  rw [s3] at e3
  have e4 := hg (6 * n + d) (by omega)
  rw [s4] at e4
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  obtain ⟨ha, hb⟩ := hc
  exact hne (e4.trans (e3.trans (hb.symm.trans (e1.symm.trans (e2.symm.trans ha)))))

end TdSteerConjugation
