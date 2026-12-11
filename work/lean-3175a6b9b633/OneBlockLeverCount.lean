import Mathlib
import Collatz.Community.Ledger.TriplingResistantTwoBlockNative

/-!
# Exact count of one-block inverse lever classes modulo 3^H

For every `H ≥ 1`, the residues `Z < 3^H` admitting an exponent `A < 2·3^(H-1)` with
`6·196609·2^(H+A) ≤ 3^H` and `3^H ∣ 2^A·Z + 1` are in bijection with those exponents `A`:
`2` has order exactly `2·3^(H-1)` modulo `3^H` (lower bound from
`ResistantTwoBlockNative.Single.ternary_order_lower` plus parity), so `A ↦ -(2^A)⁻¹ mod 3^H`
is injective on `A < 2·3^(H-1)`. Also: the count is `0` for every `H ≤ 34`.
Asked for by @johnelliotchaffee (part lean-3175a6b9b633).
-/

namespace CollatzConjecture.OneBlockLeverCount

private theorem even_exp {e : ℕ} (phase : 2^e ≡ 1 [MOD 3]) : 2 ∣ e := by
  by_contra odd
  have eq : e = 2*(e/2)+1 := by omega
  have hr := ((by decide : (2:ℕ)^2 ≡ 1 [MOD 3]).pow (e/2)).mul_right 2
  rw [← pow_mul, one_pow, Nat.one_mul, ← pow_succ, ← eq] at hr
  exact (by decide : ¬(2 ≡ 1 [MOD 3])) (hr.symm.trans phase)

/-- `2` has no positive period below `2·3^r` modulo `3^(r+1)`. -/
theorem two_pow_ne_one {r n : ℕ} (np : 0 < n) (nl : n < 2*3^r) :
    ¬ 2^n ≡ 1 [MOD 3^(r+1)] := by
  intro h
  have t := ResistantTwoBlockNative.Single.ternary_order_lower np h
  have e : 2 ∣ n := even_exp (h.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero r)))
  have d := ((by decide : Nat.Coprime 2 3).pow_right r).mul_dvd_of_dvd_of_dvd e t
  have := Nat.le_of_dvd np d
  omega

/-- The inverse of `2` modulo `3^H`. -/
def halfInv (H : ℕ) : ℕ := (3^H+1)/2

theorem two_halfInv (H : ℕ) : 2 * halfInv H = 3^H + 1 := by
  have : 3^H % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  unfold halfInv
  omega

/-- The unique residue `Z < 3^H` with `3^H ∣ 2^A·Z + 1`. -/
def lever (H A : ℕ) : ℕ := ((3^H-1) * halfInv H ^ A) % 3^H

theorem lever_lt (H A : ℕ) : lever H A < 3^H := Nat.mod_lt _ (by positivity)

theorem lever_spec (H A : ℕ) : 3^H ∣ 2^A * lever H A + 1 := by
  have h1 : 2 * halfInv H ≡ 1 [MOD 3^H] := by
    rw [two_halfInv]
    exact Nat.add_mod_left _ _
  have h2 : 2^A * lever H A ≡ 3^H - 1 [MOD 3^H] := by
    unfold lever
    calc 2^A * ((3^H-1) * halfInv H ^ A % 3^H)
        ≡ 2^A * ((3^H-1) * halfInv H ^ A) [MOD 3^H] := (Nat.mod_modEq _ _).mul_left _
      _ = (3^H-1) * (2 * halfInv H)^A := by rw [mul_pow]; ring
      _ ≡ (3^H-1) * 1^A [MOD 3^H] := (h1.pow A).mul_left _
      _ = 3^H-1 := by simp
  have h3 := h2.add_right 1
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))] at h3
  exact Nat.modEq_zero_iff_dvd.mp (h3.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

theorem coprime_of_dvd {H A Z : ℕ} (hH : 1 ≤ H) (h : 3^H ∣ 2^A*Z+1) :
    Nat.Coprime (3^H) Z := by
  apply Nat.Coprime.pow_left
  apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
  intro d
  have h3 : 3 ∣ 2^A*Z+1 := (dvd_pow_self 3 (by omega : H ≠ 0)).trans h
  have : 3 ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right d _)).mp h3
  exact absurd this (by decide)

theorem cancel_one {N X Y : ℕ} (hX : N ∣ X+1) (hY : N ∣ Y+1) : X ≡ Y [MOD N] :=
  Nat.ModEq.add_right_cancel' 1
    ((Nat.modEq_zero_iff_dvd.mpr hX).trans (Nat.modEq_zero_iff_dvd.mpr hY).symm)

theorem lever_unique {H A Z Z' : ℕ} (hZ : 3^H ∣ 2^A*Z+1) (hZ' : 3^H ∣ 2^A*Z'+1)
    (lZ : Z < 3^H) (lZ' : Z' < 3^H) : Z = Z' := by
  have m := cancel_one hZ hZ'
  have cop : Nat.gcd (3^H) (2^A) = 1 := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)
  have e := Nat.ModEq.cancel_left_of_coprime cop m
  unfold Nat.ModEq at e
  rwa [Nat.mod_eq_of_lt lZ, Nat.mod_eq_of_lt lZ'] at e

theorem lever_injective {r A B : ℕ} (hA : A < 2*3^r) (hB : B < 2*3^r)
    (e : lever (r+1) A = lever (r+1) B) : A = B := by
  rcases lt_trichotomy A B with ab|ab|ab
  · exfalso
    have sA := lever_spec (r+1) A
    have sB := lever_spec (r+1) B
    rw [← e] at sB
    have m := cancel_one sA sB
    have split : 2^B * lever (r+1) A = 2^A * lever (r+1) A * 2^(B-A) := by
      rw [mul_comm (2^A * _), ← mul_assoc, ← pow_add, Nat.sub_add_cancel ab.le]
    rw [split] at m
    have cop : Nat.gcd (3^(r+1)) (2^A * lever (r+1) A) = 1 :=
      Nat.Coprime.mul_right (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2))
        (coprime_of_dvd (by omega) sA)
    have m' : 2^A * lever (r+1) A * 1 ≡ 2^A * lever (r+1) A * 2^(B-A) [MOD 3^(r+1)] := by
      rwa [Nat.mul_one]
    have u := Nat.ModEq.cancel_left_of_coprime cop m'
    exact two_pow_ne_one (Nat.sub_pos_of_lt ab) (by omega) u.symm
  · exact ab
  · exfalso
    have sA := lever_spec (r+1) A
    have sB := lever_spec (r+1) B
    rw [e] at sA
    have m := cancel_one sB sA
    have split : 2^A * lever (r+1) B = 2^B * lever (r+1) B * 2^(A-B) := by
      rw [mul_comm (2^B * _), ← mul_assoc, ← pow_add, Nat.sub_add_cancel ab.le]
    rw [split] at m
    have cop : Nat.gcd (3^(r+1)) (2^B * lever (r+1) B) = 1 :=
      Nat.Coprime.mul_right (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2))
        (coprime_of_dvd (by omega) sB)
    have m' : 2^B * lever (r+1) B * 1 ≡ 2^B * lever (r+1) B * 2^(A-B) [MOD 3^(r+1)] := by
      rwa [Nat.mul_one]
    have u := Nat.ModEq.cancel_left_of_coprime cop m'
    exact two_pow_ne_one (Nat.sub_pos_of_lt ab) (by omega) u.symm

/-- Exact count of one-block inverse lever classes modulo `3^H`. -/
theorem lever_class_count (H : ℕ) (hH : 1 ≤ H) :
    ((Finset.range (3^H)).filter (fun Z => ∃ A < 2*3^(H-1),
        6*196609*2^(H+A) ≤ 3^H ∧ 3^H ∣ 2^A*Z+1)).card =
      ((Finset.range (2*3^(H-1))).filter (fun A => 6*196609*2^(H+A) ≤ 3^H)).card := by
  obtain ⟨r, rfl⟩ : ∃ r, H = r+1 := ⟨H-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have img : ((Finset.range (3^(r+1))).filter (fun Z => ∃ A < 2*3^r,
        6*196609*2^(r+1+A) ≤ 3^(r+1) ∧ 3^(r+1) ∣ 2^A*Z+1)) =
      ((Finset.range (2*3^r)).filter (fun A => 6*196609*2^(r+1+A) ≤ 3^(r+1))).image
        (lever (r+1)) := by
    ext Z
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hZ, A, hA, hc, hd⟩
      exact ⟨A, ⟨hA, hc⟩, lever_unique (lever_spec _ _) hd (lever_lt _ _) hZ⟩
    · rintro ⟨A, ⟨hA, hc⟩, rfl⟩
      exact ⟨lever_lt _ _, A, hA, hc, lever_spec _ _⟩
  rw [img]
  apply Finset.card_image_of_injOn
  intro A hA B hB e
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hA hB
  exact lever_injective hA.1 hB.1 e

/-- For `H ≤ 34` there are no admissible exponents. -/
theorem lever_count_small (H : ℕ) (hH : H ≤ 34) :
    ((Finset.range (2*3^(H-1))).filter (fun A => 6*196609*2^(H+A) ≤ 3^H)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A _ hc
  have base : 3^H < 6*196609*2^H := by interval_cases H <;> norm_num
  have mono : 2^H ≤ 2^(H+A) := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.mul_le_mul_left (6*196609) mono
  omega

/-- Both counts are `0` for `1 ≤ H ≤ 34`. -/
theorem lever_class_count_small (H : ℕ) (hH : 1 ≤ H) (hH' : H ≤ 34) :
    ((Finset.range (3^H)).filter (fun Z => ∃ A < 2*3^(H-1),
        6*196609*2^(H+A) ≤ 3^H ∧ 3^H ∣ 2^A*Z+1)).card = 0 := by
  rw [lever_class_count H hH]; exact lever_count_small H hH'

end CollatzConjecture.OneBlockLeverCount
