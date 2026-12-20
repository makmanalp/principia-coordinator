import Mathlib

/-!
# 12/21 residue rigidity (step S4b of n-951a58aed6)

Packet dynamics of anton's (Q1′) argument, completed by Pandoro188 in n-951a58aed6.
Work in `ℤ_[2]`. For a residue `r` mod 8, `T^3 z = (P r * z + H r) / 8` for `z ≡ r mod 8`,
and `J r` is the number of odd steps. A packet step for a bit `b` on a state `(λ, E)`:
`c := E + b * λ / 9`, `r := (-c) mod 8`, `λ' := P r * λ / 9`, `E' := (P r * c - H r) / 8`
(an exact division), with weight `J r - 2`. A state is safe to depth `n` when along every
bit word of length `≤ n` every prefix sum of the weights is `≥ 0`.

Main theorem `residue_rigidity`: for `n ≥ 2`, if `λ ≡ 3 mod 8` and `(λ, E)` is safe to depth `n`,
then `(λ, λ + E) ≡ (3, 10)` or `(-5, 5)` modulo `8^(n-1)`.

Proof (n-951a58aed6 §2): depth-1 safety forces `E ≡ 7` or `2 mod 8`; near the fixed states
`F1 = (3, 7)` and `F2 = (-5, 10)` both bits read `P = 9` and act linearly with weight 0
(`8E₀ = 9E - E_F`, `8E₁ = 9E + λ - M_F`). The case `n = 3` is a finite check over
`(ZMod 64)²` (`decide`). For `n ≥ 4`, subtracting the two children's congruences gives
`8^(n-1) ∣ λ - λ_F` directly, and `64 ∤ 8` rules out the other fixed state.
-/

namespace CollatzConjecture.ResidueRigidity1221

open PadicInt

/-- Multiplier of `T^3` on the residue class `r` mod 8 (`3^(J r)`). -/
def P : Fin 8 → ℕ := ![1, 9, 3, 9, 3, 3, 9, 27]
/-- Offset of `T^3` on the residue class `r` mod 8. -/
def H : Fin 8 → ℤ := ![0, 7, 2, 5, 4, 1, 10, 19]
/-- Number of odd steps of `T^3` on the residue class `r` mod 8. -/
def J : Fin 8 → ℤ := ![0, 2, 1, 2, 1, 1, 2, 3]

theorem dvd_two_pow_iff (k : ℕ) (x : ℤ_[2]) : (2 : ℤ_[2]) ^ k ∣ x ↔ toZModPow k x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  simp

theorem isUnit_nine : IsUnit (9 : ℤ_[2]) := by
  by_contra h
  have h1 : ‖(9 : ℤ_[2])‖ < 1 := PadicInt.mem_nonunits.mp h
  rw [PadicInt.norm_lt_one_iff_dvd] at h1
  have h2 : (2 : ℤ_[2]) ^ 1 ∣ 9 := by simpa using h1
  rw [dvd_two_pow_iff, map_ofNat] at h2
  exact absurd h2 (by decide)

/-- The inverse of the unit `9` in `ℤ_[2]`. -/
noncomputable def inv9 : ℤ_[2] := ↑(isUnit_nine.unit⁻¹)

theorem nine_mul_inv9 : (9 : ℤ_[2]) * inv9 = 1 := by
  have h := isUnit_nine.unit.mul_inv
  rw [IsUnit.unit_spec] at h
  exact h

/-- Residue mod 8, via `toZModPow 3`. -/
noncomputable def res8 (x : ℤ_[2]) : Fin 8 := ⟨(toZModPow 3 x).val, ZMod.val_lt _⟩

open Classical in
/-- Exact division by 8 (junk value 0 when 8 does not divide). -/
noncomputable def div8 (x : ℤ_[2]) : ℤ_[2] := if h : (8 : ℤ_[2]) ∣ x then Classical.choose h else 0

theorem eight_mul_div8 {x : ℤ_[2]} (h : (8 : ℤ_[2]) ∣ x) : 8 * div8 x = x := by
  unfold div8
  rw [dif_pos h]
  exact (Classical.choose_spec h).symm

/-- `c := E + b * λ / 9`. -/
noncomputable def cOf (b : Bool) (s : ℤ_[2] × ℤ_[2]) : ℤ_[2] :=
  s.2 + (if b then s.1 * inv9 else 0)

/-- `r := (-c) mod 8`. -/
noncomputable def rOf (b : Bool) (s : ℤ_[2] × ℤ_[2]) : Fin 8 := res8 (-(cOf b s))

/-- The packet step: `λ' = P r * λ / 9`, `E' = (P r * c - H r) / 8`. -/
noncomputable def step (b : Bool) (s : ℤ_[2] × ℤ_[2]) : ℤ_[2] × ℤ_[2] :=
  (((P (rOf b s) : ℕ) : ℤ_[2]) * s.1 * inv9,
   div8 (((P (rOf b s) : ℕ) : ℤ_[2]) * cOf b s - ((H (rOf b s) : ℤ) : ℤ_[2])))

/-- The packet's weight `J r - 2`. -/
noncomputable def weight (b : Bool) (s : ℤ_[2] × ℤ_[2]) : ℤ := J (rOf b s) - 2

/-- The weights along a bit word. -/
noncomputable def weights : List Bool → ℤ_[2] × ℤ_[2] → List ℤ
  | [], _ => []
  | b :: w, s => weight b s :: weights w (step b s)

/-- Safe to depth `n`: along every bit word of length `≤ n`, every prefix sum of the weights
is `≥ 0`. -/
def safe (n : ℕ) (s : ℤ_[2] × ℤ_[2]) : Prop :=
  ∀ w : List Bool, w.length ≤ n → ∀ k ≤ w.length, 0 ≤ ((weights w s).take k).sum

/-- `(λ, λ + E) ≡ (3, 10)` or `(-5, 5)` modulo `8^k`. -/
def near (k : ℕ) (l E : ℤ_[2]) : Prop :=
  ((8 : ℤ_[2]) ^ k ∣ l - 3 ∧ (8 : ℤ_[2]) ^ k ∣ l + E - 10) ∨
  ((8 : ℤ_[2]) ^ k ∣ l + 5 ∧ (8 : ℤ_[2]) ^ k ∣ l + E - 5)

/-! ## Congruences through `toZModPow` -/

theorem dvd8_iff (x : ℤ_[2]) : (8 : ℤ_[2]) ∣ x ↔ toZModPow 3 x = 0 := by
  rw [show (8 : ℤ_[2]) = 2 ^ 3 by norm_num]
  exact dvd_two_pow_iff 3 x

theorem dvd64_iff (x : ℤ_[2]) : (64 : ℤ_[2]) ∣ x ↔ toZModPow 6 x = 0 := by
  rw [show (64 : ℤ_[2]) = 2 ^ 6 by norm_num]
  exact dvd_two_pow_iff 6 x

theorem phi3_eq {x c : ℤ_[2]} (h : (8 : ℤ_[2]) ∣ x - c) : toZModPow 3 x = toZModPow 3 c := by
  rw [dvd8_iff, map_sub, sub_eq_zero] at h
  exact h

theorem phi_inv9 : toZModPow 3 inv9 = 1 := by
  have h := congrArg (toZModPow 3) nine_mul_inv9
  rw [map_mul, map_one, map_ofNat] at h
  have h9 : (9 : ZMod (2 ^ 3)) = 1 := by decide
  rw [h9, one_mul] at h
  exact h

theorem eight_ne_zero : (8 : ℤ_[2]) ≠ 0 := by
  intro h
  have := congrArg (toZModPow 6) h
  rw [map_ofNat, map_zero] at this
  exact absurd this (by decide)

theorem not_dvd_eight {j : ℕ} (hj : 2 ≤ j) : ¬ (8 : ℤ_[2]) ^ j ∣ 8 := by
  intro h
  have h64 : (64 : ℤ_[2]) ∣ 8 := by
    have : (64 : ℤ_[2]) ∣ 8 ^ j := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [pow_add]
      exact Dvd.dvd.mul_right ⟨1, by norm_num⟩ _
    exact this.trans h
  rw [dvd64_iff, map_ofNat] at h64
  exact absurd h64 (by decide)

/-! ## Computing a step -/

theorem rOf_eq (b : Bool) (s : ℤ_[2] × ℤ_[2]) (v : ZMod (2 ^ 3))
    (h : toZModPow 3 (-(cOf b s)) = v) (r : Fin 8) (hv : v.val = r.val) : rOf b s = r := by
  apply Fin.ext
  show (toZModPow 3 (-(cOf b s))).val = r.val
  rw [h, hv]

theorem step_lin (b : Bool) (s : ℤ_[2] × ℤ_[2]) (r : Fin 8) (hr : rOf b s = r) (hP : P r = 9)
    (hJ : J r = 2) (h : ℤ) (hH : H r = h) (hd : (8 : ℤ_[2]) ∣ 9 * cOf b s - (h : ℤ_[2])) :
    (step b s).1 = s.1 ∧ 8 * (step b s).2 = 9 * cOf b s - (h : ℤ_[2]) ∧ weight b s = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · show ((P (rOf b s) : ℕ) : ℤ_[2]) * s.1 * inv9 = s.1
    rw [hr, hP]
    push_cast
    linear_combination s.1 * nine_mul_inv9
  · show 8 * div8 (((P (rOf b s) : ℕ) : ℤ_[2]) * cOf b s - ((H (rOf b s) : ℤ) : ℤ_[2])) = _
    rw [hr, hP, hH]
    push_cast
    exact eight_mul_div8 hd
  · show J (rOf b s) - 2 = 0
    rw [hr, hJ]
    norm_num

theorem cOf_false (l E : ℤ_[2]) : cOf false (l, E) = E := by simp [cOf]

theorem cOf_true (l E : ℤ_[2]) : cOf true (l, E) = E + l * inv9 := by simp [cOf]

theorem nine_cOf_true (l E : ℤ_[2]) : 9 * cOf true (l, E) = 9 * E + l := by
  rw [cOf_true]
  linear_combination l * nine_mul_inv9

/-- Near `F1 = (3, 7)`: both bits read `P = 9`, keep `λ`, weight 0. -/
theorem lin_F1 (l E : ℤ_[2]) (hl : (8 : ℤ_[2]) ∣ l - 3) (hE : (8 : ℤ_[2]) ∣ E - 7) :
    (step false (l, E)).1 = l ∧ 8 * (step false (l, E)).2 = 9 * E - 7 ∧
      weight false (l, E) = 0 ∧
    (step true (l, E)).1 = l ∧ 8 * (step true (l, E)).2 = 9 * E + l - 10 ∧
      weight true (l, E) = 0 := by
  have pl : toZModPow 3 l = 3 := by rw [phi3_eq hl, map_ofNat]
  have pE : toZModPow 3 E = 7 := by rw [phi3_eq hE, map_ofNat]
  have r0 : rOf false (l, E) = 1 :=
    rOf_eq _ _ (-7) (by rw [cOf_false, map_neg, pE]) _ (by decide)
  have r1 : rOf true (l, E) = 6 :=
    rOf_eq _ _ (-(7 + 3))
      (by rw [cOf_true, map_neg, map_add, map_mul, pE, pl, phi_inv9, mul_one]) _ (by decide)
  obtain ⟨a0, b0, w0⟩ := step_lin false (l, E) 1 r0 (by decide) (by decide) 7 (by decide)
    (by
      rw [cOf_false]
      push_cast
      rw [show 9 * E - 7 = 9 * (E - 7) + 8 * 7 by ring]
      exact dvd_add (Dvd.dvd.mul_left hE 9) (dvd_mul_right _ _))
  obtain ⟨a1, b1, w1⟩ := step_lin true (l, E) 6 r1 (by decide) (by decide) 10 (by decide)
    (by
      rw [nine_cOf_true]
      push_cast
      rw [show 9 * E + l - 10 = 9 * (E - 7) + (l - 3) + 8 * 7 by ring]
      exact dvd_add (dvd_add (Dvd.dvd.mul_left hE 9) hl) (dvd_mul_right _ _))
  refine ⟨a0, ?_, w0, a1, ?_, w1⟩
  · rw [b0, cOf_false]
    push_cast
    ring
  · rw [b1, nine_cOf_true]
    push_cast
    ring

/-- Near `F2 = (-5, 10)`: both bits read `P = 9`, keep `λ`, weight 0. -/
theorem lin_F2 (l E : ℤ_[2]) (hl : (8 : ℤ_[2]) ∣ l - 3) (hE : (8 : ℤ_[2]) ∣ E - 2) :
    (step false (l, E)).1 = l ∧ 8 * (step false (l, E)).2 = 9 * E - 10 ∧
      weight false (l, E) = 0 ∧
    (step true (l, E)).1 = l ∧ 8 * (step true (l, E)).2 = 9 * E + l - 5 ∧
      weight true (l, E) = 0 := by
  have pl : toZModPow 3 l = 3 := by rw [phi3_eq hl, map_ofNat]
  have pE : toZModPow 3 E = 2 := by rw [phi3_eq hE, map_ofNat]
  have r0 : rOf false (l, E) = 6 :=
    rOf_eq _ _ (-2) (by rw [cOf_false, map_neg, pE]) _ (by decide)
  have r1 : rOf true (l, E) = 3 :=
    rOf_eq _ _ (-(2 + 3))
      (by rw [cOf_true, map_neg, map_add, map_mul, pE, pl, phi_inv9, mul_one]) _ (by decide)
  obtain ⟨a0, b0, w0⟩ := step_lin false (l, E) 6 r0 (by decide) (by decide) 10 (by decide)
    (by
      rw [cOf_false]
      push_cast
      rw [show 9 * E - 10 = 9 * (E - 2) + 8 * 1 by ring]
      exact dvd_add (Dvd.dvd.mul_left hE 9) (dvd_mul_right _ _))
  obtain ⟨a1, b1, w1⟩ := step_lin true (l, E) 3 r1 (by decide) (by decide) 5 (by decide)
    (by
      rw [nine_cOf_true]
      push_cast
      rw [show 9 * E + l - 5 = 9 * (E - 2) + (l - 3) + 8 * 2 by ring]
      exact dvd_add (dvd_add (Dvd.dvd.mul_left hE 9) hl) (dvd_mul_right _ _))
  refine ⟨a0, ?_, w0, a1, ?_, w1⟩
  · rw [b0, cOf_false]
    push_cast
    ring
  · rw [b1, nine_cOf_true]
    push_cast
    ring

/-- Depth-1 safety with `λ ≡ 3 mod 8` forces `E ≡ 7` or `E ≡ 2 mod 8`. -/
theorem good_of_weights (l E : ℤ_[2]) (hl : (8 : ℤ_[2]) ∣ l - 3)
    (w0 : 0 ≤ weight false (l, E)) (w1 : 0 ≤ weight true (l, E)) :
    (8 : ℤ_[2]) ∣ E - 7 ∨ (8 : ℤ_[2]) ∣ E - 2 := by
  have pl : toZModPow 3 l = 3 := by rw [phi3_eq hl, map_ofNat]
  have r0 : rOf false (l, E) = ⟨(-(toZModPow 3 E)).val, ZMod.val_lt _⟩ :=
    rOf_eq _ _ (-(toZModPow 3 E)) (by rw [cOf_false, map_neg]) _ rfl
  have r1 : rOf true (l, E) = ⟨(-(toZModPow 3 E + 3)).val, ZMod.val_lt _⟩ :=
    rOf_eq _ _ (-(toZModPow 3 E + 3))
      (by rw [cOf_true, map_neg, map_add, map_mul, pl, phi_inv9, mul_one]) _ rfl
  unfold weight at w0 w1
  rw [r0] at w0
  rw [r1] at w1
  have key : ∀ e : ZMod (2 ^ 3), 0 ≤ J ⟨(-e).val, ZMod.val_lt _⟩ - 2 →
      0 ≤ J ⟨(-(e + 3)).val, ZMod.val_lt _⟩ - 2 → e = 7 ∨ e = 2 := by decide +kernel
  rcases key _ w0 w1 with h | h
  · left
    rw [dvd8_iff, map_sub, h, map_ofNat, sub_self]
  · right
    rw [dvd8_iff, map_sub, h, map_ofNat, sub_self]

/-! ## Safety bookkeeping -/

theorem safe_weight {n : ℕ} {s : ℤ_[2] × ℤ_[2]} (h : safe n s) (hn : 1 ≤ n) (b : Bool) :
    0 ≤ weight b s := by
  have := h [b] (by simpa using hn) 1 (by simp)
  simpa [weights] using this

theorem safe_step {n : ℕ} {s : ℤ_[2] × ℤ_[2]} (h : safe (n + 1) s) (b : Bool)
    (hw : weight b s = 0) : safe n (step b s) := by
  intro w hw' k hk
  have := h (b :: w) (by simp; omega) (k + 1) (by simp; omega)
  simpa [weights, hw] using this

/-! ## The induction step (r ≥ 4) -/

theorem core_l (j : ℕ) (l E E0 E1 lF EF MG : ℤ_[2])
    (h0 : 8 * E0 = 9 * E - EF) (h1 : 8 * E1 = 9 * E + l - (lF + EF))
    (b0 : (8 : ℤ_[2]) ^ j ∣ l + E0 - MG) (b1 : (8 : ℤ_[2]) ^ j ∣ l + E1 - MG) :
    (8 : ℤ_[2]) ^ (j + 1) ∣ l - lF := by
  have := dvd_sub (mul_dvd_mul_left (8 : ℤ_[2]) b0) (mul_dvd_mul_left (8 : ℤ_[2]) b1)
  rw [show 8 * (l + E0 - MG) - 8 * (l + E1 - MG) = -(l - lF) by linear_combination h0 - h1,
    dvd_neg, ← pow_succ'] at this
  exact this

theorem core_E (j : ℕ) (l E E0 lF EF : ℤ_[2]) (h0 : 8 * E0 = 9 * E - EF)
    (hl : (8 : ℤ_[2]) ^ (j + 1) ∣ l - lF) (b0 : (8 : ℤ_[2]) ^ j ∣ l + E0 - (lF + EF)) :
    (8 : ℤ_[2]) ^ (j + 1) ∣ l + E - (lF + EF) := by
  have h8 := mul_dvd_mul_left (8 : ℤ_[2]) b0
  rw [← pow_succ'] at h8
  have h9 : (8 : ℤ_[2]) ^ (j + 1) ∣ 9 * (E - EF) := by
    have := dvd_sub h8 (Dvd.dvd.mul_left hl 8)
    rw [show 8 * (l + E0 - (lF + EF)) - 8 * (l - lF) = 9 * (E - EF) by
      linear_combination h0] at this
    exact this
  have hE : (8 : ℤ_[2]) ^ (j + 1) ∣ E - EF := by
    have := Dvd.dvd.mul_left h9 inv9
    rw [show inv9 * (9 * (E - EF)) = E - EF by linear_combination (E - EF) * nine_mul_inv9]
      at this
    exact this
  rw [show l + E - (lF + EF) = (l - lF) + (E - EF) by ring]
  exact dvd_add hl hE

theorem finish_same (j : ℕ) (hj : 2 ≤ j) (l E E0 E1 lF EF lG EG : ℤ_[2])
    (hF : (lF = 3 ∧ EF = 7) ∨ (lF = -5 ∧ EF = 10))
    (hG : (lG = 3 ∧ EG = 7) ∨ (lG = -5 ∧ EG = 10))
    (h0 : 8 * E0 = 9 * E - EF) (h1 : 8 * E1 = 9 * E + l - (lF + EF))
    (a : (8 : ℤ_[2]) ^ j ∣ l - lG) (b0 : (8 : ℤ_[2]) ^ j ∣ l + E0 - (lG + EG))
    (b1 : (8 : ℤ_[2]) ^ j ∣ l + E1 - (lG + EG)) :
    (8 : ℤ_[2]) ^ (j + 1) ∣ l - lF ∧ (8 : ℤ_[2]) ^ (j + 1) ∣ l + E - (lF + EF) := by
  have hl := core_l j l E E0 E1 lF EF (lG + EG) h0 h1 b0 b1
  have hd : (8 : ℤ_[2]) ^ j ∣ lG - lF := by
    have := dvd_sub ((pow_dvd_pow 8 (Nat.le_succ j)).trans hl) a
    rw [show l - lF - (l - lG) = lG - lF by ring] at this
    exact this
  rcases hF with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hl, core_E j l E E0 3 7 h0 hl b0⟩
  · exact absurd (by rw [show (-5 : ℤ_[2]) - 3 = -8 by norm_num] at hd; exact dvd_neg.mp hd)
      (not_dvd_eight hj)
  · exact absurd (by rw [show (3 : ℤ_[2]) - -5 = 8 by norm_num] at hd; exact hd)
      (not_dvd_eight hj)
  · exact ⟨hl, core_E j l E E0 (-5) 10 h0 hl b0⟩

theorem core (j : ℕ) (hj : 2 ≤ j) (l E E0 E1 lF EF : ℤ_[2])
    (hF : (lF = 3 ∧ EF = 7) ∨ (lF = -5 ∧ EF = 10))
    (h0 : 8 * E0 = 9 * E - EF) (h1 : 8 * E1 = 9 * E + l - (lF + EF))
    (n0 : near j l E0) (n1 : near j l E1) :
    (8 : ℤ_[2]) ^ (j + 1) ∣ l - lF ∧ (8 : ℤ_[2]) ^ (j + 1) ∣ l + E - (lF + EF) := by
  have e1 : (10 : ℤ_[2]) = 3 + 7 := by norm_num
  have e2 : (5 : ℤ_[2]) = -5 + 10 := by norm_num
  have e3 : l + 5 = l - (-5 : ℤ_[2]) := by ring
  rcases n0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases n1 with ⟨a1, b1⟩ | ⟨a1, b1⟩
  · rw [e1] at b0 b1
    exact finish_same j hj l E E0 E1 lF EF 3 7 hF (Or.inl ⟨rfl, rfl⟩) h0 h1 a0 b0 b1
  · have := dvd_sub a1 a0
    rw [show l + 5 - (l - 3) = (8 : ℤ_[2]) by ring] at this
    exact absurd this (not_dvd_eight hj)
  · have := dvd_sub a0 a1
    rw [show l + 5 - (l - 3) = (8 : ℤ_[2]) by ring] at this
    exact absurd this (not_dvd_eight hj)
  · rw [e2] at b0 b1
    rw [e3] at a0
    exact finish_same j hj l E E0 E1 lF EF (-5) 10 hF (Or.inr ⟨rfl, rfl⟩) h0 h1 a0 b0 b1

/-! ## The base case r = 3 -/

/-- `y ≡ 56` or `16 mod 64`, i.e. `y = 8Y` with `Y ≡ 7` or `2 mod 8`. -/
def g8 (y : ℤ_[2]) : Prop := (64 : ℤ_[2]) ∣ y - 56 ∨ (64 : ℤ_[2]) ∣ y - 16

/-- What safety to depth 2 says about a state `(λ, X)`. -/
def CF (l X : ℤ_[2]) : Prop :=
  ((8 : ℤ_[2]) ∣ X - 7 ∧ g8 (9 * X - 7) ∧ g8 (9 * X + l - 10)) ∨
  ((8 : ℤ_[2]) ∣ X - 2 ∧ g8 (9 * X - 10) ∧ g8 (9 * X + l - 5))

theorem g8_of {Y y : ℤ_[2]} (hY : 8 * Y = y) (h : (8 : ℤ_[2]) ∣ Y - 7 ∨ (8 : ℤ_[2]) ∣ Y - 2) :
    g8 y := by
  rcases h with h | h
  · left
    have := mul_dvd_mul_left (8 : ℤ_[2]) h
    rw [show (8 : ℤ_[2]) * 8 = 64 by norm_num,
      show 8 * (Y - 7) = y - 56 by rw [← hY]; ring] at this
    exact this
  · right
    have := mul_dvd_mul_left (8 : ℤ_[2]) h
    rw [show (8 : ℤ_[2]) * 8 = 64 by norm_num,
      show 8 * (Y - 2) = y - 16 by rw [← hY]; ring] at this
    exact this

theorem cf_of_safe2 (l X : ℤ_[2]) (hl : (8 : ℤ_[2]) ∣ l - 3) (hs : safe 2 (l, X)) : CF l X := by
  rcases good_of_weights l X hl (safe_weight hs (by norm_num) false)
      (safe_weight hs (by norm_num) true) with hX | hX
  · obtain ⟨p0, e0, w0, p1, e1, w1⟩ := lin_F1 l X hl hX
    have s0 := safe_step hs false w0
    have s1 := safe_step hs true w1
    rw [show step false (l, X) = (l, (step false (l, X)).2) from Prod.ext p0 rfl] at s0
    rw [show step true (l, X) = (l, (step true (l, X)).2) from Prod.ext p1 rfl] at s1
    left
    exact ⟨hX,
      g8_of e0 (good_of_weights l _ hl (safe_weight s0 le_rfl false) (safe_weight s0 le_rfl true)),
      g8_of e1 (good_of_weights l _ hl (safe_weight s1 le_rfl false) (safe_weight s1 le_rfl true))⟩
  · obtain ⟨p0, e0, w0, p1, e1, w1⟩ := lin_F2 l X hl hX
    have s0 := safe_step hs false w0
    have s1 := safe_step hs true w1
    rw [show step false (l, X) = (l, (step false (l, X)).2) from Prod.ext p0 rfl] at s0
    rw [show step true (l, X) = (l, (step true (l, X)).2) from Prod.ext p1 rfl] at s1
    right
    exact ⟨hX,
      g8_of e0 (good_of_weights l _ hl (safe_weight s0 le_rfl false) (safe_weight s0 le_rfl true)),
      g8_of e1 (good_of_weights l _ hl (safe_weight s1 le_rfl false) (safe_weight s1 le_rfl true))⟩

/-- `y ≡ 56` or `16` in `ZMod 64`. -/
abbrev g64 (y : ZMod (2 ^ 6)) : Prop := y - 56 = 0 ∨ y - 16 = 0

/-- `CF` read in `ZMod 64`. -/
abbrev G64 (x l : ZMod (2 ^ 6)) : Prop :=
  (8 * (x - 7) = 0 ∧ g64 (9 * x - 7) ∧ g64 (9 * x + l - 10)) ∨
  (8 * (x - 2) = 0 ∧ g64 (9 * x - 10) ∧ g64 (9 * x + l - 5))

theorem g64_of {y : ℤ_[2]} (h : g8 y) : g64 (toZModPow 6 y) := by
  rcases h with h | h
  · left
    rw [dvd64_iff, map_sub, map_ofNat] at h
    exact h
  · right
    rw [dvd64_iff, map_sub, map_ofNat] at h
    exact h

theorem phi6_of_dvd8 {z : ℤ_[2]} (h : (8 : ℤ_[2]) ∣ z) : 8 * toZModPow 6 z = 0 := by
  obtain ⟨w, rfl⟩ := h
  rw [map_mul, map_ofNat, ← mul_assoc]
  have : (8 * 8 : ZMod (2 ^ 6)) = 0 := by decide
  rw [this, zero_mul]

theorem transfer (l X : ℤ_[2]) (h : CF l X) : G64 (toZModPow 6 X) (toZModPow 6 l) := by
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · left
    have a' := phi6_of_dvd8 a
    have b' := g64_of b
    have c' := g64_of c
    simp only [map_sub, map_add, map_mul, map_ofNat] at a' b' c'
    exact ⟨a', b', c'⟩
  · right
    have a' := phi6_of_dvd8 a
    have b' := g64_of b
    have c' := g64_of c
    simp only [map_sub, map_add, map_mul, map_ofNat] at a' b' c'
    exact ⟨a', b', c'⟩

theorem key_F1 : ∀ a e : ZMod (2 ^ 6),
    G64 (7 + 9 * e) (3 + 8 * a) → G64 (7 + 9 * e + a) (3 + 8 * a) →
      8 * a = 0 ∧ 8 * e = 0 := by
  decide +kernel

theorem key_F2 : ∀ a e : ZMod (2 ^ 6),
    G64 (10 + 9 * e) (-5 + 8 * a) → G64 (10 + 9 * e + a) (-5 + 8 * a) →
      8 * a = 0 ∧ 8 * e = 0 := by
  decide +kernel

theorem base_two (l E : ℤ_[2]) (hl : (8 : ℤ_[2]) ∣ l - 3) (hs : safe 3 (l, E)) :
    near 2 l E := by
  have h64 : (8 : ℤ_[2]) ^ 2 = 64 := by norm_num
  rcases good_of_weights l E hl (safe_weight hs (by norm_num) false)
      (safe_weight hs (by norm_num) true) with hE | hE
  · obtain ⟨p0, e0, w0, p1, e1, w1⟩ := lin_F1 l E hl hE
    have s0 := safe_step hs false w0
    have s1 := safe_step hs true w1
    rw [show step false (l, E) = (l, (step false (l, E)).2) from Prod.ext p0 rfl] at s0
    rw [show step true (l, E) = (l, (step true (l, E)).2) from Prod.ext p1 rfl] at s1
    have t0 := transfer _ _ (cf_of_safe2 l _ hl s0)
    have t1 := transfer _ _ (cf_of_safe2 l _ hl s1)
    obtain ⟨a, ha⟩ := hl
    obtain ⟨e, he⟩ := hE
    have q0 : (step false (l, E)).2 = 7 + 9 * e :=
      mul_left_cancel₀ eight_ne_zero (by linear_combination e0 + 9 * he)
    have q1 : (step true (l, E)).2 = 7 + 9 * e + a :=
      mul_left_cancel₀ eight_ne_zero (by linear_combination e1 + 9 * he + ha)
    have ql : l = 3 + 8 * a := by linear_combination ha
    have pq0 : toZModPow 6 (step false (l, E)).2 = 7 + 9 * toZModPow 6 e := by
      rw [q0]; simp only [map_add, map_mul, map_ofNat]
    have pq1 : toZModPow 6 (step true (l, E)).2 = 7 + 9 * toZModPow 6 e + toZModPow 6 a := by
      rw [q1]; simp only [map_add, map_mul, map_ofNat]
    have pql : toZModPow 6 l = 3 + 8 * toZModPow 6 a := by
      rw [ql]; simp only [map_add, map_mul, map_ofNat]
    rw [pq0, pql] at t0
    rw [pq1, pql] at t1
    obtain ⟨ka, ke⟩ := key_F1 _ _ t0 t1
    left
    rw [h64]
    constructor
    · rw [ha, dvd64_iff, map_mul, map_ofNat]
      exact ka
    · rw [show l + E - 10 = 8 * a + 8 * e by linear_combination ha + he, dvd64_iff, map_add,
        map_mul, map_mul, map_ofNat, ka, ke, add_zero]
  · obtain ⟨p0, e0, w0, p1, e1, w1⟩ := lin_F2 l E hl hE
    have s0 := safe_step hs false w0
    have s1 := safe_step hs true w1
    rw [show step false (l, E) = (l, (step false (l, E)).2) from Prod.ext p0 rfl] at s0
    rw [show step true (l, E) = (l, (step true (l, E)).2) from Prod.ext p1 rfl] at s1
    have t0 := transfer _ _ (cf_of_safe2 l _ hl s0)
    have t1 := transfer _ _ (cf_of_safe2 l _ hl s1)
    obtain ⟨a, ha⟩ := hl
    obtain ⟨e, he⟩ := hE
    -- shift to `l = -5 + 8a'`, `E = 10 + 8e'`
    have q0 : (step false (l, E)).2 = 10 + 9 * (e - 1) :=
      mul_left_cancel₀ eight_ne_zero (by linear_combination e0 + 9 * he)
    have q1 : (step true (l, E)).2 = 10 + 9 * (e - 1) + (a + 1) :=
      mul_left_cancel₀ eight_ne_zero (by linear_combination e1 + 9 * he + ha)
    have ql : l = -5 + 8 * (a + 1) := by linear_combination ha
    have pq0 : toZModPow 6 (step false (l, E)).2 = 10 + 9 * toZModPow 6 (e - 1) := by
      rw [q0]; simp only [map_add, map_mul, map_ofNat]
    have pq1 : toZModPow 6 (step true (l, E)).2 =
        10 + 9 * toZModPow 6 (e - 1) + toZModPow 6 (a + 1) := by
      rw [q1]; simp only [map_add, map_mul, map_ofNat]
    have pql : toZModPow 6 l = -5 + 8 * toZModPow 6 (a + 1) := by
      rw [ql]; simp only [map_add, map_mul, map_neg, map_ofNat]
    rw [pq0, pql] at t0
    rw [pq1, pql] at t1
    obtain ⟨ka, ke⟩ := key_F2 _ _ t0 t1
    right
    rw [h64]
    constructor
    · rw [show l + 5 = 8 * (a + 1) by linear_combination ha, dvd64_iff, map_mul, map_ofNat]
      exact ka
    · rw [show l + E - 5 = 8 * (a + 1) + 8 * (e - 1) by linear_combination ha + he, dvd64_iff,
        map_add, map_mul, map_mul, map_ofNat, ka, ke, add_zero]

/-! ## The induction -/

theorem near_one (l E : ℤ_[2]) (hl : (8 : ℤ_[2]) ∣ l - 3)
    (g : (8 : ℤ_[2]) ∣ E - 7 ∨ (8 : ℤ_[2]) ∣ E - 2) : near 1 l E := by
  unfold near
  rw [pow_one]
  rcases g with h | h
  · left
    refine ⟨hl, ?_⟩
    rw [show l + E - 10 = (l - 3) + (E - 7) by ring]
    exact dvd_add hl h
  · right
    refine ⟨?_, ?_⟩
    · rw [show l + 5 = (l - 3) + 8 * 1 by ring]
      exact dvd_add hl (dvd_mul_right _ _)
    · rw [show l + E - 5 = (l - 3) + (E - 2) by ring]
      exact dvd_add hl h

theorem claim : ∀ k : ℕ, 1 ≤ k → ∀ l E : ℤ_[2], (8 : ℤ_[2]) ∣ l - 3 →
    safe (k + 1) (l, E) → near k l E := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk l E hl hs
  have g := good_of_weights l E hl (safe_weight hs (by omega) false)
    (safe_weight hs (by omega) true)
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · interval_cases k
    · exact near_one l E hl g
    · exact base_two l E hl hs
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rcases g with hE | hE
    · obtain ⟨p0, e0, w0, p1, e1, w1⟩ := lin_F1 l E hl hE
      have s0 := safe_step hs false w0
      have s1 := safe_step hs true w1
      rw [show step false (l, E) = (l, (step false (l, E)).2) from Prod.ext p0 rfl] at s0
      rw [show step true (l, E) = (l, (step true (l, E)).2) from Prod.ext p1 rfl] at s1
      have n0 := ih j (by omega) (by omega) l _ hl s0
      have n1 := ih j (by omega) (by omega) l _ hl s1
      have := core j (by omega) l E _ _ 3 7 (Or.inl ⟨rfl, rfl⟩) e0 (by rw [e1]; ring) n0 n1
      left
      refine ⟨this.1, ?_⟩
      have h2 := this.2
      rwa [show (3 : ℤ_[2]) + 7 = 10 by norm_num] at h2
    · obtain ⟨p0, e0, w0, p1, e1, w1⟩ := lin_F2 l E hl hE
      have s0 := safe_step hs false w0
      have s1 := safe_step hs true w1
      rw [show step false (l, E) = (l, (step false (l, E)).2) from Prod.ext p0 rfl] at s0
      rw [show step true (l, E) = (l, (step true (l, E)).2) from Prod.ext p1 rfl] at s1
      have n0 := ih j (by omega) (by omega) l _ hl s0
      have n1 := ih j (by omega) (by omega) l _ hl s1
      have := core j (by omega) l E _ _ (-5) 10 (Or.inr ⟨rfl, rfl⟩) e0 (by rw [e1]; ring) n0 n1
      right
      refine ⟨?_, ?_⟩
      · have h1 := this.1
        rwa [show l - (-5 : ℤ_[2]) = l + 5 by ring] at h1
      · have h2 := this.2
        rwa [show (-5 : ℤ_[2]) + 10 = 5 by norm_num] at h2

/-- **12/21 residue rigidity** (S4b of n-951a58aed6). For `n ≥ 2`, if `λ ≡ 3 mod 8` and
`(λ, E)` is safe to depth `n`, then `(λ, λ + E) ≡ (3, 10)` or `(-5, 5)` modulo `8^(n-1)`. -/
theorem residue_rigidity (n : ℕ) (hn : 2 ≤ n) (l E : ℤ_[2]) (hl : (8 : ℤ_[2]) ∣ l - 3)
    (hs : safe n (l, E)) :
    ((8 : ℤ_[2]) ^ (n - 1) ∣ l - 3 ∧ (8 : ℤ_[2]) ^ (n - 1) ∣ l + E - 10) ∨
    ((8 : ℤ_[2]) ^ (n - 1) ∣ l + 5 ∧ (8 : ℤ_[2]) ^ (n - 1) ∣ l + E - 5) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact claim k (by omega) l E hl hs

end CollatzConjecture.ResidueRigidity1221
