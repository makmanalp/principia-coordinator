import Mathlib

/-!
# In-window exits are exponentially rare: the fair-word core (n-230aa88a72, §2)

Dingus171's note n-230aa88a72 §2 bounds the exits that happen inside the exact fair-bit window.
Over a block of `2^s` consecutive starts the parity word of the next `s` steps is uniform (Terras
bijection), and along a word the orbit is `T^i(x₀) = μᵢ y + rᵢ`, where the slope multiplies by
`3/2` (odd step) or `1/2` (even step) and the offset moves by `r ↦ (3r+1)/2` or `r ↦ r/2`.
This file proves the counting statements over words, for every word length `m`, all exact
(no probability, no limits):

* `sum_sqrt_slopeAt`: the square-root moment, `∑_w √(slope_m(w)) = 2^m ρ^m √x` with
  `ρ = (√(3/2) + √(1/2))/2 = (1+√3)/(2√2)` (`rho_eq`, `rho_lt_one`).
* `maximal_count`: the slope martingale's maximal inequality,
  `θ · #{w : ∃ i ≤ m, θ ≤ slope_i(w)} ≤ 2^m · x`.
* `guarded_late_hit_count`: guard through `d`, then a hit after `d`:
  `θ · #{w : (∀ i ≤ d, slope_i ≤ B) ∧ ∃ i, d < i ∧ i ≤ m ∧ θ ≤ slope_i} ≤ 2^m √B ρ^d √x`.
* `sum_sqrt_offsetAt_le`, `offset_hit_count`: `∑_w √(r_i(w)+1) ≤ 2^m (ρ^i √(r+1) + ¼ ∑_{k<i} ρ^k)`,
  hence `√(R+1) · #{w : ∃ i ≤ m, R < r_i(w)} ≤ 9 (m+1) 2^m` from `r = 0`.
* `window_exit_count` (the note's displayed bound, word form): for `d ≤ m`, `B < θ`,
  `#{w : guard through d ∧ ∃ i ≤ m, θ ≤ slope_i ∨ R < r_i} ≤ 2^m (√B ρ^d √x / θ + 9(m+1)/√(R+1))`.

Not in this file: the transfer from words to integers (Terras bijection; see
`B17FreeBit.parityWord_bijective` in the ledger) and the deterministic split "an exit above `L`
at step `i` forces `rᵢ > L/2` or a slope above `11.8`".
-/

namespace CollatzConjecture.WindowExitWords

open Finset Real

/-- Slope factor of one step: `3/2` for an odd step (`true`), `1/2` for an even one. -/
noncomputable def c (b : Bool) : ℝ := if b then 3 / 2 else 1 / 2

/-- `slopeAt w i x = x · ∏_{k < min i m} c (w k)`: the slope after `i` steps of the word `w`,
started from slope `x`. -/
noncomputable def slopeAt : {m : ℕ} → (Fin m → Bool) → ℕ → ℝ → ℝ
  | 0, _, _, x => x
  | _ + 1, _, 0, x => x
  | _ + 1, w, i + 1, x => slopeAt (Fin.tail w) i (x * c (w 0))

/-- One offset step: `r ↦ (3r+1)/2` (odd) or `r ↦ r/2` (even). -/
noncomputable def offStep (b : Bool) (r : ℝ) : ℝ := if b then (3 * r + 1) / 2 else r / 2

/-- `offsetAt w i r`: the offset after `i` steps of `w` (at most `m`), started from `r`. -/
noncomputable def offsetAt : {m : ℕ} → (Fin m → Bool) → ℕ → ℝ → ℝ
  | 0, _, _, r => r
  | _ + 1, _, 0, r => r
  | _ + 1, w, i + 1, r => offsetAt (Fin.tail w) i (offStep (w 0) r)

/-- The ratio `ρ = (√(3/2) + √(1/2))/2`, the mean of `√(slope factor)` under a fair bit. -/
noncomputable def rho : ℝ := (Real.sqrt (3 / 2) + Real.sqrt (1 / 2)) / 2

theorem slopeAt_cons_zero {m : ℕ} (b : Bool) (v : Fin m → Bool) (x : ℝ) :
    slopeAt (Fin.cons b v : Fin (m + 1) → Bool) 0 x = x := rfl

theorem slopeAt_cons_succ {m : ℕ} (b : Bool) (v : Fin m → Bool) (i : ℕ) (x : ℝ) :
    slopeAt (Fin.cons b v : Fin (m + 1) → Bool) (i + 1) x = slopeAt v i (x * c b) := by
  show slopeAt (Fin.tail (Fin.cons b v : Fin (m + 1) → Bool)) i
    (x * c ((Fin.cons b v : Fin (m + 1) → Bool) 0)) = _
  rw [Fin.tail_cons, Fin.cons_zero]

theorem offsetAt_cons_zero {m : ℕ} (b : Bool) (v : Fin m → Bool) (r : ℝ) :
    offsetAt (Fin.cons b v : Fin (m + 1) → Bool) 0 r = r := rfl

theorem offsetAt_cons_succ {m : ℕ} (b : Bool) (v : Fin m → Bool) (i : ℕ) (r : ℝ) :
    offsetAt (Fin.cons b v : Fin (m + 1) → Bool) (i + 1) r = offsetAt v i (offStep b r) := by
  show offsetAt (Fin.tail (Fin.cons b v : Fin (m + 1) → Bool)) i
    (offStep ((Fin.cons b v : Fin (m + 1) → Bool) 0) r) = _
  rw [Fin.tail_cons, Fin.cons_zero]

theorem offsetAt_zero {m : ℕ} (w : Fin m → Bool) (r : ℝ) : offsetAt w 0 r = r := by
  cases m <;> rfl

theorem slopeAt_zero {m : ℕ} (w : Fin m → Bool) (x : ℝ) : slopeAt w 0 x = x := by
  cases m <;> rfl

/-- Summing over words of length `m+1` = summing over the first letter and the rest. -/
theorem sum_words_succ {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    ∑ w, f w = ∑ v : Fin m → Bool, (f (Fin.cons true v) + f (Fin.cons false v)) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  rfl

theorem c_pos (b : Bool) : 0 < c b := by
  cases b <;> norm_num [c]

theorem slopeAt_nonneg {m : ℕ} (w : Fin m → Bool) (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ slopeAt w i x := by
  induction m generalizing i x with
  | zero => exact hx
  | succ m ih =>
    cases i with
    | zero => exact hx
    | succ i => exact ih _ _ (mul_nonneg hx (c_pos _).le)

theorem offStep_nonneg (b : Bool) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ offStep b r := by
  cases b <;> simp only [offStep] <;> norm_num <;> linarith

theorem offsetAt_nonneg {m : ℕ} (w : Fin m → Bool) (i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ offsetAt w i r := by
  induction m generalizing i r with
  | zero => exact hr
  | succ m ih =>
    cases i with
    | zero => exact hr
    | succ i => exact ih _ _ (offStep_nonneg _ hr)

/-- `√(x·3/2) + √(x·1/2) = 2ρ√x`. -/
theorem sqrt_step (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (x * c true) + Real.sqrt (x * c false) = 2 * rho * Real.sqrt x := by
  simp only [c, rho, if_true]
  rw [Real.sqrt_mul hx, Real.sqrt_mul hx]
  simp only [Bool.false_eq_true, if_false]
  ring

theorem rho_eq : rho = (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have e1 : Real.sqrt (3 / 2) = Real.sqrt 3 / Real.sqrt 2 := Real.sqrt_div' 3 (by norm_num)
  have e2 : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div' 1 (by norm_num), Real.sqrt_one]
  rw [rho, e1, e2]
  field_simp
  ring

theorem rho_pos : 0 < rho := by
  have : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have : 0 ≤ Real.sqrt (3 / 2) := Real.sqrt_nonneg _
  unfold rho; linarith

/-- `ρ ≤ 29/30` (numerically `ρ = 0.96593`). -/
theorem rho_le : rho ≤ 29 / 30 := by
  rw [rho_eq]
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by positivity)]
  -- 1 + √3 ≤ (29/15)√2 ; both sides positive, compare squares
  have hb : 1.41 < Real.sqrt 2 := by nlinarith
  have ha : Real.sqrt 3 < 1.7321 := by nlinarith
  nlinarith [mul_pos h2 h2]

theorem rho_lt_one : rho < 1 := lt_of_le_of_lt rho_le (by norm_num)

/-- **Square-root moment** (exact): `∑_{w ∈ {0,1}^m} √(slope_m(w)) = 2^m ρ^m √x`. -/
theorem sum_sqrt_slopeAt (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ w : Fin m → Bool, Real.sqrt (slopeAt w m x) = 2 ^ m * rho ^ m * Real.sqrt x := by
  induction m generalizing x with
  | zero => simp [slopeAt]
  | succ m ih =>
    rw [sum_words_succ]
    simp only [slopeAt_cons_succ]
    rw [Finset.sum_add_distrib, ih (mul_nonneg hx (c_pos _).le),
      ih (mul_nonneg hx (c_pos _).le), ← mul_add, sqrt_step x hx]
    ring

open Classical in
/-- Indicator of a proposition, as a real number. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem card_eq_sum_ind {m : ℕ} (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℝ) = ∑ w, ind (P w) := by
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold ind
  by_cases h : P w <;> simp [h]

theorem sum_ind_le_card {m : ℕ} (P : (Fin m → Bool) → Prop) :
    ∑ w, ind (P w) ≤ 2 ^ m := by
  calc ∑ w, ind (P w) ≤ ∑ _w : Fin m → Bool, (1 : ℝ) :=
        Finset.sum_le_sum fun w _ => ind_le_one _
    _ = 2 ^ m := by simp

/-- Hit sum form of the maximal inequality. -/
theorem maximal_sum (m : ℕ) {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 < θ) :
    θ * ∑ w : Fin m → Bool, ind (∃ i ≤ m, θ ≤ slopeAt w i x) ≤ 2 ^ m * x := by
  classical
  induction m generalizing x with
  | zero =>
    simp only [Finset.univ_unique, Finset.sum_singleton, pow_zero, one_mul]
    unfold ind
    split_ifs with h
    · obtain ⟨i, -, hi⟩ := h
      simpa [slopeAt] using hi
    · simpa using hx
  | succ m ih =>
    by_cases hxθ : θ ≤ x
    · have := sum_ind_le_card (m := m + 1) (fun w => ∃ i ≤ m + 1, θ ≤ slopeAt w i x)
      calc θ * _ ≤ θ * 2 ^ (m + 1) := mul_le_mul_of_nonneg_left this hθ.le
        _ ≤ 2 ^ (m + 1) * x := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hxθ (by positivity)
    · have key : ∀ (b : Bool) (v : Fin m → Bool),
          ind (∃ i ≤ m + 1, θ ≤ slopeAt (Fin.cons b v : Fin (m + 1) → Bool) i x) =
          ind (∃ i ≤ m, θ ≤ slopeAt v i (x * c b)) := by
        intro b v
        unfold ind
        congr 1
        apply propext
        constructor
        · rintro ⟨i, hi, h⟩
          cases i with
          | zero => exact absurd h hxθ
          | succ i => exact ⟨i, by omega, by rwa [slopeAt_cons_succ] at h⟩
        · rintro ⟨i, hi, h⟩
          exact ⟨i + 1, by omega, by rwa [slopeAt_cons_succ]⟩
      rw [sum_words_succ]
      simp only [key]
      rw [Finset.sum_add_distrib, mul_add]
      have h1 := ih (x := x * c true) (mul_nonneg hx (c_pos _).le)
      have h2 := ih (x := x * c false) (mul_nonneg hx (c_pos _).le)
      have : x * c true + x * c false = 2 * x := by simp only [c]; norm_num; ring
      calc _ ≤ 2 ^ m * (x * c true) + 2 ^ m * (x * c false) := add_le_add h1 h2
        _ = 2 ^ (m + 1) * x := by rw [← mul_add, this]; ring

open Classical in
/-- **Maximal inequality** for the slope martingale:
`θ · #{w ∈ {0,1}^m : ∃ i ≤ m, θ ≤ slope_i(w)} ≤ 2^m x`. -/
theorem maximal_count (m : ℕ) {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 < θ) :
    θ * ((Finset.univ.filter fun w : Fin m → Bool => ∃ i ≤ m, θ ≤ slopeAt w i x).card : ℝ)
      ≤ 2 ^ m * x := by
  classical
  rw [card_eq_sum_ind]; convert maximal_sum m hx hθ

/-- Sum form of the guarded late-hit bound. -/
theorem guarded_sum (d : ℕ) : ∀ (m : ℕ), d ≤ m → ∀ {x θ B : ℝ}, 0 ≤ x → 0 < θ → 0 ≤ B →
    θ * ∑ w : Fin m → Bool,
      ind ((∀ i ≤ d, slopeAt w i x ≤ B) ∧ ∃ i, d < i ∧ i ≤ m ∧ θ ≤ slopeAt w i x)
      ≤ 2 ^ m * Real.sqrt B * rho ^ d * Real.sqrt x := by
  classical
  induction d with
  | zero =>
    intro m _ x θ B hx hθ hB
    by_cases hxB : x ≤ B
    · have hle : ∀ w : Fin m → Bool,
          ind ((∀ i ≤ 0, slopeAt w i x ≤ B) ∧ ∃ i, 0 < i ∧ i ≤ m ∧ θ ≤ slopeAt w i x)
            ≤ ind (∃ i ≤ m, θ ≤ slopeAt w i x) := by
        intro w; unfold ind
        split_ifs with h1 h2 <;> norm_num
        obtain ⟨-, i, -, hi, h⟩ := h1
        exact h2 ⟨i, hi, h⟩
      have hs := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hle w
      have hm := maximal_sum m hx hθ
      have hsq : x ≤ Real.sqrt B * Real.sqrt x := by
        have := Real.sqrt_le_sqrt hxB
        calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
          _ ≤ Real.sqrt B * Real.sqrt x := mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      calc _ ≤ θ * ∑ w : Fin m → Bool, ind (∃ i ≤ m, θ ≤ slopeAt w i x) :=
            mul_le_mul_of_nonneg_left hs hθ.le
        _ ≤ 2 ^ m * x := hm
        _ ≤ 2 ^ m * (Real.sqrt B * Real.sqrt x) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = _ := by ring
    · have h0 : ∀ w : Fin m → Bool,
          ind ((∀ i ≤ 0, slopeAt w i x ≤ B) ∧ ∃ i, 0 < i ∧ i ≤ m ∧ θ ≤ slopeAt w i x) = 0 := by
        intro w; unfold ind
        rw [if_neg]
        rintro ⟨h, -⟩
        exact hxB (by simpa [slopeAt_zero] using h 0 le_rfl)
      simp only [h0, Finset.sum_const_zero, mul_zero]
      positivity
  | succ d ih =>
    intro m hdm x θ B hx hθ hB
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    by_cases hxB : x ≤ B
    · have key : ∀ (b : Bool) (v : Fin m → Bool),
          ind ((∀ i ≤ d + 1, slopeAt (Fin.cons b v : Fin (m + 1) → Bool) i x ≤ B) ∧
              ∃ i, d + 1 < i ∧ i ≤ m + 1 ∧ θ ≤ slopeAt (Fin.cons b v : Fin (m + 1) → Bool) i x) =
          ind ((∀ i ≤ d, slopeAt v i (x * c b) ≤ B) ∧
              ∃ i, d < i ∧ i ≤ m ∧ θ ≤ slopeAt v i (x * c b)) := by
        intro b v
        unfold ind
        congr 1
        apply propext
        constructor
        · rintro ⟨hg, i, hi1, hi2, h⟩
          refine ⟨fun j hj => ?_, ?_⟩
          · have := hg (j + 1) (by omega)
            rwa [slopeAt_cons_succ] at this
          · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            exact ⟨i, by omega, by omega, by rwa [slopeAt_cons_succ] at h⟩
        · rintro ⟨hg, i, hi1, hi2, h⟩
          refine ⟨fun j hj => ?_, ⟨i + 1, by omega, by omega, by rwa [slopeAt_cons_succ]⟩⟩
          cases j with
          | zero => rw [slopeAt_cons_zero]; exact hxB
          | succ j => rw [slopeAt_cons_succ]; exact hg j (by omega)
      rw [sum_words_succ]
      simp only [key]
      rw [Finset.sum_add_distrib, mul_add]
      have h1 := ih m (by omega) (x := x * c true) (θ := θ) (B := B)
        (mul_nonneg hx (c_pos _).le) hθ hB
      have h2 := ih m (by omega) (x := x * c false) (θ := θ) (B := B)
        (mul_nonneg hx (c_pos _).le) hθ hB
      calc _ ≤ 2 ^ m * Real.sqrt B * rho ^ d * Real.sqrt (x * c true) +
            2 ^ m * Real.sqrt B * rho ^ d * Real.sqrt (x * c false) := add_le_add h1 h2
        _ = 2 ^ m * Real.sqrt B * rho ^ d *
            (Real.sqrt (x * c true) + Real.sqrt (x * c false)) := by ring
        _ = _ := by rw [sqrt_step x hx]; ring
    · have h0 : ∀ w : Fin (m + 1) → Bool,
          ind ((∀ i ≤ d + 1, slopeAt w i x ≤ B) ∧
            ∃ i, d + 1 < i ∧ i ≤ m + 1 ∧ θ ≤ slopeAt w i x) = 0 := by
        intro w; unfold ind
        rw [if_neg]
        rintro ⟨h, -⟩
        exact hxB (by simpa [slopeAt_zero] using h 0 (Nat.zero_le _))
      simp only [h0, Finset.sum_const_zero, mul_zero]
      have := rho_pos
      positivity

open Classical in
/-- **Guarded late hits**: slope at most `B` through step `d`, then at least `θ` at some step
`i ∈ (d, m]`:
`θ · #{…} ≤ 2^m √B ρ^d √x`. -/
theorem guarded_late_hit_count (d m : ℕ) (hdm : d ≤ m) {x θ B : ℝ} (hx : 0 ≤ x) (hθ : 0 < θ)
    (hB : 0 ≤ B) :
    θ * ((Finset.univ.filter fun w : Fin m → Bool =>
        (∀ i ≤ d, slopeAt w i x ≤ B) ∧ ∃ i, d < i ∧ i ≤ m ∧ θ ≤ slopeAt w i x).card : ℝ)
      ≤ 2 ^ m * Real.sqrt B * rho ^ d * Real.sqrt x := by
  classical
  rw [card_eq_sum_ind]; convert guarded_sum d m hdm hx hθ hB

/-- One offset step in square-root mean: `√(r'+1) + √(r''+1) ≤ 2ρ√(r+1) + 1/2`. -/
theorem off_step (r : ℝ) (hr : 0 ≤ r) :
    Real.sqrt (offStep true r + 1) + Real.sqrt (offStep false r + 1)
      ≤ 2 * rho * Real.sqrt (r + 1) + 1 / 2 := by
  simp only [offStep, if_true, Bool.false_eq_true, if_false]
  have e1 : (3 * r + 1) / 2 + 1 = (3 / 2) * (r + 1) := by ring
  have hr1 : 0 ≤ r + 1 := by linarith
  rw [e1, Real.sqrt_mul (by norm_num) (r + 1)]
  -- √(r/2 + 1) ≤ √(1/2) √(r+1) + 1/2
  have hA : 0 ≤ Real.sqrt (1 / 2) * Real.sqrt (r + 1) := by positivity
  have hsq : (Real.sqrt (1 / 2) * Real.sqrt (r + 1)) ^ 2 = (r + 1) / 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hr1]; ring
  have hA4 : 1 / 4 ≤ Real.sqrt (1 / 2) * Real.sqrt (r + 1) := by
    nlinarith
  have h2 : Real.sqrt (r / 2 + 1) ≤ Real.sqrt (1 / 2) * Real.sqrt (r + 1) + 1 / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  unfold rho
  nlinarith [h2]

/-- Sum form for the offsets at a fixed step `i ≤ m`. -/
theorem sum_sqrt_offsetAt_le : ∀ (m i : ℕ), i ≤ m → ∀ {r : ℝ}, 0 ≤ r →
    ∑ w : Fin m → Bool, Real.sqrt (offsetAt w i r + 1)
      ≤ 2 ^ m * (rho ^ i * Real.sqrt (r + 1) + (1 / 4) * ∑ k ∈ Finset.range i, rho ^ k) := by
  intro m
  induction m with
  | zero =>
    intro i hi r _
    obtain rfl : i = 0 := by omega
    simp [offsetAt]
  | succ m ih =>
    intro i hi r hr
    cases i with
    | zero =>
      simp only [offsetAt_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, pow_zero, one_mul,
        Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      push_cast; exact le_rfl
    | succ i =>
      rw [sum_words_succ]
      simp only [offsetAt_cons_succ]
      rw [Finset.sum_add_distrib]
      have h1 := ih i (by omega) (offStep_nonneg true hr)
      have h2 := ih i (by omega) (offStep_nonneg false hr)
      have hs := off_step r hr
      have hρ := rho_pos
      have hpow : 0 ≤ 2 ^ m * rho ^ i := by positivity
      rw [Finset.sum_range_succ]
      calc _ ≤ 2 ^ m * (rho ^ i * Real.sqrt (offStep true r + 1) +
                (1 / 4) * ∑ k ∈ Finset.range i, rho ^ k) +
              2 ^ m * (rho ^ i * Real.sqrt (offStep false r + 1) +
                (1 / 4) * ∑ k ∈ Finset.range i, rho ^ k) := add_le_add h1 h2
        _ = 2 ^ m * rho ^ i * (Real.sqrt (offStep true r + 1) + Real.sqrt (offStep false r + 1))
              + 2 ^ m * ((1 / 2) * ∑ k ∈ Finset.range i, rho ^ k) := by ring
        _ ≤ 2 ^ m * rho ^ i * (2 * rho * Real.sqrt (r + 1) + 1 / 2)
              + 2 ^ m * ((1 / 2) * ∑ k ∈ Finset.range i, rho ^ k) := by
            gcongr
        _ = _ := by ring

/-- From `r = 0`: `∑_w √(r_i(w)+1) ≤ 9 · 2^m` for each `i ≤ m`. -/
theorem sum_sqrt_offsetAt_le_nine (m i : ℕ) (hi : i ≤ m) :
    ∑ w : Fin m → Bool, Real.sqrt (offsetAt w i 0 + 1) ≤ 9 * 2 ^ m := by
  have h := sum_sqrt_offsetAt_le m i hi (r := 0) le_rfl
  have hρ := rho_pos
  have hgeom : ∑ k ∈ Finset.range i, rho ^ k ≤ 30 := by
    have hg := geom_sum_eq rho_lt_one.ne i
    rw [hg]
    have h1 : 0 < 1 - rho := by linarith [rho_lt_one]
    rw [div_le_iff_of_neg (by linarith)]
    have : 0 ≤ rho ^ i := by positivity
    nlinarith [rho_le]
  have hpi : rho ^ i ≤ 1 := pow_le_one₀ hρ.le rho_lt_one.le
  simp only [zero_add, Real.sqrt_one, mul_one] at h
  calc _ ≤ _ := h
    _ ≤ 2 ^ m * (1 + 1 / 4 * 30) := by gcongr
    _ ≤ 9 * 2 ^ m := by nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) m]

open Classical in
/-- **Offset exits are rare**: `√(R+1) · #{w : ∃ i ≤ m, R < r_i(w)} ≤ 9 (m+1) 2^m`, from `r = 0`. -/
theorem offset_hit_count (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Real.sqrt (R + 1) * ((Finset.univ.filter fun w : Fin m → Bool =>
        ∃ i ≤ m, R < offsetAt w i 0).card : ℝ) ≤ 9 * (m + 1) * 2 ^ m := by
  classical
  rw [card_eq_sum_ind, Finset.mul_sum]
  have hR1 : 0 < Real.sqrt (R + 1) := Real.sqrt_pos.mpr (by linarith)
  have hpt : ∀ w : Fin m → Bool, Real.sqrt (R + 1) * ind (∃ i ≤ m, R < offsetAt w i 0) ≤
      ∑ i ∈ Finset.range (m + 1), Real.sqrt (offsetAt w i 0 + 1) := by
    intro w
    unfold ind
    split_ifs with h
    · obtain ⟨i, hi, hRi⟩ := h
      rw [mul_one]
      have hi' : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      calc Real.sqrt (R + 1) ≤ Real.sqrt (offsetAt w i 0 + 1) :=
            Real.sqrt_le_sqrt (by linarith)
        _ ≤ _ := Finset.single_le_sum (f := fun i => Real.sqrt (offsetAt w i 0 + 1))
            (fun _ _ => Real.sqrt_nonneg _) hi'
    · rw [mul_zero]
      exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  calc _ ≤ ∑ w : Fin m → Bool, ∑ i ∈ Finset.range (m + 1), Real.sqrt (offsetAt w i 0 + 1) :=
        Finset.sum_le_sum fun w _ => hpt w
    _ = ∑ i ∈ Finset.range (m + 1), ∑ w : Fin m → Bool, Real.sqrt (offsetAt w i 0 + 1) :=
        Finset.sum_comm
    _ ≤ ∑ _i ∈ Finset.range (m + 1), (9 * 2 ^ m : ℝ) :=
        Finset.sum_le_sum fun i hi =>
          sum_sqrt_offsetAt_le_nine m i (by have := Finset.mem_range.mp hi; omega)
    _ = 9 * (m + 1) * 2 ^ m := by simp; ring

open Classical in
/-- **In-window exit count** (n-230aa88a72 §2, word form). For `d ≤ m`, a guard `B < θ` and an
offset threshold `R ≥ 0`, the words that keep slope `≤ B` through step `d` and then reach slope
`≥ θ` or offset `> R` by step `m` number at most `2^m (√B ρ^d √x / θ + 9(m+1)/√(R+1))`. -/
theorem window_exit_count (d m : ℕ) (hdm : d ≤ m) {x θ B R : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B)
    (hBθ : B < θ) (hR : 0 ≤ R) :
    ((Finset.univ.filter fun w : Fin m → Bool =>
        (∀ i ≤ d, slopeAt w i x ≤ B) ∧
          ∃ i ≤ m, θ ≤ slopeAt w i x ∨ R < offsetAt w i 0).card : ℝ)
      ≤ 2 ^ m * (Real.sqrt B * rho ^ d * Real.sqrt x / θ + 9 * (m + 1) / Real.sqrt (R + 1)) := by
  classical
  have hθ : 0 < θ := lt_of_le_of_lt hB hBθ
  have hR1 : 0 < Real.sqrt (R + 1) := Real.sqrt_pos.mpr (by linarith)
  set A := Finset.univ.filter fun w : Fin m → Bool =>
    (∀ i ≤ d, slopeAt w i x ≤ B) ∧ ∃ i, d < i ∧ i ≤ m ∧ θ ≤ slopeAt w i x
  set O := Finset.univ.filter fun w : Fin m → Bool => ∃ i ≤ m, R < offsetAt w i 0
  have hsub : (Finset.univ.filter fun w : Fin m → Bool =>
        (∀ i ≤ d, slopeAt w i x ≤ B) ∧
          ∃ i ≤ m, θ ≤ slopeAt w i x ∨ R < offsetAt w i 0) ⊆ A ∪ O := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hg, i, hi, h | h⟩ := hw
    · apply Finset.mem_union_left
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hg, i, ?_, hi, h⟩
      by_contra hdi
      have := hg i (by omega)
      linarith
    · apply Finset.mem_union_right
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hi, h⟩
  have hA := guarded_late_hit_count d m hdm hx hθ hB
  have hO := offset_hit_count m hR
  have hA' : (A.card : ℝ) ≤ 2 ^ m * Real.sqrt B * rho ^ d * Real.sqrt x / θ := by
    rw [le_div_iff₀ hθ]; linarith
  have hO' : (O.card : ℝ) ≤ 9 * (m + 1) * 2 ^ m / Real.sqrt (R + 1) := by
    rw [le_div_iff₀ hR1]; linarith
  calc _ ≤ ((A ∪ O).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (A.card : ℝ) + O.card := by exact_mod_cast Finset.card_union_le A O
    _ ≤ _ := by
      rw [mul_add]
      have e1 : 2 ^ m * (Real.sqrt B * rho ^ d * Real.sqrt x / θ) =
          2 ^ m * Real.sqrt B * rho ^ d * Real.sqrt x / θ := by ring
      have e2 : 2 ^ m * (9 * (m + 1) / Real.sqrt (R + 1)) =
          9 * (m + 1) * 2 ^ m / Real.sqrt (R + 1) := by ring
      rw [e1, e2]; linarith

end CollatzConjecture.WindowExitWords
