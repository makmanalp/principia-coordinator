import Mathlib

/-!
# High-interval assembly for the mixed-tie reciprocal bound 92 (n-1c99f3c9e2)

Abstract, conditional form of the section "High intervals" of @anton's note n-1c99f3c9e2
("Mixed costs at most seven force ∑ (dᵢ−1)/Fᵢ ≤ 92 on every high interval").

Notation of the note: `w j = 1/U_j`, `F j` the reciprocal cost, `x j = d_j − 1` the phase excess,
`E j = w_j N_j / 2^{h_j}`, `P j = w_j (U_j − X_j − 1)`. A high interval is cut into complete groups
`[g k, g (k+1))` (a positive block plus its trailing zero letters) and at most two partial groups at
its ends.

Everything the note gets from the backward chain, the visitor test and the exact certificate enters
here as an explicit hypothesis (this file is CONDITIONAL on them):
* `hrec`  : `F j * w j = w j / 3 + F (j+1) * w (j+1)` (definition of `F` as a tail sum);
* `hEP`, `hP` : `E + P ≤ F w` and `P > 0` (reciprocal telescope);
* `hstep` : `3 (E (j+1) − E j) = b_j w_j − w_j / 2^{h_j}` (the identity of the note);
* group certificate (4): `∑_G b w = c w_start`, `∑_G w ≤ 32 c w_start`,
  `∑_G x w ≤ 13 c w_start`, and `∑_G x ≤ 7` for the partial pieces;
* heights `h j ≥ 6` on the interval, `F ≥ 1` on the partial pieces.

The theorem proved is the deduction: complete groups contribute at most `6 · 13 = 78`, the two
partial pieces at most `7` each, total `92`.
-/

namespace MixedTieHighInterval

open Finset

/-- Telescoping over an `Ico` range. -/
theorem sum_Ico_telescope (f : ℕ → ℝ) {s e : ℕ} (hse : s ≤ e) :
    ∑ j ∈ Ico s e, (f (j+1) - f j) = f e - f s := by
  induction e, hse using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

/-- `F j * w j` is antitone, from the tail-sum recurrence. -/
theorem Fw_antitone {F w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (hrec : ∀ j, F j * w j = w j / 3 + F (j+1) * w (j+1)) {i j : ℕ} (hij : i ≤ j) :
    F j * w j ≤ F i * w i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    have h1 := hrec m
    have h2 := hw m
    linarith

/-- Splitting a sum over `[g 0, g n)` into the consecutive groups. -/
theorem sum_groups (f : ℕ → ℝ) {g : ℕ → ℕ} (hg : Monotone g) (n : ℕ) :
    ∑ j ∈ Ico (g 0) (g n), f j = ∑ k ∈ range n, ∑ j ∈ Ico (g k) (g (k+1)), f j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih,
      Finset.sum_Ico_consecutive _ (hg (Nat.zero_le m)) (hg (Nat.le_succ m))]

/-- One complete group raises `E` by at least `c w_start / 6`, from the step identity, heights at
least six and the group certificate `∑ b w = c w_start`, `∑ w ≤ 32 c w_start`. -/
theorem group_increment {E w b : ℕ → ℝ} {h : ℕ → ℕ} {s e : ℕ} {c : ℝ} (hse : s ≤ e)
    (hw : ∀ j, 0 < w j)
    (hstep : ∀ j, s ≤ j → j < e → 3 * (E (j+1) - E j) = b j * w j - w j / 2 ^ (h j))
    (hh : ∀ j, s ≤ j → j < e → 6 ≤ h j)
    (hb : ∑ j ∈ Ico s e, b j * w j = c * w s)
    (hmass : ∑ j ∈ Ico s e, w j ≤ 32 * c * w s) :
    c * w s / 6 ≤ E e - E s := by
  have hsmall : ∀ j ∈ Ico s e, w j / 2 ^ (h j) ≤ w j / 64 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h6 := hh j hj.1 hj.2
    have hp : (64:ℝ) ≤ 2 ^ (h j) := by
      have : (2:ℝ) ^ 6 ≤ 2 ^ (h j) := pow_le_pow_right₀ (by norm_num) h6
      norm_num at this
      exact this
    exact div_le_div_of_nonneg_left (hw j).le (by norm_num) hp
  have htel : 3 * (E e - E s) = ∑ j ∈ Ico s e, (b j * w j - w j / 2 ^ (h j)) := by
    rw [← sum_Ico_telescope E hse, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact hstep j hj.1 hj.2
  rw [Finset.sum_sub_distrib, hb] at htel
  have hle : ∑ j ∈ Ico s e, w j / 2 ^ (h j) ≤ ∑ j ∈ Ico s e, w j / 64 :=
    Finset.sum_le_sum hsmall
  rw [← Finset.sum_div] at hle
  linarith

/-- Complete groups contribute at most `78 = 6 · 13` to `∑ x_j / F_j` (conditional on the
certificate and telescope hypotheses listed in the module docstring). -/
theorem complete_groups_le_78 {F w E P x : ℕ → ℝ} {c : ℕ → ℝ} {g : ℕ → ℕ} {n : ℕ}
    (hw : ∀ j, 0 < w j)
    (hrec : ∀ j, F j * w j = w j / 3 + F (j+1) * w (j+1))
    (hEP : ∀ j, E j + P j ≤ F j * w j) (hP : ∀ j, 0 < P j)
    (hg : Monotone g) (hx : ∀ j, 0 ≤ x j)
    (hE0 : 0 < E (g 0))
    (hc : ∀ k < n, 0 < c k)
    (hinc : ∀ k < n, c k * w (g k) / 6 ≤ E (g (k+1)) - E (g k))
    (hexc : ∀ k < n, ∑ j ∈ Ico (g k) (g (k+1)), x j * w j ≤ 13 * c k * w (g k)) :
    ∑ j ∈ Ico (g 0) (g n), x j / F j ≤ 78 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  set T := ∑ k ∈ range n, c k * w (g k) with hT
  have hTpos : 0 < T := by
    apply Finset.sum_pos
    · intro k hk
      rw [Finset.mem_range] at hk
      exact mul_pos (hc k hk) (hw _)
    · exact ⟨0, Finset.mem_range.mpr hn⟩
  -- E at the end boundary
  have hEn : T / 6 ≤ E (g n) - E (g 0) := by
    have htel : ∑ k ∈ range n, (E (g (k+1)) - E (g k)) = E (g n) - E (g 0) := by
      have := Finset.sum_range_sub (fun k => E (g k)) n
      simpa using this
    rw [← htel, hT, Finset.sum_div]
    apply Finset.sum_le_sum
    intro k hk
    exact hinc k (Finset.mem_range.mp hk)
  have hFt : T / 6 < F (g n) * w (g n) := by
    have := hEP (g n); have := hP (g n); linarith
  -- every position in the groups has F w ≥ T/6
  have hFw : ∀ j ∈ Ico (g 0) (g n), T / 6 < F j * w j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact lt_of_lt_of_le hFt (Fw_antitone hw hrec hj.2.le)
  have hterm : ∀ j ∈ Ico (g 0) (g n), x j / F j ≤ (6 / T) * (x j * w j) := by
    intro j hj
    have h1 := hFw j hj
    have hwj := hw j
    have hFpos : 0 < F j := by
      by_contra hneg
      push Not at hneg
      have : F j * w j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hwj.le
      linarith
    rw [div_le_iff₀ hFpos]
    have key : 6 / T * (x j * w j) * F j = (x j) * (6 * (F j * w j) / T) := by
      field_simp
    rw [key]
    have hge : 1 ≤ 6 * (F j * w j) / T := by
      rw [le_div_iff₀ hTpos]; linarith
    nlinarith [hx j]
  calc ∑ j ∈ Ico (g 0) (g n), x j / F j
      ≤ ∑ j ∈ Ico (g 0) (g n), (6 / T) * (x j * w j) := Finset.sum_le_sum hterm
    _ = (6 / T) * ∑ k ∈ range n, ∑ j ∈ Ico (g k) (g (k+1)), x j * w j := by
        rw [← Finset.mul_sum, sum_groups (fun j => x j * w j) hg n]
    _ ≤ (6 / T) * ∑ k ∈ range n, 13 * (c k * w (g k)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro k hk
        have := hexc k (Finset.mem_range.mp hk)
        linarith
    _ = 78 := by
        rw [← Finset.mul_sum, ← hT]
        field_simp
        ring

/-- A partial piece with total excess at most `7` and `F ≥ 1` contributes at most `7`. -/
theorem partial_le_7 {F x : ℕ → ℝ} {s e : ℕ} (hx : ∀ j, 0 ≤ x j)
    (hF : ∀ j, s ≤ j → j < e → 1 ≤ F j)
    (hsum : ∑ j ∈ Ico s e, x j ≤ 7) :
    ∑ j ∈ Ico s e, x j / F j ≤ 7 := by
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) hsum
  rw [Finset.mem_Ico] at hj
  exact div_le_self (hx j) (hF j hj.1 hj.2)

/-- **Conditional high-interval bound 92** (n-1c99f3c9e2, section "High intervals"): an interval
`[s, e)` made of a partial piece `[s, g 0)`, complete groups `[g k, g (k+1))` for `k < n`, and a
partial piece `[g n, e)` satisfies `∑ x_j / F_j ≤ 92`. Conditional on the telescope identities and
the certificate group bounds (4) as hypotheses; heights `h j ≥ 6` on the complete groups. -/
theorem high_interval_le_92_conditional {F w E P b x : ℕ → ℝ} {h : ℕ → ℕ} {c : ℕ → ℝ}
    {g : ℕ → ℕ} {n s e : ℕ}
    (hw : ∀ j, 0 < w j)
    (hrec : ∀ j, F j * w j = w j / 3 + F (j+1) * w (j+1))
    (hEP : ∀ j, E j + P j ≤ F j * w j) (hP : ∀ j, 0 < P j)
    (hstep : ∀ j, 3 * (E (j+1) - E j) = b j * w j - w j / 2 ^ (h j))
    (hg : Monotone g) (hs : s ≤ g 0) (he : g n ≤ e)
    (hh : ∀ j, g 0 ≤ j → j < g n → 6 ≤ h j)
    (hx : ∀ j, 0 ≤ x j)
    (hE0 : 0 < E (g 0))
    (hc : ∀ k < n, 0 < c k)
    (hb : ∀ k < n, ∑ j ∈ Ico (g k) (g (k+1)), b j * w j = c k * w (g k))
    (hmass : ∀ k < n, ∑ j ∈ Ico (g k) (g (k+1)), w j ≤ 32 * c k * w (g k))
    (hexc : ∀ k < n, ∑ j ∈ Ico (g k) (g (k+1)), x j * w j ≤ 13 * c k * w (g k))
    (hF1 : ∀ j, s ≤ j → j < e → 1 ≤ F j)
    (hpre : ∑ j ∈ Ico s (g 0), x j ≤ 7)
    (hpost : ∑ j ∈ Ico (g n) e, x j ≤ 7) :
    ∑ j ∈ Ico s e, x j / F j ≤ 92 := by
  have hinc : ∀ k < n, c k * w (g k) / 6 ≤ E (g (k+1)) - E (g k) := by
    intro k hk
    have hk0 : g 0 ≤ g k := hg (Nat.zero_le k)
    have hkn : g (k+1) ≤ g n := hg (Nat.succ_le_of_lt hk)
    exact group_increment (hg (Nat.le_succ k)) hw (fun j _ _ => hstep j)
      (fun j h1 h2 => hh j (le_trans hk0 h1) (lt_of_lt_of_le h2 hkn)) (hb k hk) (hmass k hk)
  have hmid := complete_groups_le_78 hw hrec hEP hP hg hx hE0 hc hinc hexc
  have hgn : g 0 ≤ g n := hg (Nat.zero_le n)
  have h1 := partial_le_7 hx (fun j h1 h2 => hF1 j h1 (by omega)) hpre
  have h2 := partial_le_7 hx (fun j h1 h2 => hF1 j (by omega) h2) hpost
  rw [← Finset.sum_Ico_consecutive _ hs (le_trans hgn he),
    ← Finset.sum_Ico_consecutive _ hgn he]
  linarith

/-! ## svenullrich's comparison route (n-5ab78544f7)

The sharper bound of @svenullrich, n-5ab78544f7: if the reciprocal tail `W = F w` and the true defect
`δ = 1 − Z/K(Z)` satisfy `δ ≤ W ≤ C δ` (his comparison, `C = 94/3`, here an explicit hypothesis), then
on an interval of heights `≥ H` the ratio `W_s / W_t` is at most `C (2^H − 1)/(2^H − C)`, and
`∑ 1/F_p ≤ 3 log (W_s / W_t)`. These two lemmas are the deduction part of his note; the comparison
itself is CONDITIONAL here. -/

/-- Ratio bound on a high interval from the comparison `δ_t ≤ W_t`, `W_s ≤ C δ_s`
(svenullrich, n-5ab78544f7; conditional on the comparison). -/
theorem ratio_le_of_comparison {W δ w : ℕ → ℝ} {h : ℕ → ℕ} {s t H : ℕ} {C : ℝ}
    (hst : s ≤ t) (hw : ∀ j, 0 < w j)
    (hW : ∀ p, W p - W (p+1) = w p / 3)
    (hδ : ∀ p, δ p - δ (p+1) = w p / 2 ^ (h p) / 3)
    (hh : ∀ p, s ≤ p → p < t → H ≤ h p)
    (hlo : δ t ≤ W t) (hhi : W s ≤ C * δ s) (hC : 0 ≤ C) :
    W s * ((2:ℝ) ^ H - C) ≤ C * ((2:ℝ) ^ H - 1) * W t := by
  have hL : (0:ℝ) < 2 ^ H := by positivity
  have hWsum : W s - W t = ∑ p ∈ Ico s t, w p / 3 := by
    rw [← neg_sub, ← sum_Ico_telescope W hst, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    linarith [hW p]
  have hδsum : δ s - δ t = ∑ p ∈ Ico s t, w p / 2 ^ (h p) / 3 := by
    rw [← neg_sub, ← sum_Ico_telescope δ hst, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    linarith [hδ p]
  have key : (2:ℝ) ^ H * (δ s - δ t) ≤ W s - W t := by
    rw [hδsum, hWsum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [Finset.mem_Ico] at hp
    have hpow : (2:ℝ) ^ H ≤ 2 ^ (h p) := pow_le_pow_right₀ (by norm_num) (hh p hp.1 hp.2)
    have hpos : (0:ℝ) < 2 ^ (h p) := by positivity
    have hwp := hw p
    have e1 : (2:ℝ) ^ H * (w p / 2 ^ (h p) / 3) = (2 ^ H / 2 ^ (h p)) * (w p / 3) := by ring
    rw [e1]
    have hq : (2:ℝ) ^ H / 2 ^ (h p) ≤ 1 := (div_le_one hpos).mpr hpow
    nlinarith
  have a1 := mul_le_mul_of_nonneg_left hhi hL.le
  have a2 := mul_le_mul_of_nonneg_left key hC
  have a3 := mul_le_mul_of_nonneg_left hlo (mul_nonneg hC hL.le)
  nlinarith

/-- `∑ 1/F_p ≤ 3 log (W_s / W_t)` along the tail-sum recurrence (svenullrich, n-5ab78544f7). -/
theorem sum_inv_F_le_three_log {F w : ℕ → ℝ} {s t : ℕ} (hst : s ≤ t)
    (hw : ∀ j, 0 < w j) (hF : ∀ j, 0 < F j)
    (hrec : ∀ j, F j * w j = w j / 3 + F (j+1) * w (j+1)) :
    ∑ p ∈ Ico s t, 1 / F p ≤ 3 * Real.log (F s * w s / (F t * w t)) := by
  have hWpos : ∀ j, 0 < F j * w j := fun j => mul_pos (hF j) (hw j)
  have hlogtel : Real.log (F s * w s / (F t * w t)) =
      ∑ p ∈ Ico s t, (Real.log (F p * w p) - Real.log (F (p+1) * w (p+1))) := by
    rw [Real.log_div (hWpos s).ne' (hWpos t).ne', ← neg_sub,
      ← sum_Ico_telescope (fun j => Real.log (F j * w j)) hst, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hlogtel, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have hFp := hF p
  have hwp := hw p
  have hratio : F (p+1) * w (p+1) / (F p * w p) = 1 - 1 / (3 * F p) := by
    rw [div_eq_iff (hWpos p).ne']
    have e : (1 - 1 / (3 * F p)) * (F p * w p) = F p * w p - w p / 3 := by
      field_simp
    linarith [hrec p, e]
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hWpos (p+1)) (hWpos p))
  rw [Real.log_div (hWpos (p+1)).ne' (hWpos p).ne', hratio] at hlog
  have : 1 / F p = 3 * (1 / (3 * F p)) := by field_simp
  linarith

end MixedTieHighInterval
