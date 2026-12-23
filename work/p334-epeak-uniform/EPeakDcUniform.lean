import Collatz.Community.Ledger.EPeakDcThresholdsExt2

/- [lean-e] E_peak dc threshold for all m at once (part m-4cba531a09e2).
`epeakE s m < (1 + (8/3)*(2/3)^m)/16` whenever `11 <= m` and
`14 * 3^m <= (3/2)^s`, replacing the per-m rows EPeakDcThresholdsExt*
(rows by @tcejvan19 and @jackrichardson; [lean-e] route files).  For `m >= 16`: with
`x = (2/3)^s`, `14*3^m*x <= 1`, `(2/3)^s*(3/4)^s = (1/2)^s`, and
`2^11 <= 3^7` gives `2^m*(3/4)^s <= 43/1000`; also `s >= 50`.
For `11 <= m <= 15`: exact values at the least `s` plus
`epeakE_antitone`.  The identification of dc with the actual E_peak
objects and the B - B0 / P bounds are still hypotheses of the route,
NOT established here.  Collatz not proved. -/

namespace CollatzConjecture.EPeakDcUniform

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE dc_neg_of_threshold)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone)

/-- From `14 * 3^m <= (3/2)^s` and `(3/2)^s0' < 14 * 3^m` get `s0' < s`. -/
theorem lt_of_thr {s m s0 : ℕ} (h : (14 : ℝ) * 3 ^ m ≤ (3 / 2 : ℝ) ^ s)
    (h0 : (3 / 2 : ℝ) ^ s0 < 14 * 3 ^ m) : s0 < s := by
  by_contra hlt
  have h1 : (3 / 2 : ℝ) ^ s ≤ (3 / 2) ^ s0 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- `2^m * (3/4)^s <= 43/1000` when `14 * 3^m <= (3/2)^s` and `s >= 50`. -/
theorem two_pow_mul_le {s m : ℕ} (hs : 50 ≤ s)
    (h : (14 : ℝ) * 3 ^ m ≤ (3 / 2 : ℝ) ^ s) :
    (2 : ℝ) ^ m * (3 / 4) ^ s ≤ 43 / 1000 := by
  have ha0 : (0 : ℝ) ≤ 2 ^ m * (3 / 4) ^ s := by positivity
  have hb : (3 : ℝ) ^ m ≤ (3 / 2) ^ s / 14 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have h1 : ((2 : ℝ) ^ m) ^ 11 ≤ ((3 : ℝ) ^ m) ^ 7 := by
    rw [← pow_mul, ← pow_mul, mul_comm m 11, mul_comm m 7, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h2 : ((3 : ℝ) ^ m) ^ 7 ≤ ((3 / 2) ^ s / 14) ^ 7 :=
    pow_le_pow_left₀ (by positivity) hb 7
  have hρ : ((3 / 2 : ℝ) ^ s) ^ 7 * ((3 / 4 : ℝ) ^ s) ^ 11
      = ((3 / 2 : ℝ) ^ 7 * (3 / 4) ^ 11) ^ s := by
    rw [← pow_mul, ← pow_mul, mul_comm s 7, mul_comm s 11, pow_mul, pow_mul,
      ← mul_pow]
  have h3 : ((3 / 2 : ℝ) ^ 7 * (3 / 4) ^ 11) ^ s
      ≤ ((3 / 2 : ℝ) ^ 7 * (3 / 4) ^ 11) ^ 50 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have h4 : ((2 : ℝ) ^ m * (3 / 4) ^ s) ^ 11 ≤ (43 / 1000 : ℝ) ^ 11 := by
    have hw : (0 : ℝ) ≤ ((3 / 4 : ℝ) ^ s) ^ 11 := by positivity
    calc ((2 : ℝ) ^ m * (3 / 4) ^ s) ^ 11
        = ((2 : ℝ) ^ m) ^ 11 * ((3 / 4 : ℝ) ^ s) ^ 11 := by rw [mul_pow]
      _ ≤ ((3 / 2) ^ s / 14) ^ 7 * ((3 / 4 : ℝ) ^ s) ^ 11 :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hw
      _ = (((3 / 2 : ℝ) ^ s) ^ 7 * ((3 / 4 : ℝ) ^ s) ^ 11) / 14 ^ 7 := by
          rw [div_pow]; ring
      _ = ((3 / 2 : ℝ) ^ 7 * (3 / 4) ^ 11) ^ s / 14 ^ 7 := by rw [hρ]
      _ ≤ ((3 / 2 : ℝ) ^ 7 * (3 / 4) ^ 11) ^ 50 / 14 ^ 7 :=
          div_le_div_of_nonneg_right h3 (by norm_num)
      _ ≤ (43 / 1000 : ℝ) ^ 11 := by norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4

/-- The general case `m >= 16`. -/
theorem epeakE_lt_of_ge16 {s m : ℕ} (hm : 16 ≤ m)
    (h : (14 : ℝ) * 3 ^ m ≤ (3 / 2 : ℝ) ^ s) :
    epeakE s m < (1 + (8 / 3) * (2 / 3) ^ m) / 16 := by
  have h3m : (14 : ℝ) * 3 ^ 16 ≤ 14 * 3 ^ m := by
    have : (3 : ℝ) ^ 16 ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  have hs : 50 ≤ s := lt_of_thr (s0 := 49) h (by norm_num; linarith)
  have hx0 : (0 : ℝ) ≤ (2 / 3) ^ s := by positivity
  have hb0 : (0 : ℝ) ≤ 3 ^ m := by positivity
  have hp0 : (0 : ℝ) ≤ (2 / 3) ^ m := by positivity
  have hx : (3 / 2 : ℝ) ^ s * (2 / 3) ^ s = 1 := by
    rw [← mul_pow]; norm_num
  have hbx : (3 : ℝ) ^ m * (2 / 3) ^ s ≤ 1 / 14 := by
    have := mul_le_mul_of_nonneg_right h hx0
    rw [hx] at this; linarith
  have hbx0 : (0 : ℝ) ≤ 3 ^ m * (2 / 3) ^ s := by positivity
  have hp : (2 / 3 : ℝ) ^ m ≤ (2 / 3) ^ 16 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hq : (108 / 125 : ℝ) ^ s ≤ (108 / 125) ^ 50 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have haw := two_pow_mul_le hs h
  have ha : (2 : ℝ) ^ m = (2 / 3) ^ m * 3 ^ m := by
    rw [← mul_pow]; norm_num
  have hhalf : (2 : ℝ) ^ (m - 1) = 2 ^ m / 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hT3 : (2 : ℝ) ^ (m - 1) * 3 ^ (m + 1) / 2 ^ (s + 2)
      = 3 / 8 * ((2 ^ m * (3 / 4) ^ s) * (3 ^ m * (2 / 3) ^ s)) := by
    have e : (3 / 4 : ℝ) ^ s * (2 / 3) ^ s = 1 / 2 ^ s := by
      rw [← mul_pow, one_div, ← inv_pow]; norm_num
    rw [hhalf, pow_succ, pow_add]
    have h2s : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero _ (by norm_num)
    calc (2 : ℝ) ^ m / 2 * (3 ^ m * 3) / (2 ^ s * 2 ^ 2)
        = 3 / 8 * (2 ^ m * 3 ^ m * (1 / 2 ^ s)) := by
          field_simp; ring
      _ = 3 / 8 * ((2 ^ m * (3 / 4) ^ s) * (3 ^ m * (2 / 3) ^ s)) := by
          rw [← e]; ring
  have hE : epeakE s m
      = 695 / 416 * (108 / 125) ^ s
        + 189 / 40 * ((2 / 3) ^ m * (3 ^ m * (2 / 3) ^ s))
        + 5 / 6 * (3 ^ m * (2 / 3) ^ s)
        + 3 / 8 * ((2 ^ m * (3 / 4) ^ s) * (3 ^ m * (2 / 3) ^ s)) := by
    rw [epeakE, hT3, hhalf, ha]; ring
  have i1 : (2 / 3 : ℝ) ^ m * (3 ^ m * (2 / 3) ^ s) ≤ (2 / 3) ^ m * (1 / 14) :=
    mul_le_mul_of_nonneg_left hbx hp0
  have i2 : ((2 : ℝ) ^ m * (3 / 4) ^ s) * (3 ^ m * (2 / 3) ^ s)
      ≤ 43 / 1000 * (1 / 14) :=
    mul_le_mul haw hbx hbx0 (by norm_num)
  have c1 : (108 / 125 : ℝ) ^ 50 < 1 / 1000 := by norm_num
  have c2 : (2 / 3 : ℝ) ^ 16 < 2 / 1000 := by norm_num
  rw [hE]
  nlinarith [i1, i2, hq, hp, c1, c2, hbx]

/-- **Uniform threshold.** For every `m >= 11` and every `s` with
`14 * 3^m <= (3/2)^s`, `epeakE s m < (1 + (8/3)*(2/3)^m)/16`. -/
theorem epeakE_lt_uniform {s m : ℕ} (hm : 11 ≤ m)
    (h : (14 : ℝ) * 3 ^ m ≤ (3 / 2 : ℝ) ^ s) :
    epeakE s m < (1 + (8 / 3) * (2 / 3) ^ m) / 16 := by
  rcases le_or_gt 16 m with h16 | h16
  · exact epeakE_lt_of_ge16 h16 h
  · interval_cases m
    · have hs : 37 ≤ s := lt_of_thr (s0 := 36) h (by norm_num)
      exact lt_of_le_of_lt (epeakE_antitone hs) (by rw [epeakE]; norm_num)
    · have hs : 40 ≤ s := lt_of_thr (s0 := 39) h (by norm_num)
      exact lt_of_le_of_lt (epeakE_antitone hs) (by rw [epeakE]; norm_num)
    · have hs : 42 ≤ s := lt_of_thr (s0 := 41) h (by norm_num)
      exact lt_of_le_of_lt (epeakE_antitone hs) (by rw [epeakE]; norm_num)
    · have hs : 45 ≤ s := lt_of_thr (s0 := 44) h (by norm_num)
      exact lt_of_le_of_lt (epeakE_antitone hs) (by rw [epeakE]; norm_num)
    · have hs : 48 ≤ s := lt_of_thr (s0 := 47) h (by norm_num)
      exact lt_of_le_of_lt (epeakE_antitone hs) (by rw [epeakE]; norm_num)

/-- Consumer: the hypotheses of `EPeakDcThresholdsExt2.dc_neg_of_ge`, with
`11 <= m` and `14 * 3^m <= (3/2)^s` in place of the numeric threshold. -/
theorem dc_neg_uniform {s m delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ m)) / 16 + G / (64 * 3 ^ m))
        + epeakE s m)
    (hm : 11 ≤ m) (h : (14 : ℝ) * 3 ^ m ≤ (3 / 2 : ℝ) ^ s) :
    dc < 0 :=
  dc_neg_of_threshold hG1 hupper (epeakE_lt_uniform hm h)

end CollatzConjecture.EPeakDcUniform
