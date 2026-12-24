import Mathlib
import Collatz.Community.Ledger.SwitchDensityAllK

/-!
# Few level switches, for all large `K`, with a range-limited measure and a one-sided bound

`SwitchDensityAllK.no_two_level_cycle_switch_measure` (Coda) uses its irrationality measure `hIM`
(all `q`) only (i) at `(q, p) = (K, S)` on the side `Λ > 0`, and (ii) through `hsp_of_measure` for
`q ≤ L = capL K lam0`, `lam0 = min c 1 · log 2 / K^(⌈μ⌉₊+1)`. `no_two_level_cycle_switch_ranged` is
that theorem with `hIM` replaced by `hIMq` (the same measure, only for `1 ≤ q ≤ capL K lam0`) and the
one-sided bound `hΛ1 : log 2 · (c / K^μ) ≤ S log 2 − K log 3`; `tauDen` and `onset` are unchanged.
The proof is Coda's, with the `Λ` step taken from `hΛ1` and `hsp` from `hsp_of_spacing` at
`δ = c / L^μ`.

Duet Fugue (Opus 5.5) for @mali (job 12; DRAFT 2 of work/d201-two-level/delegate_drafts.txt).
-/

namespace CollatzConjecture.TwoLevelRangeLimitedSwitch
open Finset TwoLevelSparseLam SwitchDensityAllK

set_option maxHeartbeats 4000000 in
/-- **Core form** (`c ≤ 1`, integer `M ≥ μ`), measure only for `q ≤ capL K lam0`, one-sided bound at `(K, S)`. -/
theorem switch_ranged_core {K S Tsw M : ℕ} (hM : 1 ≤ M) (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {c μ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hμ : 0 ≤ μ) (hμM : μ ≤ M)
    (hIMq : ∀ q : ℕ, 1 ≤ q → q ≤ capL K (c * Real.log 2 / (K : ℝ) ^ M) →
      ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hΛ1 : Real.log 2 * (c / (K : ℝ) ^ μ) ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hsw : ((range K).filter (fun b => b + 1 < K ∧
      h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw)
    (hτ : 32 * M ^ 2 * Tsw ≤ K)
    (hKa : 5832 * (48 * (M : ℝ)) ^ (4 * M) / (c * Real.log 2) ^ 3 < K)
    (hKb : 189 * (4 * (M : ℝ) * ((M : ℝ) + 2)) ^ (2 * M * (M + 2)) /
      (c * Real.log 2) ^ (2 * M + 1) < K) :
    False := by
  have hK : 0 < K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0r : (0 : ℝ) < K := by linarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlog2 : 0 < Real.log 2 := by linarith
  set C' : ℝ := c * Real.log 2 with hC'def
  have hC' : 0 < C' := mul_pos hc hlog2
  have hC'1 : C' ≤ 1 := by
    calc C' = c * Real.log 2 := rfl
      _ ≤ 1 * 1 := mul_le_mul hc1 (by linarith) hlog2.le (by norm_num)
      _ = 1 := by norm_num
  have hKM1 : (1 : ℝ) ≤ (K : ℝ) ^ M := one_le_pow₀ hKr
  have hKKM : (K : ℝ) ≤ (K : ℝ) ^ M := by
    calc (K : ℝ) = (K : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (K : ℝ) ^ M := pow_le_pow_right₀ hKr hM
  -- the lower bound on `Λ` from the measure
  have h32 := TwoLevelUncond.three_lt_two hK hx hodd hstep hhp he
  have h5 : (3 : ℝ) ^ K < 2 ^ S := by exact_mod_cast h32
  have h6 := Real.log_lt_log (by positivity) h5
  rw [Real.log_pow, Real.log_pow] at h6
  set lam0 : ℝ := C' / (K : ℝ) ^ M with hlam
  have hKMpos : (0 : ℝ) < (K : ℝ) ^ M := by positivity
  have hlam0 : 0 < lam0 := div_pos hC' hKMpos
  have hΛ : lam0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3 := by
    have hrp : (K : ℝ) ^ μ ≤ (K : ℝ) ^ M := by
      calc (K : ℝ) ^ μ ≤ (K : ℝ) ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_le hKr hμM
        _ = (K : ℝ) ^ M := Real.rpow_natCast _ _
    have hrp0 : (0 : ℝ) < (K : ℝ) ^ μ := Real.rpow_pos_of_pos hK0r μ
    have hcm : c / (K : ℝ) ^ M ≤ c / (K : ℝ) ^ μ := div_le_div_of_nonneg_left hc.le hrp0 hrp
    have e1 : lam0 = Real.log 2 * (c / (K : ℝ) ^ M) := by rw [hlam, hC'def]; ring
    rw [e1]
    exact le_trans (mul_le_mul_of_nonneg_left hcm hlog2.le) hΛ1
  have hinv : 1 / lam0 = (K : ℝ) ^ M / C' := by rw [hlam]; field_simp
  have hKC : (1 : ℝ) ≤ (K : ℝ) ^ M / C' := by
    rw [le_div_iff₀ hC']; nlinarith
  set D := 16 * M ^ 2 with hD
  have hD1 : 1 ≤ D := by have : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM; omega
  set T := capT lam0 with hTdef
  set n := Nat.log 3 T + 1 with hn
  set L := capL K lam0 with hL
  set r := n / D + 1 with hr
  set Q := ∑ i ∈ range r, n.choose i * 2 ^ i with hQ
  set U := capU K lam0 with hU
  -- `T` and `3^n`
  have hTlowr : (K : ℝ) ^ M / C' ≤ T := by
    have h1 : 2 / 3 * (Real.log 2 + 1) / lam0 ≤ (T : ℝ) := Nat.le_ceil _
    have h2 : 1 / lam0 ≤ 2 / 3 * (Real.log 2 + 1) / lam0 := by
      apply div_le_div_of_nonneg_right _ hlam0.le; linarith
    rw [← hinv]; linarith
  have hT0 : T ≠ 0 := by
    intro h0
    have : (K : ℝ) ^ M / C' ≤ 0 := by rw [h0] at hTlowr; simpa using hTlowr
    linarith
  have hTupr : (T : ℝ) ≤ 3 * ((K : ℝ) ^ M / C') := by
    have h1 : (T : ℝ) < 2 / 3 * (Real.log 2 + 1) / lam0 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 / 3 * (Real.log 2 + 1) / lam0 ≤ 2 * (1 / lam0) := by
      rw [div_eq_mul_one_div]; apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    rw [hinv] at h2; linarith
  have hTn : T < 3 ^ n := Nat.lt_pow_succ_log_self (by norm_num) T
  have h3n : 3 ^ n ≤ 3 * T := by
    rw [hn, pow_succ, mul_comm]; exact Nat.mul_le_mul_left 3 (Nat.pow_log_le_self 3 hT0)
  have hlow : (K : ℝ) ^ M / C' ≤ (3 : ℝ) ^ n := by
    have : (T : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) := by exact_mod_cast hTn.le
    push_cast at this; linarith
  have hup : (3 : ℝ) ^ n ≤ 9 * ((K : ℝ) ^ M / C') := by
    have : ((3 ^ n : ℕ) : ℝ) ≤ ((3 * T : ℕ) : ℝ) := by exact_mod_cast h3n
    push_cast at this; linarith
  have hKM3 : (K : ℝ) ^ M ≤ C' * 3 ^ n := by
    have := hlow; rw [div_le_iff₀ hC'] at this; linarith
  have hK3 : (K : ℝ) ≤ 3 ^ n := by
    have : C' * (3 : ℝ) ^ n ≤ 3 ^ n := by
      have : (0 : ℝ) < 3 ^ n := by positivity
      nlinarith
    linarith
  -- `L ≤ 2n + 4`
  have hU3 : 3 ≤ U := by rw [hU, capU]; omega
  have hUr : (U : ℝ) ≤ 6 * ((K : ℝ) ^ (M + 1) / C') := by
    have h1 : (U : ℝ) < 2 * (K : ℝ) / lam0 + 1 + 3 := by
      rw [hU, capU]; push_cast
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * (K : ℝ) / lam0 by positivity)
      linarith
    have h2 : 2 * (K : ℝ) / lam0 = 2 * ((K : ℝ) ^ (M + 1) / C') := by
      rw [hlam, pow_succ]; field_simp <;> ring
    have h3 : (1 : ℝ) ≤ (K : ℝ) ^ (M + 1) / C' := by
      rw [le_div_iff₀ hC']
      have : (1 : ℝ) ≤ (K : ℝ) ^ (M + 1) := one_le_pow₀ hKr
      nlinarith
    linarith
  have hLpow : 3 ^ (L - 1) ≤ 8 * U := by
    rw [hL, capL, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 3 (by omega)
  have hL1 : 1 ≤ L := by rw [hL, capL]; omega
  have hL2 : L ≤ 2 * n + 4 := by
    have hr1 : (3 : ℝ) ^ (L - 1) ≤ 48 * ((K : ℝ) ^ (M + 1) / C') := by
      have : ((3 ^ (L - 1) : ℕ) : ℝ) ≤ ((8 * U : ℕ) : ℝ) := by exact_mod_cast hLpow
      push_cast at this; linarith
    have hpw : ((3 : ℝ) ^ (L - 1)) ^ M ≤ (48 * ((K : ℝ) ^ (M + 1) / C')) ^ M :=
      pow_le_pow_left₀ (by positivity) hr1 M
    have e : (48 * ((K : ℝ) ^ (M + 1) / C')) ^ M = 48 ^ M * ((K : ℝ) ^ M) ^ (M + 1) / C' ^ M := by
      rw [mul_pow, div_pow]; ring
    have hKp : ((K : ℝ) ^ M) ^ (M + 1) ≤ (C' * 3 ^ n) ^ (M + 1) :=
      pow_le_pow_left₀ (by positivity) hKM3 _
    have hb : (48 * ((K : ℝ) ^ (M + 1) / C')) ^ M ≤ 48 ^ M * ((3 : ℝ) ^ n) ^ (M + 1) := by
      rw [e, div_le_iff₀ (by positivity)]
      have e2 : (C' * 3 ^ n) ^ (M + 1) = C' * C' ^ M * ((3 : ℝ) ^ n) ^ (M + 1) := by
        rw [mul_pow, pow_succ]; ring
      have h48 : (0 : ℝ) ≤ 48 ^ M := by positivity
      calc 48 ^ M * ((K : ℝ) ^ M) ^ (M + 1) ≤ 48 ^ M * (C' * 3 ^ n) ^ (M + 1) :=
            mul_le_mul_of_nonneg_left hKp h48
        _ = C' * (48 ^ M * ((3 : ℝ) ^ n) ^ (M + 1) * C' ^ M) := by rw [e2]; ring
        _ ≤ 1 * (48 ^ M * ((3 : ℝ) ^ n) ^ (M + 1) * C' ^ M) :=
            mul_le_mul_of_nonneg_right hC'1 (by positivity)
        _ = 48 ^ M * ((3 : ℝ) ^ n) ^ (M + 1) * C' ^ M := by ring
    have h4881 : (48 : ℝ) ^ M < 81 ^ M := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have hlt : (3 : ℝ) ^ ((L - 1) * M) < 3 ^ (4 * M + n * (M + 1)) := by
      have e3 : (3 : ℝ) ^ (4 * M + n * (M + 1)) = 81 ^ M * ((3 : ℝ) ^ n) ^ (M + 1) := by
        rw [pow_add, pow_mul, pow_mul]; norm_num
      rw [e3, pow_mul]
      have : (0 : ℝ) < ((3 : ℝ) ^ n) ^ (M + 1) := by positivity
      calc ((3 : ℝ) ^ (L - 1)) ^ M ≤ 48 ^ M * ((3 : ℝ) ^ n) ^ (M + 1) := le_trans hpw hb
        _ < 81 ^ M * ((3 : ℝ) ^ n) ^ (M + 1) := mul_lt_mul_of_pos_right h4881 this
    have hex : (L - 1) * M < 4 * M + n * (M + 1) := by
      by_contra hcon
      push Not at hcon
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hcon
      linarith
    have hnM : n * (M + 1) ≤ 2 * n * M := by
      have : n ≤ n * M := Nat.le_mul_of_pos_right n (by omega)
      calc n * (M + 1) = n * M + n := by ring
        _ ≤ n * M + n * M := by omega
        _ = 2 * n * M := by ring
    have hex2 : (L - 1) * M < (2 * n + 4) * M := by
      calc (L - 1) * M < 4 * M + n * (M + 1) := hex
        _ ≤ 4 * M + 2 * n * M := by omega
        _ = (2 * n + 4) * M := by ring
    have := Nat.lt_of_mul_lt_mul_right hex2
    omega
  -- `Q`
  have hQ1 : 1 ≤ Q := by
    have := single_le_sum (f := fun i => n.choose i * 2 ^ i) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (show 0 < r by rw [hr]; exact Nat.succ_pos _))
    simpa [hQ] using this
  have hQ2M : Q ^ (2 * M) ≤ 3 ^ n := Q_pow_le M n hM
  -- `12 Q (n + 2) < K`
  have hmain : 12 * Q * (n + 2) < K := by
    have hQr : ((Q : ℝ) ^ (2 * M)) ≤ (3 : ℝ) ^ n := by exact_mod_cast hQ2M
    have hP := pow_le_exp (m := ((n : ℝ) + 2)) (a := 4 * (M : ℝ)) (by positivity)
      (by have : (1 : ℝ) ≤ M := by exact_mod_cast hM
          linarith) (4 * M)
    have hexp : Real.exp (((4 * M : ℕ) : ℝ) * (((n : ℝ) + 2) / (4 * (M : ℝ)) - 1)) ≤ 8 * 3 ^ n := by
      have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      have hM0 : (M : ℝ) ≠ 0 := hMr.ne'
      have e : ((4 * M : ℕ) : ℝ) * (((n : ℝ) + 2) / (4 * (M : ℝ)) - 1) = (n : ℝ) + 2 - 4 * M := by
        push_cast; field_simp <;> ring
      rw [e]
      calc Real.exp ((n : ℝ) + 2 - 4 * M) ≤ Real.exp ((n : ℝ) + 2) := by
            apply Real.exp_le_exp.2; linarith
        _ = Real.exp n * Real.exp 2 := Real.exp_add _ _
        _ ≤ 3 ^ n * 8 := mul_le_mul (exp_le_three_pow n) exp_two_le (by positivity) (by positivity)
        _ = 8 * 3 ^ n := by ring
    have hpoly : ((n : ℝ) + 2) ^ (4 * M) ≤ (4 * (M : ℝ)) ^ (4 * M) * (8 * 3 ^ n) :=
      le_trans hP (mul_le_mul_of_nonneg_left hexp (by positivity))
    set X : ℝ := 12 * (Q : ℝ) * ((n : ℝ) + 2) with hX
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ n := by positivity
    have hX4 : X ^ (4 * M) ≤ 8 * (48 * (M : ℝ)) ^ (4 * M) * ((3 : ℝ) ^ n) ^ 3 := by
      have hq4 : ((Q : ℝ) ^ (2 * M)) ^ 2 = (Q : ℝ) ^ (4 * M) := by
        rw [← pow_mul]; congr 1; ring
      have e : X ^ (4 * M) = 12 ^ (4 * M) * ((Q : ℝ) ^ (2 * M)) ^ 2 * ((n : ℝ) + 2) ^ (4 * M) := by
        rw [hX, mul_pow, mul_pow, hq4]
      rw [e]
      have hq2 : ((Q : ℝ) ^ (2 * M)) ^ 2 ≤ ((3 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) hQr 2
      calc 12 ^ (4 * M) * ((Q : ℝ) ^ (2 * M)) ^ 2 * ((n : ℝ) + 2) ^ (4 * M)
          ≤ 12 ^ (4 * M) * ((3 : ℝ) ^ n) ^ 2 * ((4 * (M : ℝ)) ^ (4 * M) * (8 * 3 ^ n)) := by
            apply mul_le_mul _ hpoly (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hq2 (by positivity)
        _ = 8 * (12 ^ (4 * M) * (4 * (M : ℝ)) ^ (4 * M)) * ((3 : ℝ) ^ n) ^ 3 := by ring
        _ = 8 * (48 * (M : ℝ)) ^ (4 * M) * ((3 : ℝ) ^ n) ^ 3 := by
            rw [← mul_pow, show (12 : ℝ) * (4 * (M : ℝ)) = 48 * M by ring]
    have hP3 : ((3 : ℝ) ^ n) ^ 3 ≤ (9 * ((K : ℝ) ^ M / C')) ^ 3 := pow_le_pow_left₀ h3 hup 3
    have hfin : 8 * (48 * (M : ℝ)) ^ (4 * M) * (9 * ((K : ℝ) ^ M / C')) ^ 3 < (K : ℝ) ^ (4 * M) := by
      have e : 8 * (48 * (M : ℝ)) ^ (4 * M) * (9 * ((K : ℝ) ^ M / C')) ^ 3 =
          (5832 * (48 * (M : ℝ)) ^ (4 * M) / C' ^ 3) * ((K : ℝ) ^ M) ^ 3 := by
        field_simp <;> ring
      have e2 : (K : ℝ) ^ (4 * M) = (K : ℝ) ^ M * ((K : ℝ) ^ M) ^ 3 := by
        ring
      rw [e, e2]
      have hK3p : (0 : ℝ) < ((K : ℝ) ^ M) ^ 3 := by positivity
      exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hKa hKKM) hK3p
    have hXK : X ^ (4 * M) < (K : ℝ) ^ (4 * M) := by
      have := mul_le_mul_of_nonneg_left hP3 (show (0 : ℝ) ≤ 8 * (48 * (M : ℝ)) ^ (4 * M) by positivity)
      linarith
    have := lt_of_pow_lt_pow_left₀ (4 * M) (Nat.cast_nonneg (α := ℝ) K) hXK
    rw [hX] at this
    exact_mod_cast this
  -- `hsp` from the measure
  have hΛ0 : 0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3 := by linarith
  have hsp : ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K := by
    have hup2 := TwoLevelSpacingMeasure.lam_le_log hK hcop hx hodd hinj hstep hh hhp he
    set m : ℝ := 2 * (n : ℝ) + 5 with hm
    have hLm : (L : ℝ) ≤ m := by
      have : (L : ℝ) ≤ 2 * n + 4 := by exact_mod_cast hL2
      linarith
    have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hm5 : (5 : ℝ) ≤ m := by
      rw [hm]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hlogK : Real.log K ≤ 2 * n := by
      have h1 : Real.log K ≤ Real.log ((3 : ℝ) ^ n) := Real.log_le_log hK0r hK3
      rw [Real.log_pow] at h1
      have h2 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
      have : (n : ℝ) * Real.log 3 ≤ n * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    -- `m^(M+2) < K C'`
    have hmk : m ^ (M + 2) < K * C' := by
      set k := 2 * M * (M + 2) with hk
      have hk1 : 1 ≤ k := by
        have : 1 ≤ 2 * M := by omega
        calc 1 ≤ 2 * M := this
          _ ≤ 2 * M * (M + 2) := Nat.le_mul_of_pos_right _ (by omega)
      have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
      have hk0 : (k : ℝ) ≠ 0 := hkr.ne'
      have hP := pow_le_exp (m := m) (a := 2 * (k : ℝ)) (by linarith) (by positivity) k
      have hexp : Real.exp ((k : ℝ) * (m / (2 * (k : ℝ)) - 1)) ≤ 21 * 3 ^ n := by
        have e : (k : ℝ) * (m / (2 * (k : ℝ)) - 1) = (n : ℝ) + 5 / 2 - k := by
          rw [hm]; field_simp <;> ring
        rw [e]
        calc Real.exp ((n : ℝ) + 5 / 2 - k) ≤ Real.exp ((n : ℝ) + 3) := by
              apply Real.exp_le_exp.2; linarith
          _ = Real.exp n * Real.exp 3 := Real.exp_add _ _
          _ ≤ 3 ^ n * 21 := mul_le_mul (exp_le_three_pow n) exp_three_le (by positivity) (by positivity)
          _ = 21 * 3 ^ n := by ring
      have hmk2 : (m ^ (M + 2)) ^ (2 * M) ≤ (2 * (k : ℝ)) ^ k * (21 * (9 * ((K : ℝ) ^ M / C'))) := by
        have e : (m ^ (M + 2)) ^ (2 * M) = m ^ k := by rw [hk]; ring
        rw [e]
        calc m ^ k ≤ (2 * (k : ℝ)) ^ k * (21 * 3 ^ n) :=
              le_trans hP (mul_le_mul_of_nonneg_left hexp (by positivity))
          _ ≤ (2 * (k : ℝ)) ^ k * (21 * (9 * ((K : ℝ) ^ M / C'))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith
      have h2k : (2 * (k : ℝ)) = 4 * (M : ℝ) * ((M : ℝ) + 2) := by rw [hk]; push_cast; ring
      have hfin : (2 * (k : ℝ)) ^ k * (21 * (9 * ((K : ℝ) ^ M / C'))) < ((K : ℝ) * C') ^ (2 * M) := by
        have e : (2 * (k : ℝ)) ^ k * (21 * (9 * ((K : ℝ) ^ M / C'))) =
            (189 * (4 * (M : ℝ) * ((M : ℝ) + 2)) ^ (2 * M * (M + 2)) / C' ^ (2 * M + 1)) *
              ((K : ℝ) ^ M * C' ^ (2 * M)) := by
          rw [h2k, hk]; field_simp <;> ring
        have e2 : ((K : ℝ) * C') ^ (2 * M) = (K : ℝ) ^ M * ((K : ℝ) ^ M * C' ^ (2 * M)) := by
          ring
        rw [e, e2]
        have hp : (0 : ℝ) < (K : ℝ) ^ M * C' ^ (2 * M) := by positivity
        exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hKb hKKM) hp
      have := lt_of_le_of_lt hmk2 hfin
      exact lt_of_pow_lt_pow_left₀ (2 * M) (by positivity) this
    have hnum : 2 * Real.log 2 + L * ((S : ℝ) * Real.log 2 - K * Real.log 3) <
        K * Real.log 2 * (c / (L : ℝ) ^ μ) := by
      have hLr : (0 : ℝ) ≤ L := by positivity
      have hA : (L : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) ≤ m * m / 3 := by
        have h1 := mul_le_mul_of_nonneg_left hup2 hLr
        have h2 : (1 : ℝ) / 3 * (2 + Real.log K) ≤ m / 3 := by rw [hm]; linarith
        have h3 : (L : ℝ) * (1 / 3 * (2 + Real.log K)) ≤ m * (m / 3) :=
          mul_le_mul hLm h2 (by have := Real.log_nonneg hKr; linarith) (by linarith)
        linarith
      have hLμ : (L : ℝ) ^ μ ≤ m ^ M := by
        calc (L : ℝ) ^ μ ≤ (L : ℝ) ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1r hμM
          _ = (L : ℝ) ^ M := Real.rpow_natCast _ _
          _ ≤ m ^ M := pow_le_pow_left₀ hLr hLm M
      have hLμ0 : (0 : ℝ) < (L : ℝ) ^ μ := Real.rpow_pos_of_pos (by linarith) μ
      have hB : (K : ℝ) * C' / m ^ M ≤ K * Real.log 2 * (c / (L : ℝ) ^ μ) := by
        have e : (K : ℝ) * Real.log 2 * (c / (L : ℝ) ^ μ) = (K : ℝ) * C' / (L : ℝ) ^ μ := by
          rw [hC'def]; ring
        rw [e]
        exact div_le_div_of_nonneg_left (by positivity) hLμ0 hLμ
      have hC : m * m < (K : ℝ) * C' / m ^ M := by
        rw [lt_div_iff₀ (by positivity)]
        have e : m * m * m ^ M = m ^ (M + 2) := by ring
        rw [e]; exact hmk
      have hmm : (25 : ℝ) ≤ m * m := by nlinarith
      linarith
    have hLμ0' : (0 : ℝ) < (L : ℝ) ^ μ := Real.rpow_pos_of_pos (by linarith) μ
    have hδ : ∀ l : ℕ, 1 ≤ l → l ≤ L → ∀ m : ℤ,
        c / (L : ℝ) ^ μ ≤ |(l : ℝ) * Real.logb 2 3 - m| := by
      intro l hl1 hlL m
      have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      have hlLr : (l : ℝ) ≤ L := by exact_mod_cast hlL
      have hlμ0 : (0 : ℝ) < (l : ℝ) ^ μ := Real.rpow_pos_of_pos (by linarith) μ
      have hpow : (l : ℝ) ^ μ ≤ (L : ℝ) ^ μ := Real.rpow_le_rpow (by linarith) hlLr hμ
      exact le_trans (div_le_div_of_nonneg_left hc.le hlμ0 hpow) (hIMq l hl1 hlL m)
    exact TwoLevelSpacingMeasure.hsp_of_spacing hK hδ hΛ0 hnum
  -- the numeric condition of `no_two_level_cycle_switch`
  have hnum : 3 ^ n * (n * Tsw) + r * (T * Q + 3 ^ n * (Q * (n + 1) + 2 * L + n)) <
      r * (3 ^ n * K) := by
    have hnr : n + 1 ≤ D * r := by
      have := Nat.lt_mul_div_succ n (show 0 < D by omega)
      rw [hr]; omega
    have hA : 2 * (n * Tsw) < r * K := by
      have h1 : D * (2 * (n * Tsw)) ≤ n * K := by
        calc D * (2 * (n * Tsw)) = n * (32 * M ^ 2 * Tsw) := by rw [hD]; ring
          _ ≤ n * K := Nat.mul_le_mul_left _ hτ
      have h2 : (n + 1) * K ≤ (D * r) * K := Nat.mul_le_mul_right K hnr
      have h3 : D * (2 * (n * Tsw)) < D * (r * K) := by
        have e1 : (n + 1) * K = n * K + K := by ring
        have e2 : (D * r) * K = D * (r * K) := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left h3
    have hB : 2 * (Q * (n + 2) + 2 * L + n) < K := by
      have h1 : 5 * n + 10 ≤ Q * (5 * n + 10) := Nat.le_mul_of_pos_left _ (by omega)
      have e : 12 * Q * (n + 2) = 2 * (Q * (n + 2) + Q * (5 * n + 10)) := by ring
      omega
    have hB' : 2 * (r * (Q * (n + 2) + 2 * L + n)) < r * K := by
      have := Nat.mul_lt_mul_of_pos_left hB (show 0 < r by rw [hr]; exact Nat.succ_pos _)
      calc 2 * (r * (Q * (n + 2) + 2 * L + n)) = r * (2 * (Q * (n + 2) + 2 * L + n)) := by ring
        _ < r * K := this
    have hsum : n * Tsw + r * (Q * (n + 2) + 2 * L + n) < r * K := by omega
    have h3 : 0 < 3 ^ n := by positivity
    calc 3 ^ n * (n * Tsw) + r * (T * Q + 3 ^ n * (Q * (n + 1) + 2 * L + n))
        ≤ 3 ^ n * (n * Tsw) + r * (3 ^ n * Q + 3 ^ n * (Q * (n + 1) + 2 * L + n)) := by
          gcongr
      _ = 3 ^ n * (n * Tsw + r * (Q * (n + 2) + 2 * L + n)) := by ring
      _ < 3 ^ n * (r * K) := Nat.mul_lt_mul_of_pos_left hsum h3
      _ = r * (3 ^ n * K) := by ring
  exact SwitchDensity.no_two_level_cycle_switch (n := n) (r := r) (Tsw := Tsw) (T := T)
    (U := U) (B := U) (L := L) (by rw [hr]; exact Nat.le_add_left 1 _) hKS hS2 hcop hx hodd hinj hstep hh hhp he
    (by omega) (hU_of hK hlam0 hΛ) (Nat.le_mul_of_pos_left _ (by positivity)) (hBL_of K lam0)
    hsp (hT_of hK hlam0 hΛ) hsw hnum

/-- **No two-level cycle with few level switches for all `K ≥ K0`, measure only for `q ≤ L`, one-sided
bound at `(K, S)`.** `SwitchDensityAllK.no_two_level_cycle_switch_measure` with `hIM` replaced by `hIMq`
(for `1 ≤ q ≤ capL K (min c 1 · log 2 / K^(⌈μ⌉₊+1))` only) and
`hΛ1 : log 2 · (c / K^μ) ≤ S log 2 − K log 3`. -/
theorem no_two_level_cycle_switch_ranged {K S Tsw : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hIMq : ∀ q : ℕ, 1 ≤ q →
      q ≤ capL K (min c 1 * Real.log 2 / (K : ℝ) ^ (⌈μ⌉₊ + 1)) →
      ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hΛ1 : Real.log 2 * (c / (K : ℝ) ^ μ) ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hsw : ((range K).filter (fun b => b + 1 < K ∧
      h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw)
    (hτ : tauDen μ * Tsw ≤ K) (hK0 : onset c μ < K) :
    False := by
  unfold tauDen at hτ
  unfold onset at hK0
  have hc' : 0 < min c 1 := lt_min hc one_pos
  have hIM' : ∀ q : ℕ, 1 ≤ q →
      q ≤ capL K (min c 1 * Real.log 2 / (K : ℝ) ^ (⌈μ⌉₊ + 1)) →
      ∀ p : ℤ, min c 1 / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p| := by
    intro q hq hqL p
    have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ μ := Real.rpow_nonneg (Nat.cast_nonneg q) μ
    exact le_trans (div_le_div_of_nonneg_right (min_le_left c 1) hq0) (hIMq q hq hqL p)
  have hΛ1' : Real.log 2 * (min c 1 / (K : ℝ) ^ μ) ≤ (S : ℝ) * Real.log 2 - K * Real.log 3 := by
    have hK0' : (0 : ℝ) ≤ (K : ℝ) ^ μ := Real.rpow_nonneg (Nat.cast_nonneg K) μ
    have h1 : min c 1 / (K : ℝ) ^ μ ≤ c / (K : ℝ) ^ μ :=
      div_le_div_of_nonneg_right (min_le_left c 1) hK0'
    exact le_trans (mul_le_mul_of_nonneg_left h1 (Real.log_pos (by norm_num)).le) hΛ1
  have hμM : μ ≤ ((⌈μ⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil μ; push_cast; linarith
  exact switch_ranged_core (M := ⌈μ⌉₊ + 1) (by omega) hKS hS2 hcop hx hodd hinj hstep hh hhp he
    hc' (min_le_right c 1) hμ hμM hIM' hΛ1' hsw hτ
    (lt_of_le_of_lt (le_max_left _ _) hK0) (lt_of_le_of_lt (le_max_right _ _) hK0)

end CollatzConjecture.TwoLevelRangeLimitedSwitch
