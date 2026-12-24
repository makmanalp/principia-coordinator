import Mathlib
import Collatz.Community.Ledger.LevelSwitchCount

/-!
# Peak bound for L-level cycles and the one-sided switch corollary

Second half of findings note n-f36686c343 (Dingus204 for @mali; peak bound after @alfredrossi,
n-ac05f91f36 §2).

* `peak_bound` (B1): for an `L`-level `3x+1` cycle with `3 ^ K < 2 ^ S`,
  `2 ^ S * x i ^ K < (3 * x i + 2 ^ L) ^ K` for every `i`.
* `one_sided_switch_count` (B2): with a one-sided bound `c / K ^ μ ≤ S log 2 - K log 3` at the pair
  `(K, S)` only, and at most `Tsw` rank-order level changes,
  `K ≤ (Tsw + 1) * (⌈log_3 (2 ^ L K ^ (1 + μ) / (3 c))⌉₊ + 1)`.

Proof of B1: with `t = 2 ^ (1 / K)`, `n i = K * h i + i * S mod K` and `y i = x i / t ^ (n i)`, the
integer identity `S + n i = K * e i + n (i + 1)` gives `t ^ S * y (i + 1) = 3 * y i + t ^ (-n i)`.
At a maximum `M` of the periodic `y`, `t ^ S * M ≤ 3 * M + 1`; since `n i < K * L`,
`x i < 2 ^ L * M`, so `(t ^ S - 3) * x i < 2 ^ L`.
-/

namespace LevelPeakBound

open LevelSwitchCount

/-- The integer identity `S + n i = K * e i + n (i + 1)` with `n i = K * h i + i * S % K`. -/
theorem exponent_step {K S : ℕ} (hK0 : 0 < K) {e h : ℕ → ℕ}
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) (i : ℕ) :
    S + (K * h i + i * S % K) = K * e i + (K * h (i + 1) + (i + 1) * S % K) := by
  have h1 : K * e i + K * h (i + 1) = K * ((i + 1) * S / K - i * S / K) + K * h i := by
    rw [← mul_add, ← mul_add, he i]
  have h2 := floor_step (S := S) hK0 i
  omega

/-- Real core of the peak bound: if `3 < t ^ S` for `t = 2 ^ (1 / K)`, then
`t ^ S * x i < 3 * x i + 2 ^ L` for every `i`. -/
theorem peak_core {K S L : ℕ} (hK : 1 ≤ K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (ht : 3 < ((2 : ℝ) ^ ((K : ℝ)⁻¹)) ^ S) (i : ℕ) :
    ((2 : ℝ) ^ ((K : ℝ)⁻¹)) ^ S * (x i : ℝ) < 3 * (x i : ℝ) + 2 ^ L := by
  have hK0 : 0 < K := by omega
  set T : ℝ := (2 : ℝ) ^ ((K : ℝ)⁻¹) with hTdef
  have hTK : T ^ K = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hT1 : 1 < T := Real.one_lt_rpow (by norm_num) (by positivity)
  have hT0 : 0 < T := by linarith
  -- exponents
  obtain ⟨n, hn⟩ : ∃ n : ℕ → ℕ, ∀ i, n i = K * h i + i * S % K := ⟨_, fun _ => rfl⟩
  have hid : ∀ i, S + n i = K * e i + n (i + 1) := fun i => by
    rw [hn, hn]; exact exponent_step hK0 he i
  have hnper : ∀ i, n (i + K) = n i := fun i => by
    rw [hn, hn, hhp, add_mul, Nat.add_mul_mod_self_left]
  have hnlt : ∀ i, n i < K * L := fun i => by
    rw [hn]
    have h1 : K * (h i + 1) ≤ K * L := Nat.mul_le_mul_left K (hh i)
    have h2 : i * S % K < K := Nat.mod_lt _ hK0
    rw [mul_add, mul_one] at h1
    omega
  -- normalized orbit
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, ∀ i, y i = (x i : ℝ) / T ^ (n i) := ⟨_, fun _ => rfl⟩
  have hxpos : ∀ i, (0 : ℝ) < x i := fun i => by
    have : 0 < x i := by have := hodd i; omega
    exact_mod_cast this
  have hypos : ∀ i, 0 < y i := fun i => by rw [hy]; exact div_pos (hxpos i) (by positivity)
  have hyper : Function.Periodic y K := fun i => by rw [hy, hy, hx, hnper]
  have hystep : ∀ i, T ^ S * y (i + 1) = 3 * y i + 1 / T ^ (n i) := fun i => by
    have ha : 0 < T ^ (n i) := by positivity
    have hb : 0 < T ^ (n (i + 1)) := by positivity
    have hTa : T ^ S * T ^ (n i) = 2 ^ (e i) * T ^ (n (i + 1)) := by
      rw [← pow_add, hid, pow_add, pow_mul, hTK]
    have hsR : (2 : ℝ) ^ (e i) * x (i + 1) = 3 * x i + 1 := by exact_mod_cast hstep i
    rw [hy, hy, show 3 * ((x i : ℝ) / T ^ (n i)) + 1 / T ^ (n i) = (3 * x i + 1) / T ^ (n i) by
      ring, mul_div_assoc', div_eq_div_iff hb.ne' ha.ne']
    linear_combination (x (i + 1) : ℝ) * hTa + T ^ (n (i + 1)) * hsR
  -- maximum over one period
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range K) y
    ⟨0, Finset.mem_range.mpr hK0⟩
  have hle : ∀ i, y i ≤ y m := fun i => by
    rw [← hyper.map_mod_nat i]
    exact hmax _ (Finset.mem_range.mpr (Nat.mod_lt _ hK0))
  have hM : T ^ S * y m ≤ 3 * y m + 1 := by
    have h1 := hystep (m + K - 1)
    rw [show m + K - 1 + 1 = m + K by omega, hyper m] at h1
    have h2 : 1 / T ^ (n (m + K - 1)) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ hT1.le) (by positivity)
    have h3 := hle (m + K - 1)
    linarith
  -- peak
  have hxlt : (x i : ℝ) < 2 ^ L * y m := by
    have h1 : T ^ (n i) < 2 ^ L := by
      rw [← hTK, ← pow_mul]; exact pow_lt_pow_right₀ hT1 (hnlt i)
    have h2 : (x i : ℝ) = y i * T ^ (n i) := by
      rw [hy]; field_simp
    rw [h2]
    calc y i * T ^ (n i) < y i * 2 ^ L := mul_lt_mul_of_pos_left h1 (hypos i)
      _ ≤ y m * 2 ^ L := mul_le_mul_of_nonneg_right (hle i) (by positivity)
      _ = 2 ^ L * y m := mul_comm _ _
  have hpos3 : 0 < T ^ S - 3 := by linarith
  have h1 : (T ^ S - 3) * x i < (T ^ S - 3) * (2 ^ L * y m) := mul_lt_mul_of_pos_left hxlt hpos3
  have h2 : (T ^ S - 3) * (2 ^ L * y m) ≤ 2 ^ L := by
    have h2L : (0 : ℝ) < 2 ^ L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hM h2L.le]
  linarith

/-- **Peak bound** (B1). -/
theorem peak_bound {K S L : ℕ} (hK : 1 ≤ K) (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hpos : 3 ^ K < 2 ^ S) : ∀ i, 2 ^ S * (x i) ^ K < (3 * x i + 2 ^ L) ^ K := by
  intro i
  set T : ℝ := (2 : ℝ) ^ ((K : ℝ)⁻¹) with hTdef
  have hTK : T ^ K = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hT0 : 0 < T := by positivity
  have hpowS : (T ^ S) ^ K = 2 ^ S := by rw [← pow_mul, mul_comm, pow_mul, hTK]
  have ht : 3 < T ^ S := by
    by_contra hcon
    push Not at hcon
    have h1 : (T ^ S) ^ K ≤ 3 ^ K := pow_le_pow_left₀ (by positivity) hcon K
    rw [hpowS] at h1
    have h2 : ((3 ^ K : ℕ) : ℝ) < ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast hpos
    push_cast at h2
    linarith
  have hc := peak_core hK hx hodd hstep hh hhp he ht i
  have hR : (2 : ℝ) ^ S * (x i : ℝ) ^ K < (3 * (x i : ℝ) + 2 ^ L) ^ K := by
    have h1 := pow_lt_pow_left₀ hc (by positivity) (by omega : K ≠ 0)
    rwa [mul_pow, hpowS] at h1
  exact_mod_cast hR

/-- **One-sided switch count** (B2): an `L`-level cycle at a pair `(K, S)` with a one-sided bound
`c / K ^ μ ≤ S log 2 - K log 3` and at most `Tsw` rank-order level changes has
`K ≤ (Tsw + 1) * (⌈log_3 (2 ^ L K ^ (1 + μ) / (3 c))⌉₊ + 1)`. -/
theorem one_sided_switch_count {K S L Tsw : ℕ} (hK : 2 ≤ K) (hcop : Nat.Coprime S K)
    {x e h : ℕ → ℕ} (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hLam : c / (K : ℝ) ^ μ ≤ S * Real.log 2 - K * Real.log 3)
    (hsw : ((Finset.range K).filter (fun b => b + 1 < K ∧
      h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw) :
    (K : ℝ) ≤ ((Tsw : ℝ) + 1) *
      ((⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + μ) / (3 * c))⌉₊ : ℝ) + 1) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  set T : ℝ := (2 : ℝ) ^ ((K : ℝ)⁻¹) with hTdef
  set P : ℝ := (K : ℝ) ^ (1 + μ) with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hKR _
  have hPK : P = K * (K : ℝ) ^ μ := by
    rw [hPdef, Real.rpow_add hKR, Real.rpow_one]
  have hKμ : 0 < (K : ℝ) ^ μ := Real.rpow_pos_of_pos hKR _
  -- t ^ S - 3 ≥ 3 c / K ^ (1 + μ)
  have hTS : T ^ S = 3 * Real.exp ((S * Real.log 2 - K * Real.log 3) / K) := by
    rw [hTdef, Real.rpow_def_of_pos (by norm_num), ← Real.exp_nat_mul,
      show (S : ℝ) * (Real.log 2 * (K : ℝ)⁻¹) =
        Real.log 3 + (S * Real.log 2 - K * Real.log 3) / K by field_simp; ring,
      Real.exp_add, Real.exp_log (by norm_num)]
  have hβ : 3 * c / P ≤ T ^ S - 3 := by
    have h1 := Real.add_one_le_exp ((S * Real.log 2 - K * Real.log 3) / K)
    have h2 : c / (K : ℝ) ^ μ / K ≤ (S * Real.log 2 - K * Real.log 3) / K :=
      div_le_div_of_nonneg_right hLam hKR.le
    have h3 : 3 * c / P = 3 * (c / (K : ℝ) ^ μ / K) := by
      rw [hPK]; field_simp
    rw [h3, hTS]
    nlinarith
  have hβpos : 0 < 3 * c / P := by positivity
  have ht : 3 < T ^ S := by linarith
  set X : ℝ := 2 ^ L * P / (3 * c) with hXdef
  set l : ℕ := ⌈Real.logb 3 X⌉₊ with hldef
  have hXpos : 0 < X := by positivity
  have hl : ∀ i, x i < 3 ^ l := by
    intro i
    have hcore := peak_core (by omega) hx hodd hstep hh hhp he ht i
    have h1 : (x i : ℝ) * (3 * c / P) < 2 ^ L := by
      have := mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg (x i) : (0 : ℝ) ≤ x i)
      nlinarith
    have h2 : (x i : ℝ) < X := by
      rw [← mul_div_assoc, div_lt_iff₀ hP] at h1
      rw [hXdef, lt_div_iff₀ (by positivity)]
      linarith
    have h3 : X ≤ (3 : ℝ) ^ l := by
      calc X = (3 : ℝ) ^ (Real.logb 3 X) := (Real.rpow_logb (by norm_num) (by norm_num) hXpos).symm
        _ ≤ (3 : ℝ) ^ (l : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (3 : ℝ) ^ l := Real.rpow_natCast _ _
    have h4 : (x i : ℝ) < ((3 ^ l : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4
  have hcount := level_switch_count hK hcop hx hinj hstep hh hhp he hsw hl
  have : ((K : ℕ) : ℝ) ≤ (((Tsw + 1) * (l + 1) : ℕ) : ℝ) := by exact_mod_cast hcount
  push_cast at this
  exact this

end LevelPeakBound
