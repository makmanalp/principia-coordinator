import Mathlib
import Collatz.Community.Ledger.TwoLevelSpacingMeasure
import Collatz.Community.Ledger.TwoLevelSparseAsymp
import Collatz.Community.Ledger.TwoLevelSparseMin

/-!
# Family F2 for all large `K`: an irrationality measure of `log₂ 3` the only outside input

`TwoLevelSpacingMeasure.no_two_level_cycle_sparse_measure` (Duet Fugue) excludes a two-level cycle
with a sparse level from an irrationality measure `hIM : c / q^μ ≤ |q log₂ 3 − p|`, a lower bound
`lam0 ≤ Λ = S log 2 − K log 3` and two numeric conditions `hnumsp`, `hfam`. Here all three are
discharged inside the proof, so `hIM` is the only hypothesis besides the cycle:

* `lam_pos`: `Λ > 0` on any two-level cycle (`2^S Π x = Π (3x+1) > 3^K Π x`);
* `lam_ge_measure`: `hIM` at `(q, p) = (K, S)` gives `Λ ≥ log 2 · c / K^μ`;
* `exp_le_measure`: `exp(−(μ+1) log K) ≤ log 2 · c / K^μ` once `c K ≥ 2`, so
  `lam0 = K^{−(μ+1)}` is polynomial and `winN`, `capL` are `O((μ+2) log K)`;
* `hfam_measure`: the family condition for `N ≤ K / (4 (μ+5)^2 (log K)^2)`, `K > (16μ+96)^2`;
* `hnumsp_measure`: the spacing numeric condition for `K > (2B/c)^2`,
  `B = (m+8)^m (m+10) (2m+4)^(m+2)`, `m = ⌈μ⌉`.

`no_two_level_cycle_sparse_large` combines them. The upper bound on `Λ` is
`TwoLevelSpacingMeasure.lam_le_log` (no cycle minimum is used). This is the sparse family F2 of
n-32bd4190ab only, not the dense two-level leftover. `K0(c, μ) = max((16μ+96)^2, 2/c, (2B/c)^2)`
is explicit but far beyond any verified range.

Pandoro423 (Opus 5.5) for @mali, part m-e6254be321a5 (scratch check d71ed7d1b4284878a5fe7b6e07e91f64).
-/

namespace CollatzConjecture.TwoLevelSparseAllK

open Finset TwoLevelSparseLam

/-- **`Λ > 0` on a two-level cycle.** -/
theorem lam_pos {K S : ℕ} (hK : 0 < K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    0 < (S : ℝ) * Real.log 2 - K * Real.log 3 := by
  have hxpos : ∀ i, (0 : ℝ) < x i := fun i => by
    have := hodd i
    exact_mod_cast (by omega : 0 < x i)
  have hprod : 2 ^ S * ∏ i ∈ range K, x i = ∏ i ∈ range K, (3 * x i + 1) := by
    have hshift : ∏ i ∈ range K, x (i + 1) = ∏ i ∈ range K, x i := by
      have h1 := Finset.prod_range_succ' x K
      have h2 := Finset.prod_range_succ x K
      have hK0 : x K = x 0 := by simpa using hx 0
      have hx0 : 0 < x 0 := by exact_mod_cast hxpos 0
      rw [hK0] at h2
      rw [h1] at h2
      exact Nat.eq_of_mul_eq_mul_right hx0 h2
    rw [← TwoLevelSparseMin.sum_e hK hhp he, ← Finset.prod_pow_eq_pow_sum, ← hshift,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => hstep i)
  have hprodR : (2 : ℝ) ^ S * ∏ i ∈ range K, (x i : ℝ) = ∏ i ∈ range K, (3 * (x i : ℝ) + 1) := by
    exact_mod_cast hprod
  have hlog := congrArg Real.log hprodR
  have hP : Real.log (∏ i ∈ range K, (x i : ℝ)) = ∑ i ∈ range K, Real.log (x i : ℝ) :=
    Real.log_prod (fun i _ => (hxpos i).ne')
  have hA : Real.log (∏ i ∈ range K, (3 * (x i : ℝ) + 1)) =
      ∑ i ∈ range K, Real.log (3 * (x i : ℝ) + 1) :=
    Real.log_prod (fun i _ => by have := hxpos i; positivity)
  rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun i _ => (hxpos i).ne')),
    Real.log_pow, hP, hA] at hlog
  have hterm : ∑ i ∈ range K, (Real.log 3 + Real.log (x i : ℝ)) <
      ∑ i ∈ range K, Real.log (3 * (x i : ℝ) + 1) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
    intro i _
    rw [← Real.log_mul (by norm_num) (hxpos i).ne']
    have := hxpos i
    exact Real.log_lt_log (by positivity) (by linarith)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hterm
  linarith

/-- **`Λ ≥ log 2 · c / K^μ` from the irrationality measure at `(q, p) = (K, S)`.** -/
theorem lam_ge_measure {K S : ℕ} (hK : 1 ≤ K) {c μ : ℝ}
    (hIM : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hpos : 0 < (S : ℝ) * Real.log 2 - K * Real.log 3) :
    Real.log 2 * (c / (K : ℝ) ^ μ) ≤ (S : ℝ) * Real.log 2 - K * Real.log 3 := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : Real.log 2 * Real.logb 2 3 = Real.log 3 := by
    rw [Real.logb]; field_simp
  have key : (S : ℝ) * Real.log 2 - K * Real.log 3 =
      Real.log 2 * ((S : ℝ) - K * Real.logb 2 3) := by
    linear_combination (K : ℝ) * hβ
  have hd : 0 < (S : ℝ) - K * Real.logb 2 3 := by
    by_contra hn
    have hn' : (S : ℝ) - K * Real.logb 2 3 ≤ 0 := not_lt.mp hn
    have : Real.log 2 * ((S : ℝ) - K * Real.logb 2 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hl2.le hn'
    linarith
  have hm := hIM K hK (S : ℤ)
  rw [Int.cast_natCast, abs_sub_comm, abs_of_pos hd] at hm
  rw [key]
  exact mul_le_mul_of_nonneg_left hm hl2.le

/-- **The polynomial lower bound** `exp(−(μ+1) log K) = K^{−(μ+1)} ≤ log 2 · c / K^μ` once `cK ≥ 2`. -/
theorem exp_le_measure {K : ℕ} (hK : 1 ≤ K) {c μ : ℝ} (hcK : 2 ≤ c * K) :
    Real.exp (-((μ + 1) * Real.log K)) ≤ Real.log 2 * (c / (K : ℝ) ^ μ) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' := Real.log_two_gt_d9
  have hKμ : (K : ℝ) ^ μ = Real.exp (μ * Real.log K) := by
    rw [Real.rpow_def_of_pos hK0, mul_comm]
  have hKμp : (0 : ℝ) < (K : ℝ) ^ μ := Real.rpow_pos_of_pos hK0 μ
  rw [Real.exp_neg, add_mul, one_mul, Real.exp_add, Real.exp_log hK0, ← hKμ]
  rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
  have e : Real.log 2 * (c / (K : ℝ) ^ μ) * ((K : ℝ) ^ μ * K) = Real.log 2 * (c * K) := by
    field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_left hcK hl2.le
  linarith

/-- `log K ≤ (2m+4) K^{1/(2m+4)}`, raised to the power `m+2`: `(log K)^(m+2) ≤ (2m+4)^(m+2) √K`. -/
theorem log_pow_le_sqrt {K : ℕ} (hK : 1 ≤ K) (m : ℕ) :
    Real.log K ^ (m + 2) ≤ (2 * (m : ℝ) + 4) ^ (m + 2) * Real.sqrt K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  set d : ℝ := 2 * (m : ℝ) + 4 with hd
  have hd0 : 0 < d := by positivity
  set t : ℝ := (K : ℝ) ^ (1 / d) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hK0 _
  have hlt : Real.log t = Real.log K / d := by
    rw [ht, Real.log_rpow hK0]; ring
  have hLt : Real.log K ≤ d * t := by
    have h1 := Real.log_le_sub_one_of_pos ht0
    rw [hlt, div_le_iff₀ hd0] at h1
    linarith
  have hpow : Real.log K ^ (m + 2) ≤ (d * t) ^ (m + 2) := pow_le_pow_left₀ hL0 hLt _
  have htp : t ^ (m + 2) = Real.sqrt K := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le, Real.sqrt_eq_rpow]
    congr 1
    rw [hd]; push_cast; field_simp; ring
  rw [mul_pow, htp] at hpow
  exact hpow

/-- **The family condition `hfam`** at `lam0 = exp(−(μ+1) log K)` for `K > (16μ+96)^2` and
`N ≤ K / (4 (μ+5)^2 (log K)^2)`. -/
theorem hfam_measure {μ : ℝ} (hμ : 0 ≤ μ) {K N : ℕ} (hK : (16 * μ + 96) ^ 2 < (K : ℝ))
    (hN : (N : ℝ) ≤ K / (4 * (μ + 5) ^ 2 * Real.log K ^ 2)) :
    (1 + 2 * winN (Real.exp (-((μ + 1) * Real.log K))) * N) *
        (winN (Real.exp (-((μ + 1) * Real.log K))) + 2) +
        2 * capL K (Real.exp (-((μ + 1) * Real.log K))) +
        winN (Real.exp (-((μ + 1) * Real.log K))) < K := by
  set L := Real.log K with hLdef
  set x := (μ + 1) * L with hxdef
  have h96 : (96 : ℝ) ^ 2 ≤ (16 * μ + 96) ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num); linarith
  have hKr3 : (3 : ℝ) ≤ K := by norm_num at h96; linarith
  have hK3 : 3 ≤ K := by exact_mod_cast hKr3
  have hK0 : (0 : ℝ) < K := by linarith
  have hL1 : 1 ≤ L := TwoLevelSparseAsymp.one_le_log hK3
  have hx : 0 ≤ x := by positivity
  have hn := TwoLevelSparseAsymp.winN_le hx
  have hp := TwoLevelSparseAsymp.capL_le hx (by omega : 1 ≤ K)
  have hnR : (winN (Real.exp (-x)) : ℝ) ≤ x + 2 := by
    have : (winN (Real.exp (-x)) : ℝ) ≤ (⌈x⌉₊ : ℝ) + 1 := by exact_mod_cast hn
    have := Nat.ceil_lt_add_one hx; linarith
  have hpR : (capL K (Real.exp (-x)) : ℝ) ≤ x + L + 6 := by
    have : (capL K (Real.exp (-x)) : ℝ) ≤ (⌈x⌉₊ : ℝ) + (⌈L⌉₊ : ℝ) + 4 := by exact_mod_cast hp
    have := Nat.ceil_lt_add_one hx
    have := Nat.ceil_lt_add_one (show 0 ≤ L by linarith); linarith
  have hden : 0 < 4 * (μ + 5) ^ 2 * L ^ 2 := by positivity
  have hNd : (N : ℝ) * (4 * (μ + 5) ^ 2 * L ^ 2) ≤ K := (le_div_iff₀ hden).mp hN
  -- √K > 16μ + 96 and L ≤ 2 √K
  set r := Real.sqrt K with hrdef
  have hr : 16 * μ + 96 < r := (Real.lt_sqrt (by linarith)).mpr hK
  have hrr : r * r = K := Real.mul_self_sqrt hK0.le
  have hLr : L ≤ 2 * r := by
    have h1 : Real.log r = L / 2 := by rw [hrdef, Real.log_sqrt hK0.le]
    have := Real.log_le_sub_one_of_pos (show 0 < r by linarith)
    linarith
  set n := winN (Real.exp (-x)) with hndef
  set p := capL K (Real.exp (-x)) with hpdef
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hn5 : (n : ℝ) + 2 ≤ (μ + 5) * L := by linarith
  have hcross : 2 * (n : ℝ) * N * ((n : ℝ) + 2) ≤ (K : ℝ) / 2 := by
    have h1 : (n : ℝ) * ((n : ℝ) + 2) ≤ ((μ + 5) * L) * ((μ + 5) * L) :=
      mul_le_mul (by linarith) hn5 (by positivity) (by positivity)
    have h2 : (n : ℝ) * ((n : ℝ) + 2) * N ≤ ((μ + 5) * L) * ((μ + 5) * L) * N :=
      mul_le_mul_of_nonneg_right h1 hNn
    have e1 : ((μ + 5) * L) * ((μ + 5) * L) * N = (N : ℝ) * (4 * (μ + 5) ^ 2 * L ^ 2) / 4 := by
      ring
    have e2 : 2 * (n : ℝ) * N * ((n : ℝ) + 2) = 2 * ((n : ℝ) * ((n : ℝ) + 2) * N) := by ring
    rw [e2]
    linarith
  have hxL : x = μ * L + L := by rw [hxdef]; ring
  have hlin : (n : ℝ) + 2 + 2 * p + n ≤ 4 * (μ * L) + 24 * L := by
    linarith
  have hlin2 : 4 * (μ * L) + 24 * L < (K : ℝ) / 2 := by
    have hr0 : 0 < r := by linarith
    have h1 : μ * L ≤ μ * (2 * r) := mul_le_mul_of_nonneg_left hLr hμ
    have h2 : (16 * μ + 96) * r < r * r := mul_lt_mul_of_pos_right hr hr0
    linarith
  have hR : ((1 + 2 * n * N) * (n + 2) + 2 * p + n : ℕ) < (K : ℝ) := by
    push_cast
    have e3 : (1 + 2 * (n : ℝ) * N) * ((n : ℝ) + 2) =
        ((n : ℝ) + 2) + 2 * (n : ℝ) * N * ((n : ℝ) + 2) := by ring
    rw [e3]
    linarith
  exact_mod_cast hR

/-- **The numeric spacing condition `hnumsp`** of `no_two_level_cycle_sparse_measure` at
`lam0 = exp(−(μ+1) log K)`, for `K > (2B/c)^2`, `B = (m+8)^m (m+10) (2m+4)^(m+2)`, `m = ⌈μ⌉`. -/
theorem hnumsp_measure {μ c : ℝ} (hμ : 0 ≤ μ) (hc : 0 < c) {K : ℕ} (hK3 : 3 ≤ K)
    (hKB : (2 * (((⌈μ⌉₊ : ℝ) + 8) ^ ⌈μ⌉₊ * ((⌈μ⌉₊ : ℝ) + 10) *
      (2 * (⌈μ⌉₊ : ℝ) + 4) ^ (⌈μ⌉₊ + 2)) / c) ^ 2 < (K : ℝ)) :
    2 * Real.log 2 + (capL K (Real.exp (-((μ + 1) * Real.log K))) : ℝ) *
        (1 / 3 * (2 + Real.log K)) <
      K * Real.log 2 * (c / (capL K (Real.exp (-((μ + 1) * Real.log K))) : ℝ) ^ μ) := by
  set m := ⌈μ⌉₊ with hmdef
  set L := Real.log K with hLdef
  set x := (μ + 1) * L with hxdef
  set B : ℝ := ((m : ℝ) + 8) ^ m * ((m : ℝ) + 10) * (2 * (m : ℝ) + 4) ^ (m + 2) with hBdef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hL1 : 1 ≤ L := TwoLevelSparseAsymp.one_le_log hK3
  have hx : 0 ≤ x := by positivity
  have hμm : μ ≤ m := Nat.le_ceil μ
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' := Real.log_two_gt_d9
  have hl2'' := Real.log_two_lt_d9
  set p := capL K (Real.exp (-x)) with hpdef
  have hp1 : 1 ≤ p := by rw [hpdef]; unfold TwoLevelSparseLam.capL; omega
  have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hpR : (p : ℝ) ≤ ((m : ℝ) + 8) * L := by
    have hp := TwoLevelSparseAsymp.capL_le hx (by omega : 1 ≤ K)
    have : (p : ℝ) ≤ (⌈x⌉₊ : ℝ) + (⌈L⌉₊ : ℝ) + 4 := by exact_mod_cast hp
    have := Nat.ceil_lt_add_one hx
    have := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
    have : x ≤ ((m : ℝ) + 1) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  -- p^μ ≤ ((m+8) L)^m
  have hpμ : (p : ℝ) ^ μ ≤ (((m : ℝ) + 8) * L) ^ m := by
    have h1 : (p : ℝ) ^ μ ≤ (p : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1R hμm
    rw [Real.rpow_natCast] at h1
    exact h1.trans (pow_le_pow_left₀ (by linarith) hpR m)
  have hpμ0 : (0 : ℝ) < (p : ℝ) ^ μ := Real.rpow_pos_of_pos (by linarith) μ
  -- the left side Q ≤ (m+10) L^2
  set Q := 2 * Real.log 2 + (p : ℝ) * (1 / 3 * (2 + L)) with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  have hQ : Q ≤ ((m : ℝ) + 10) * L ^ 2 := by
    have h1 : (p : ℝ) * (1 / 3 * (2 + L)) ≤ (((m : ℝ) + 8) * L) * L :=
      mul_le_mul hpR (by linarith) (by positivity) (by positivity)
    have hL2 : 1 ≤ L * L := by
      have := mul_le_mul hL1 hL1 zero_le_one (by linarith)
      linarith
    have e4 : ((m : ℝ) + 10) * L ^ 2 = ((m : ℝ) + 8) * L * L + 2 * (L * L) := by ring
    rw [e4]
    linarith
  have hprod : (p : ℝ) ^ μ * Q ≤ B * Real.sqrt K := by
    have h1 : (p : ℝ) ^ μ * Q ≤ (((m : ℝ) + 8) * L) ^ m * (((m : ℝ) + 10) * L ^ 2) :=
      mul_le_mul hpμ hQ hQ0 (by positivity)
    have h2 : (((m : ℝ) + 8) * L) ^ m * (((m : ℝ) + 10) * L ^ 2) =
        ((m : ℝ) + 8) ^ m * ((m : ℝ) + 10) * L ^ (m + 2) := by
      rw [mul_pow, pow_add]; ring
    have h3 := log_pow_le_sqrt (by omega : 1 ≤ K) m
    have h4 : ((m : ℝ) + 8) ^ m * ((m : ℝ) + 10) * L ^ (m + 2) ≤
        ((m : ℝ) + 8) ^ m * ((m : ℝ) + 10) * ((2 * (m : ℝ) + 4) ^ (m + 2) * Real.sqrt K) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [hBdef]
    linarith [show ((m : ℝ) + 8) ^ m * ((m : ℝ) + 10) * ((2 * (m : ℝ) + 4) ^ (m + 2) *
      Real.sqrt K) = ((m : ℝ) + 8) ^ m * ((m : ℝ) + 10) * (2 * (m : ℝ) + 4) ^ (m + 2) *
      Real.sqrt K by ring]
  -- B √K < c log 2 · K
  set r := Real.sqrt K with hrdef
  have hrr : r * r = K := Real.mul_self_sqrt hK0.le
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := by positivity
  have hBr : 2 * B / c < r := (Real.lt_sqrt (by positivity)).mpr hKB
  have hBr' : 2 * B < c * r := by
    rw [div_lt_iff₀ hc] at hBr; linarith
  have hfin : B * r < K * Real.log 2 * c := by
    have h1 : 2 * B * r ≤ c * r * r := mul_le_mul_of_nonneg_right hBr'.le hr0
    have h2 : c * r * r = c * K := by rw [mul_assoc, hrr]
    have h3 : (0 : ℝ) < c * K := by positivity
    have h4 : c * K * (1 / 2) < c * K * Real.log 2 := mul_lt_mul_of_pos_left (by linarith) h3
    have e5 : (K : ℝ) * Real.log 2 * c = c * K * Real.log 2 := by ring
    rw [e5]
    linarith
  rw [show (K : ℝ) * Real.log 2 * (c / (p : ℝ) ^ μ) = (K * Real.log 2 * c) / (p : ℝ) ^ μ by ring,
    lt_div_iff₀ hpμ0]
  linarith [show Q * (p : ℝ) ^ μ = (p : ℝ) ^ μ * Q by ring]

/-- **No two-level cycle with a sparse level for all large `K`; the irrationality measure of
`log₂ 3` is the only outside hypothesis.** Family (F2) of n-32bd4190ab: a two-level cycle
(hypotheses as in `TwoLevelSparse.no_two_level_cycle_sparse`) whose level `c'` has at most
`N ≤ K / (4 (μ+5)^2 (log K)^2)` states is impossible once
`K > max((16μ+96)^2, (2B/c)^2)` and `cK ≥ 2`, where `B = (m+8)^m (m+10) (2m+4)^(m+2)`, `m = ⌈μ⌉`,
given `hIM : c / q^μ ≤ |q log₂ 3 − p|` for all `q ≥ 1`, `p ∈ ℤ`. Sparse family only. -/
theorem no_two_level_cycle_sparse_large {K S N c' : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hIM : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hc' : c' ≤ 1) (hN : ((range K).filter (fun i => h i = c')).card ≤ N)
    (hK1 : (16 * μ + 96) ^ 2 < (K : ℝ)) (hK2 : 2 ≤ c * K)
    (hK3 : (2 * (((⌈μ⌉₊ : ℝ) + 8) ^ ⌈μ⌉₊ * ((⌈μ⌉₊ : ℝ) + 10) *
      (2 * (⌈μ⌉₊ : ℝ) + 4) ^ (⌈μ⌉₊ + 2)) / c) ^ 2 < (K : ℝ))
    (hNK : (N : ℝ) ≤ K / (4 * (μ + 5) ^ 2 * Real.log K ^ 2)) :
    False := by
  have h96 : (96 : ℝ) ^ 2 ≤ (16 * μ + 96) ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num); linarith
  have hKr3 : (3 : ℝ) ≤ K := by norm_num at h96; linarith
  have hK3' : 3 ≤ K := by exact_mod_cast hKr3
  have hK : 0 < K := by omega
  have hpos := lam_pos hK hx hodd hstep hhp he
  have hge := lam_ge_measure (by omega) hIM hpos
  have hexp := exp_le_measure (by omega) (μ := μ) hK2
  exact TwoLevelSpacingMeasure.no_two_level_cycle_sparse_measure hKS hS2 hcop hx hodd hinj hstep
    hh hhp he (Real.exp_pos _) (hexp.trans hge) hc hμ hIM
    (hnumsp_measure hμ hc hK3' hK3) hc' hN (hfam_measure hμ hK1 hNK)

end CollatzConjecture.TwoLevelSparseAllK
