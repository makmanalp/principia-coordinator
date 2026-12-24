import Mathlib
import Collatz.Community.Ledger.TwoLevelSparseLam

/-!
# Family F2 asymptotics: the family condition `hfam` for all large `K`

`TwoLevelSparseLam.no_two_level_cycle_sparse_baker` (Pandoro396) excludes a two-level cycle with a
sparse level under a Baker-type lower bound `Λ ≥ exp(−C (log K)^2)`, the spacing condition `hsp`,
and the family condition

  `hfam : (1 + 2nN)(n + 2) + 2L + n < K`,  `n = winN lam0`, `L = capL K lam0`,
  `lam0 = exp(−C (log K)^2)`.

Here `hfam` is proved for every `K > (128 C + 640)^2` and every
`N ≤ K / (4 (C + 4)^2 (log K)^4)` (`hfam_baker`), via

* `winN (exp (−x)) ≤ ⌈x⌉ + 1` (`winN_le`),
* `capL K (exp (−x)) ≤ ⌈x⌉ + ⌈log K⌉ + 4` (`capL_le`),
* `(log K)^2 ≤ 16 √K` (from `log s ≤ s − 1` at `s = K^(1/4)`).

`no_two_level_cycle_sparse_baker_large` is the combined statement: `hfam` is gone, and only the
Baker bound and `hsp` remain as hypotheses. Constants are explicit, not optimized.

Pandoro399 (Opus 5.5) for @mali, part lean-e0bce388e52b.
-/

namespace CollatzConjecture.TwoLevelSparseAsymp
open CollatzConjecture.TwoLevelSparseLam
open Finset

/-- `exp y ≤ 3 ^ ⌈y⌉₊`. -/
theorem exp_le_three_pow_ceil (y : ℝ) : Real.exp y ≤ (3 : ℝ) ^ ⌈y⌉₊ := by
  have h1 : Real.exp y ≤ Real.exp (⌈y⌉₊ : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil y)
  have h2 : Real.exp (⌈y⌉₊ : ℝ) = Real.exp 1 ^ ⌈y⌉₊ := by
    rw [← Real.exp_nat_mul]; simp
  have h3 : Real.exp 1 ^ ⌈y⌉₊ ≤ (3 : ℝ) ^ ⌈y⌉₊ :=
    pow_le_pow_left₀ (Real.exp_pos 1).le
      (by have := Real.exp_one_lt_d9; linarith) _
  linarith

/-- With `lam0 = exp(-x)`, `x ≥ 0`: `winN lam0 ≤ ⌈x⌉₊ + 1`. -/
theorem winN_le {x : ℝ} (hx : 0 ≤ x) : winN (Real.exp (-x)) ≤ ⌈x⌉₊ + 1 := by
  unfold winN
  apply Nat.clog_le_of_le_pow
  have hinv : 2 / 3 * (Real.log 2 + 1) / Real.exp (-x) = 2 / 3 * (Real.log 2 + 1) * Real.exp x := by
    rw [Real.exp_neg, div_inv_eq_mul]
  have ha : 2 / 3 * (Real.log 2 + 1) ≤ 2 := by
    have := Real.log_two_lt_d9; linarith
  have hex : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hE := exp_le_three_pow_ceil x
  have hT : (capT (Real.exp (-x)) : ℝ) < 2 / 3 * (Real.log 2 + 1) * Real.exp x + 1 := by
    unfold capT
    rw [hinv]
    apply Nat.ceil_lt_add_one
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have : (capT (Real.exp (-x)) : ℝ) ≤ (3 : ℝ) ^ (⌈x⌉₊ + 1) := by
    rw [pow_succ]
    nlinarith
  exact_mod_cast this

/-- With `lam0 = exp(-x)`, `x ≥ 0`, `K ≥ 1`: `capL K lam0 ≤ ⌈x⌉₊ + ⌈log K⌉₊ + 4`. -/
theorem capL_le {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (hK : 1 ≤ K) :
    capL K (Real.exp (-x)) ≤ ⌈x⌉₊ + ⌈Real.log K⌉₊ + 4 := by
  unfold capL
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hex : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hE := exp_le_three_pow_ceil x
  have hL : (K : ℝ) ≤ (3 : ℝ) ^ ⌈Real.log K⌉₊ := by
    have := exp_le_three_pow_ceil (Real.log K)
    rwa [Real.exp_log hK0] at this
  have hU : (capU K (Real.exp (-x)) : ℝ) < 2 * K * Real.exp x + 4 := by
    unfold capU
    have hinv : 2 * (K : ℝ) / Real.exp (-x) = 2 * K * Real.exp x := by
      rw [Real.exp_neg, div_inv_eq_mul]
    rw [hinv]
    push_cast
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * K * Real.exp x by positivity)
    linarith
  have h8 : ((8 * capU K (Real.exp (-x)) : ℕ) : ℝ) < (3 : ℝ) ^ (⌈x⌉₊ + ⌈Real.log K⌉₊ + 4) := by
    push_cast
    have hKe : 1 ≤ (K : ℝ) * Real.exp x := by nlinarith
    have hp : (3 : ℝ) ^ (⌈x⌉₊ + ⌈Real.log K⌉₊ + 4) = 81 * ((3 : ℝ) ^ ⌈x⌉₊ * (3 : ℝ) ^ ⌈Real.log K⌉₊) := by
      rw [pow_add, pow_add]; ring
    rw [hp]
    have : (K : ℝ) * Real.exp x ≤ (3 : ℝ) ^ ⌈Real.log K⌉₊ * (3 : ℝ) ^ ⌈x⌉₊ :=
      mul_le_mul hL hE (Real.exp_pos x).le (by positivity)
    nlinarith
  have h8' : 8 * capU K (Real.exp (-x)) < 3 ^ (⌈x⌉₊ + ⌈Real.log K⌉₊ + 4) := by exact_mod_cast h8
  have := Nat.log_lt_of_lt_pow (by unfold capU; positivity) h8'
  omega

/-- `log K ≥ 1` for `K ≥ 3`. -/
theorem one_le_log {K : ℕ} (hK : 3 ≤ K) : 1 ≤ Real.log K := by
  have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have := Real.exp_one_lt_d9
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith)

/-- **F2 asymptotics.** For `C ≥ 0`, `K > (96 C + 640)^2` and
`N ≤ K / (4 (C + 4)^2 (log K)^4)`, the family condition `hfam` of
`TwoLevelSparseLam.no_two_level_cycle_sparse_baker` holds at `lam0 = exp(-C (log K)^2)`. -/
theorem hfam_baker {C : ℝ} (hC : 0 ≤ C) {K N : ℕ} (hK : (128 * C + 640) ^ 2 < (K : ℝ))
    (hN : (N : ℝ) ≤ K / (4 * (C + 4) ^ 2 * Real.log K ^ 4)) :
    (1 + 2 * winN (Real.exp (-(C * Real.log K ^ 2))) * N) *
        (winN (Real.exp (-(C * Real.log K ^ 2))) + 2) +
        2 * capL K (Real.exp (-(C * Real.log K ^ 2))) +
        winN (Real.exp (-(C * Real.log K ^ 2))) < K := by
  set L := Real.log K with hLdef
  set x := C * L ^ 2 with hxdef
  have hK640 : (640 : ℝ) ^ 2 ≤ (128 * C + 640) ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num); linarith
  have hKr3 : (3 : ℝ) ≤ K := by norm_num at hK640; linarith
  have hK3 : 3 ≤ K := by exact_mod_cast hKr3
  have hK0 : (0 : ℝ) < K := by linarith
  have hL1 : 1 ≤ L := one_le_log hK3
  have hx : 0 ≤ x := by positivity
  have hn := winN_le hx
  have hp := capL_le hx (by omega : 1 ≤ K)
  -- real bounds
  have hnR : (winN (Real.exp (-x)) : ℝ) ≤ x + 2 := by
    have : (winN (Real.exp (-x)) : ℝ) ≤ (⌈x⌉₊ : ℝ) + 1 := by exact_mod_cast hn
    have := Nat.ceil_lt_add_one hx; linarith
  have hpR : (capL K (Real.exp (-x)) : ℝ) ≤ x + L + 6 := by
    have : (capL K (Real.exp (-x)) : ℝ) ≤ (⌈x⌉₊ : ℝ) + (⌈L⌉₊ : ℝ) + 4 := by exact_mod_cast hp
    have := Nat.ceil_lt_add_one hx
    have := Nat.ceil_lt_add_one (show 0 ≤ L by linarith); linarith
  -- N times the denominator
  have hden : 0 < 4 * (C + 4) ^ 2 * L ^ 4 := by positivity
  have hNd : (N : ℝ) * (4 * (C + 4) ^ 2 * L ^ 4) ≤ K := (le_div_iff₀ hden).mp hN
  -- (x+2)(x+4) ≤ (C+4)^2 L^4
  have hL2 : 1 ≤ L ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hL1 2
    simpa using this
  have hLL : L ≤ L ^ 2 := by
    have := mul_le_mul_of_nonneg_left hL1 (by linarith : (0:ℝ) ≤ L)
    linarith [show L * L = L ^ 2 by ring]
  have hx4 : x + 4 ≤ (C + 4) * L ^ 2 := by linarith
  have hsq : (x + 2) * (x + 4) ≤ (C + 4) ^ 2 * L ^ 4 := by
    have h0 : 0 ≤ x + 4 := by linarith
    calc (x + 2) * (x + 4) ≤ (x + 4) * (x + 4) :=
          mul_le_mul_of_nonneg_right (by linarith) h0
      _ ≤ ((C + 4) * L ^ 2) * ((C + 4) * L ^ 2) := mul_le_mul hx4 hx4 h0 (by linarith)
      _ = (C + 4) ^ 2 * L ^ 4 := by ring
  -- log bound: L^2 ≤ 16 s^2, s^4 = K
  set s := Real.sqrt (Real.sqrt K) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hK0)
  have hs4 : s ^ 4 = (K : ℝ) := by
    have h1 : s ^ 2 = Real.sqrt K := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0.le
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (K : ℝ) := by rw [h1, h2]
  have hLs : L ≤ 4 * s := by
    have h1 : L = 4 * Real.log s := by
      rw [hLdef, ← hs4, Real.log_pow]; push_cast; ring
    have := Real.log_le_sub_one_of_pos hs0
    linarith
  have hL2s : L ^ 2 ≤ 16 * s ^ 2 := by
    have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ L) hLs 2
    linarith [show (4 * s) ^ 2 = 16 * s ^ 2 by ring]
  have hs2 : 128 * C + 640 < s ^ 2 := by
    have h : (128 * C + 640) ^ 2 < (s ^ 2) ^ 2 := by
      calc (128 * C + 640) ^ 2 < (K : ℝ) := hK
        _ = (s ^ 2) ^ 2 := by rw [← hs4]; ring
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h
  have hsmall : (4 * C + 20) * L ^ 2 < (K : ℝ) / 2 := by
    have h1 : (4 * C + 20) * L ^ 2 ≤ (4 * C + 20) * (16 * s ^ 2) :=
      mul_le_mul_of_nonneg_left hL2s (by linarith)
    have h2 : (4 * C + 20) * (16 * s ^ 2) < s ^ 4 / 2 := by
      have hs2p : 0 < s ^ 2 := by positivity
      have := mul_lt_mul_of_pos_right hs2 hs2p
      linarith [show s ^ 4 = s ^ 2 * s ^ 2 by ring]
    rw [← hs4]; linarith
  -- assemble
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set n := winN (Real.exp (-x)) with hndef
  set p := capL K (Real.exp (-x)) with hpdef
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcross : 2 * (n : ℝ) * N * ((n : ℝ) + 2) ≤ (K : ℝ) / 2 := by
    have h1 : (n : ℝ) * ((n : ℝ) + 2) ≤ (x + 2) * (x + 4) :=
      mul_le_mul hnR (by linarith) (by positivity) (by linarith)
    have h2 : (n : ℝ) * ((n : ℝ) + 2) * N ≤ (C + 4) ^ 2 * L ^ 4 * N :=
      mul_le_mul_of_nonneg_right (h1.trans hsq) hNn
    linarith [show 2 * (n : ℝ) * N * ((n : ℝ) + 2) = 2 * ((n : ℝ) * ((n : ℝ) + 2) * N) by ring,
      show (C + 4) ^ 2 * L ^ 4 * N = (N : ℝ) * (4 * (C + 4) ^ 2 * L ^ 4) / 4 by ring]
  have hlin : (n : ℝ) + 2 + 2 * p + n ≤ (4 * C + 20) * L ^ 2 := by
    have : x = C * L ^ 2 := hxdef
    linarith
  have hR : ((1 + 2 * n * N) * (n + 2) + 2 * p + n : ℕ) < (K : ℝ) := by
    push_cast
    linarith [show (1 + 2 * (n : ℝ) * N) * ((n : ℝ) + 2) = ((n : ℝ) + 2) + 2 * (n : ℝ) * N * ((n : ℝ) + 2) by ring]
  exact_mod_cast hR

/-- **Family F2 for all large `K`, Baker bound the only input on `Λ`.** No two-level cycle with a
sparse level of at most `N ≤ K / (4 (C + 4)^2 (log K)^4)` states once `K > (128 C + 640)^2`,
given `Λ ≥ exp(−C (log K)^2)` and the spacing condition `hsp`. -/
theorem no_two_level_cycle_sparse_baker_large {K S N c : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {C : ℝ} (hC : 0 ≤ C)
    (hBaker : Real.exp (-(C * Real.log K ^ 2)) ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hsp : ∀ l, 1 ≤ l → l ≤ capL K (Real.exp (-(C * Real.log K ^ 2))) →
      3 ≤ l * S % K ∧ l * S % K + 3 ≤ K)
    (hc : c ≤ 1) (hN : ((range K).filter (fun i => h i = c)).card ≤ N)
    (hK : (128 * C + 640) ^ 2 < (K : ℝ))
    (hNK : (N : ℝ) ≤ K / (4 * (C + 4) ^ 2 * Real.log K ^ 4)) :
    False :=
  no_two_level_cycle_sparse_baker hKS hS2 hcop hx hodd hinj hstep hh hhp he hBaker hsp hc hN
    (hfam_baker hC hK hNK)

end CollatzConjecture.TwoLevelSparseAsymp
