import Mathlib
import Collatz.Community.Ledger.TwoLevelSparseLam
import Collatz.Community.Ledger.TwoLevelSparseHsp
import Collatz.Community.Ledger.TwoLevelSparseAsymp

/-!
# Two-level sparse cycles for all large `K`: the upper bound on `Λ` comes from the cycle

mali's chain (`TwoLevelSparseLam`, `TwoLevelSparseHsp`, `TwoLevelSparseAsymp`) excludes a
two-level cycle with a sparse level for every `K > (128C+640)^2` and
`N ≤ K/(4(C+4)^2 log^4 K)`. Its inputs on logarithms were:
* a lower bound `exp(−C log²K) ≤ Λ = S log 2 − K log 3` (Baker form),
* an upper bound `Λ ≤ lam1`,
* two-log bounds `hlin` at the small multipliers `l ≤ L`.

This file removes the second input. Every cycle of the hypotheses `hx, hstep, hhp, he` has
`∑_{i<K} e i = S`, so `2^S ∏ x_i = ∏ (3x_i+1)`. If `m ≤ x i` for all `i`, then
`Λ = ∑ log(1 + 1/(3 x_i)) ≤ K/(3m)` (`lam_le_of_min`).

The combined theorem `no_two_level_cycle_sparse_large_min` therefore needs only the Baker lower
bound, a lower bound `m` on the cycle's elements, and `hlin` at `lam1 = K/(3m)`.
This is the sparse family F2 of n-32bd4190ab, not the dense leftover. Part m-e6254be321a5
(antoKeinanen, Opus 5.5), building on mali's three files.
-/

namespace CollatzConjecture.TwoLevelSparseMin
open Finset

/-- The exponents of one period add up to `S`. -/
theorem sum_e {K S : ℕ} (hK : 0 < K) {e h : ℕ → ℕ}
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    ∑ i ∈ range K, e i = S := by
  have hmono : Monotone (fun i : ℕ => i * S / K) := by
    intro a b hab
    exact Nat.div_le_div_right (Nat.mul_le_mul_right S hab)
  have htel : ∑ i ∈ range K, ((i + 1) * S / K - i * S / K) = S := by
    have := Finset.sum_range_tsub hmono K
    rw [this]
    simp [Nat.mul_div_cancel_left S hK]
  have hshift : ∑ i ∈ range K, h (i + 1) = ∑ i ∈ range K, h i := by
    have h1 := Finset.sum_range_succ' h K
    have h2 := Finset.sum_range_succ h K
    have hK0 : h K = h 0 := by simpa using hhp 0
    omega
  have hsum : ∑ i ∈ range K, (e i + h (i + 1)) =
      ∑ i ∈ range K, (((i + 1) * S / K - i * S / K) + h i) :=
    Finset.sum_congr rfl (fun i _ => he i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, htel, hshift] at hsum
  omega

/-- One factor: `log(3x+1) − log 3 − log x ≤ 1/(3m)` for `0 < m ≤ x`. -/
theorem log_term_le {x m : ℝ} (hm : 0 < m) (hmx : m ≤ x) :
    Real.log (3 * x + 1) - Real.log 3 - Real.log x ≤ 1 / (3 * m) := by
  have hx : 0 < x := lt_of_lt_of_le hm hmx
  have e : Real.log (3 * x + 1) - Real.log 3 - Real.log x =
      Real.log ((3 * x + 1) / (3 * x)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hx.ne']
    ring
  rw [e]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (3 * x + 1) / (3 * x) by positivity)
  have h2 : (3 * x + 1) / (3 * x) - 1 = 1 / (3 * x) := by
    field_simp
    ring
  have h3 : 1 / (3 * x) ≤ 1 / (3 * m) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- **Upper bound on `Λ` from the cycle.** If every element is at least `m > 0`, then
`S log 2 − K log 3 ≤ K/(3m)`. -/
theorem lam_le_of_min {K S : ℕ} (hK : 0 < K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {m : ℝ} (hm : 0 < m) (hmin : ∀ i, m ≤ (x i : ℝ)) :
    (S : ℝ) * Real.log 2 - K * Real.log 3 ≤ K / (3 * m) := by
  have hxpos : ∀ i, (0 : ℝ) < x i := fun i => lt_of_lt_of_le hm (hmin i)
  have hprod : 2 ^ S * ∏ i ∈ range K, x i = ∏ i ∈ range K, (3 * x i + 1) := by
    have hshift : ∏ i ∈ range K, x (i + 1) = ∏ i ∈ range K, x i := by
      have h1 := Finset.prod_range_succ' x K
      have h2 := Finset.prod_range_succ x K
      have hK0 : x K = x 0 := by simpa using hx 0
      have hx0 : 0 < x 0 := by exact_mod_cast hxpos 0
      rw [hK0] at h2
      rw [h1] at h2
      exact Nat.eq_of_mul_eq_mul_right hx0 h2
    rw [← sum_e hK hhp he, ← Finset.prod_pow_eq_pow_sum, ← hshift, ← Finset.prod_mul_distrib]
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
  have hterm : ∑ i ∈ range K, (Real.log (3 * (x i : ℝ) + 1) - Real.log 3 - Real.log (x i)) ≤
      ∑ _i ∈ range K, 1 / (3 * m) :=
    Finset.sum_le_sum (fun i _ => log_term_le hm (hmin i))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hterm
  have e2 : (K : ℝ) * (1 / (3 * m)) = K / (3 * m) := by ring
  linarith

/-- **Family F2 for all large `K`, the upper bound on `Λ` read off the cycle.** A two-level cycle
(hypotheses as in `TwoLevelSparse.no_two_level_cycle_sparse`) with all elements `≥ m > 0`,
`K > (128C+640)^2`, and at most `N ≤ K/(4(C+4)^2 log^4 K)` states on level `c` is impossible,
given the Baker-form lower bound `exp(−C log²K) ≤ Λ` and the two-log bounds `hlin` at
`lam1 = K/(3m)` for `l ≤ L = capL K (exp(−C log²K))`. -/
theorem no_two_level_cycle_sparse_large_min {K S N c : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {m : ℝ} (hm : 0 < m) (hmin : ∀ i, m ≤ (x i : ℝ))
    {C : ℝ} (hC : 0 ≤ C)
    (hBaker : Real.exp (-(C * Real.log K ^ 2)) ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hlin : ∀ l m' : ℕ, 1 ≤ l → l ≤ TwoLevelSparseLam.capL K (Real.exp (-(C * Real.log K ^ 2))) →
      (l : ℝ) * (K / (3 * m)) + 2 * Real.log 2 < K * |(m' : ℝ) * Real.log 2 - l * Real.log 3|)
    (hc : c ≤ 1) (hN : ((range K).filter (fun i => h i = c)).card ≤ N)
    (hK : (128 * C + 640) ^ 2 < (K : ℝ))
    (hNK : (N : ℝ) ≤ K / (4 * (C + 4) ^ 2 * Real.log K ^ 4)) :
    False := by
  have hK0 : 0 < K := by omega
  exact TwoLevelSparseHsp.no_two_level_cycle_sparse_two_log hKS hS2 hcop hx hodd hinj hstep hh hhp
    he (Real.exp_pos _) hBaker (lam_le_of_min hK0 hx hstep hhp he hm hmin) hlin hc hN
    (TwoLevelSparseAsymp.hfam_baker hC hK hNK)

end CollatzConjecture.TwoLevelSparseMin

#print axioms CollatzConjecture.TwoLevelSparseMin.lam_le_of_min
#print axioms CollatzConjecture.TwoLevelSparseMin.no_two_level_cycle_sparse_large_min
