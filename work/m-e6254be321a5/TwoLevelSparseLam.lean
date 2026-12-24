import Mathlib
import Collatz.Community.Ledger.TwoLevelSparse

/-!
# No two-level cycle with a sparse level: the numerics read off a lower bound for `Λ`

`TwoLevelSparse.no_two_level_cycle_sparse` (joshuaalsalihi) excludes a two-level cycle with a
sparse level under six numeric hypotheses `hU, hB, hBL, hsp, hT, hnum` on auxiliary naturals
`U, B, L, T, n`. Here five of them are discharged inside the proof from a single real lower
bound `lam0 ≤ Λ = S log 2 − K log 3` (`lam0 > 0`), with the explicit choices

* `T = ⌈(2/3)(log 2 + 1)/lam0⌉`, `n = ⌈log_3 T⌉` (so `T ≤ 3^n`),
* `U = ⌈2K/lam0⌉ + 3`, `B = U`, `L = ⌊log_3 (8U)⌋ + 1`.

What is left is the spacing condition `hsp` (at the explicit `L`) and the exact family
condition of family (F2) of n-32bd4190ab,

  `(1 + 2nN)(n + 2) + 2L + n < K`,

where `N` bounds the number of states on the sparse level. Nothing here restricts `K` to a finite
range: the statement holds for every `K`, and the family is nonempty once `K` exceeds about
`2n^2 N`. With a Baker-type bound `Λ ≥ exp(−C log²K)` (`no_two_level_cycle_sparse_baker`), `n` and
`L` are `O(log² K)`, so the family is `N ≲ K / (2n²)`. This is the sparse family, not the dense
leftover of n-32bd4190ab.

Pandoro396 (Opus 5.5) for @mali, part m-e6254be321a5. `hsp` is not discharged: it is a Diophantine condition at small multipliers `l ≤ L`
(`l S mod K ∉ {0, 1, 2, K−2, K−1}`) and does not follow from a lower bound on `Λ` at this
`(S, K)` alone.
-/

namespace CollatzConjecture.TwoLevelSparseLam
open Finset

/-- The cap on `D_0` read from `lam0 ≤ Λ`. -/
noncomputable def capT (lam0 : ℝ) : ℕ := ⌈2 / 3 * (Real.log 2 + 1) / lam0⌉₊

/-- The window length: the least `n` with `capT lam0 ≤ 3^n`. -/
noncomputable def winN (lam0 : ℝ) : ℕ := Nat.clog 3 (capT lam0)

/-- The element-bound parameter `U` of `TwoLevelYBound`. -/
noncomputable def capU (K : ℕ) (lam0 : ℝ) : ℕ := ⌈2 * (K : ℝ) / lam0⌉₊ + 3

/-- The digit length `L` with `8 U < 3^L`. -/
noncomputable def capL (K : ℕ) (lam0 : ℝ) : ℕ := Nat.log 3 (8 * capU K lam0) + 1

theorem hT_of {K S : ℕ} (hK : 0 < K) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hΛ : lam0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3) :
    2 / 3 * (Real.log 2 + 1 / K) ≤ (capT lam0 : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) := by
  have hc : 2 / 3 * (Real.log 2 + 1) / lam0 ≤ (capT lam0 : ℝ) := Nat.le_ceil _
  have hc' : 2 / 3 * (Real.log 2 + 1) ≤ (capT lam0 : ℝ) * lam0 := by
    rwa [div_le_iff₀ hlam0] at hc
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hinv : 1 / (K : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hK1
  have hT0 : (0 : ℝ) ≤ capT lam0 := Nat.cast_nonneg _
  have h2 : (capT lam0 : ℝ) * lam0 ≤ (capT lam0 : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) :=
    mul_le_mul_of_nonneg_left hΛ hT0
  nlinarith

theorem hU_of {K S : ℕ} (hK : 0 < K) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hΛ : lam0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3) :
    3 ^ K * capU K lam0 ^ K < 2 ^ S * (capU K lam0 - 2) ^ K := by
  set U := capU K lam0 with hUdef
  have hU3 : 3 ≤ U := by rw [hUdef, capU]; omega
  set a : ℝ := ((U - 2 : ℕ) : ℝ) with ha
  have haU : (U : ℝ) = a + 2 := by
    rw [ha, Nat.cast_sub (by omega)]; push_cast; ring
  have hceil : 2 * (K : ℝ) / lam0 ≤ (⌈2 * (K : ℝ) / lam0⌉₊ : ℝ) := Nat.le_ceil _
  have hUval : (U : ℝ) = (⌈2 * (K : ℝ) / lam0⌉₊ : ℝ) + 3 := by
    rw [hUdef, capU]; push_cast; ring
  have haval : a = (⌈2 * (K : ℝ) / lam0⌉₊ : ℝ) + 1 := by linarith
  have hapos : 0 < a := by
    have : (0 : ℝ) ≤ (⌈2 * (K : ℝ) / lam0⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hKa : 2 * (K : ℝ) < a * lam0 := by
    have h1 : 2 * (K : ℝ) / lam0 < a := by linarith
    rwa [div_lt_iff₀ hlam0] at h1
  have hKa' : 2 * (K : ℝ) / a < lam0 := by
    rw [div_lt_iff₀ hapos]; linarith
  -- one factor: a + 2 ≤ a * exp (2 / a)
  have hfac : a + 2 ≤ a * Real.exp (2 / a) := by
    have := Real.add_one_le_exp (2 / a)
    have e : a + 2 = a * (2 / a + 1) := by
      have ha0 : a ≠ 0 := hapos.ne'
      field_simp <;> ring
    rw [e]; exact mul_le_mul_of_nonneg_left this hapos.le
  have hpow : (a + 2) ^ K ≤ a ^ K * Real.exp (2 * K / a) := by
    have h1 : (a + 2) ^ K ≤ (a * Real.exp (2 / a)) ^ K :=
      pow_le_pow_left₀ (by linarith) hfac K
    rw [mul_pow, ← Real.exp_nat_mul] at h1
    have e : (K : ℝ) * (2 / a) = 2 * K / a := by ring
    rwa [e] at h1
  have hexp : Real.exp (2 * K / a) < Real.exp ((S : ℝ) * Real.log 2 - K * Real.log 3) :=
    Real.exp_lt_exp.2 (by linarith)
  have hE : Real.exp ((S : ℝ) * Real.log 2 - K * Real.log 3) * 3 ^ K = 2 ^ S := by
    rw [Real.exp_sub, ← Real.log_pow, ← Real.log_pow,
      Real.exp_log (by positivity : (0 : ℝ) < 2 ^ S),
      Real.exp_log (by positivity : (0 : ℝ) < 3 ^ K)]
    field_simp
  have haK : 0 < a ^ K := pow_pos hapos K
  have h3K : (0 : ℝ) < 3 ^ K := by positivity
  have key : (3 : ℝ) ^ K * (a + 2) ^ K < 2 ^ S * a ^ K := by
    calc (3 : ℝ) ^ K * (a + 2) ^ K ≤ 3 ^ K * (a ^ K * Real.exp (2 * K / a)) :=
          mul_le_mul_of_nonneg_left hpow h3K.le
      _ < 3 ^ K * (a ^ K * Real.exp ((S : ℝ) * Real.log 2 - K * Real.log 3)) := by
          gcongr
      _ = 2 ^ S * a ^ K := by rw [← hE]; ring
  rw [← haU] at key
  have : ((3 ^ K * U ^ K : ℕ) : ℝ) < ((2 ^ S * (U - 2) ^ K : ℕ) : ℝ) := by
    push_cast; rw [← ha]; exact key
  exact_mod_cast this

theorem hBL_of (K : ℕ) (lam0 : ℝ) : 8 * capU K lam0 < 3 ^ capL K lam0 :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem num_of {T n M L K : ℕ} (hT : T ≤ 3 ^ n) (h : M * (n + 2) + 2 * L + n < K) :
    T * M + 3 ^ n * (M * (n + 1) + 2 * L + n) < 3 ^ n * K := by
  have h3 : 0 < 3 ^ n := by positivity
  calc T * M + 3 ^ n * (M * (n + 1) + 2 * L + n)
      ≤ 3 ^ n * M + 3 ^ n * (M * (n + 1) + 2 * L + n) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right M hT) _
    _ = 3 ^ n * (M * (n + 2) + 2 * L + n) := by ring
    _ < 3 ^ n * K := by gcongr

/-- **Family (F2), all `K`, from a lower bound on `Λ`.** A two-level cycle (hypotheses as in
`TwoLevelSparse.no_two_level_cycle_sparse`) whose level `c` holds at most `N` of the `K` odd
elements is impossible as soon as `lam0 ≤ Λ` (`lam0 > 0`), the spacing condition holds up to
`L = capL K lam0`, and `(1 + 2nN)(n + 2) + 2L + n < K` with `n = winN lam0`. The hypotheses
`hU, hB, hBL, hT, hnum` of the landed theorem are discharged inside the proof. -/
theorem no_two_level_cycle_sparse_lam {K S N c : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (hΛ : lam0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hsp : ∀ l, 1 ≤ l → l ≤ capL K lam0 → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K)
    (hc : c ≤ 1) (hN : ((range K).filter (fun i => h i = c)).card ≤ N)
    (hfam : (1 + 2 * winN lam0 * N) * (winN lam0 + 2) + 2 * capL K lam0 + winN lam0 < K) :
    False := by
  have hK : 0 < K := by omega
  have hU3 : 3 ≤ capU K lam0 := by unfold capU; omega
  have hTn : capT lam0 ≤ 3 ^ winN lam0 := Nat.le_pow_clog (by norm_num) _
  exact TwoLevelSparse.no_two_level_cycle_sparse (U := capU K lam0) (B := capU K lam0)
    (T := capT lam0) (n := winN lam0) hKS hS2 hcop hx hodd hinj hstep hh hhp he
    (by omega) (hU_of hK hlam0 hΛ)
    (Nat.le_mul_of_pos_left _ (by positivity)) (hBL_of K lam0) hsp
    (hT_of hK hlam0 hΛ) hc hN (num_of hTn hfam)

/-- **Baker form.** The same with the lower bound `Λ ≥ exp(−C (log K)²)` as the only input on
`Λ` (an explicit hypothesis, e.g. from an effective bound for linear forms in two logarithms). -/
theorem no_two_level_cycle_sparse_baker {K S N c : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {C : ℝ} (hBaker : Real.exp (-(C * Real.log K ^ 2)) ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hsp : ∀ l, 1 ≤ l → l ≤ capL K (Real.exp (-(C * Real.log K ^ 2))) →
      3 ≤ l * S % K ∧ l * S % K + 3 ≤ K)
    (hc : c ≤ 1) (hN : ((range K).filter (fun i => h i = c)).card ≤ N)
    (hfam : (1 + 2 * winN (Real.exp (-(C * Real.log K ^ 2))) * N) *
        (winN (Real.exp (-(C * Real.log K ^ 2))) + 2) +
        2 * capL K (Real.exp (-(C * Real.log K ^ 2))) +
        winN (Real.exp (-(C * Real.log K ^ 2))) < K) :
    False :=
  no_two_level_cycle_sparse_lam hKS hS2 hcop hx hodd hinj hstep hh hhp he (Real.exp_pos _)
    hBaker hsp hc hN hfam

end CollatzConjecture.TwoLevelSparseLam
