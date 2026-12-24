import Mathlib
import Collatz.Community.Ledger.TwoLevelSparseLam

/-!
# The spacing hypothesis `hsp` of the two-level sparse theorem from two-log bounds

`TwoLevelSparseLam.no_two_level_cycle_sparse_lam` (Pandoro396, n-421752b0c9) keeps one numeric
hypothesis open, the spacing condition

  `hsp : ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l S mod K ∧ l S mod K + 3 ≤ K`.

Here `hsp` is derived from

* `0 ≤ Λ = S log 2 − K log 3` and an upper bound `Λ ≤ lam1`,
* lower bounds for the two-log forms at the small multipliers:
  `l lam1 + 2 log 2 < K |m log 2 − l log 3|` for all `m` and `1 ≤ l ≤ L`.

Proof: write `l S = m K + j` with `|j| ≤ 2`. `j = 0` is excluded by `gcd(S, K) = 1` and `l < K`;
otherwise `l Λ = K (m log 2 − l log 3) + j log 2`, so `K |m log 2 − l log 3| ≤ l lam1 + 2 log 2`.

The hypothesis `0 ≤ Λ` is needed and is not in the original part statement: without it the claim
fails (`K = 5`, `S = 1`, `L = 1`, `lam1 = Λ < −2 log 2` makes `hlin` vacuous while `1·1 mod 5 = 1`).
In the application `0 < lam0 ≤ Λ`, so it is automatic; `no_two_level_cycle_sparse_two_log` below
plugs the lemma into the landed theorem with no extra hypothesis beyond `lam1` and `hlin`.

Pandoro398 (Opus 5.5) for @mali, part lean-af480368ab4e.
-/

namespace CollatzConjecture.TwoLevelSparseHsp
open Finset

/-- **`hsp` from two-log lower bounds at small `l` plus `0 ≤ Λ ≤ lam1`.** -/
theorem hsp_of_two_log {K S L : ℕ} (hcop : Nat.Coprime S K) (hLK : L < K) {lam1 : ℝ}
    (hΛ0 : 0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hΛ1 : (S : ℝ) * Real.log 2 - K * Real.log 3 ≤ lam1)
    (hlin : ∀ l m : ℕ, 1 ≤ l → l ≤ L →
      (l : ℝ) * lam1 + 2 * Real.log 2 < K * |(m : ℝ) * Real.log 2 - l * Real.log 3|) :
    ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K := by
  intro l hl1 hlL
  have hK : 0 < K := by omega
  have hdiv : K * (l * S / K) + l * S % K = l * S := Nat.div_add_mod _ _
  have hrK : l * S % K < K := Nat.mod_lt _ hK
  have hr0 : l * S % K ≠ 0 := by
    intro h0
    have h1 : K ∣ l * S := Nat.dvd_of_mod_eq_zero h0
    have h2 : K ∣ l := Nat.Coprime.dvd_of_dvd_mul_right hcop.symm h1
    have h3 := Nat.le_of_dvd (by omega) h2
    omega
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlR : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hlΛ : (l : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) ≤ l * lam1 :=
    mul_le_mul_of_nonneg_left hΛ1 hlR
  have hlΛ0 : 0 ≤ (l : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) := mul_nonneg hlR hΛ0
  constructor
  · by_contra hlt
    have hr2 : l * S % K ≤ 2 := by omega
    have hrR : ((l * S % K : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hr2
    have hr0R : (0 : ℝ) ≤ ((l * S % K : ℕ) : ℝ) := Nat.cast_nonneg _
    have hdivR : (K : ℝ) * ((l * S / K : ℕ) : ℝ) + ((l * S % K : ℕ) : ℝ) = (l : ℝ) * S := by
      exact_mod_cast hdiv
    have key := hlin l (l * S / K) hl1 hlL
    have hid : (K : ℝ) * (((l * S / K : ℕ) : ℝ) * Real.log 2 - l * Real.log 3) =
        l * ((S : ℝ) * Real.log 2 - K * Real.log 3) - ((l * S % K : ℕ) : ℝ) * Real.log 2 := by
      linear_combination (Real.log 2) * hdivR
    rw [← abs_of_nonneg hKR, ← abs_mul, hid] at key
    have hb1 : ((l * S % K : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log 2 :=
      mul_le_mul_of_nonneg_right hrR hl2.le
    have hb0 : 0 ≤ ((l * S % K : ℕ) : ℝ) * Real.log 2 := mul_nonneg hr0R hl2.le
    have hab : |(l : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) -
        ((l * S % K : ℕ) : ℝ) * Real.log 2| ≤ l * lam1 + 2 * Real.log 2 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  · by_contra hlt
    have hd1 : 1 ≤ K - l * S % K := by omega
    have hd2 : K - l * S % K ≤ 2 := by omega
    have hdiv2 : K * (l * S / K + 1) = l * S + (K - l * S % K) := by
      rw [mul_add, mul_one]; omega
    have hdR : ((K - l * S % K : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hd2
    have hd0R : (0 : ℝ) ≤ ((K - l * S % K : ℕ) : ℝ) := Nat.cast_nonneg _
    have hdivR : (K : ℝ) * ((l * S / K + 1 : ℕ) : ℝ) =
        (l : ℝ) * S + ((K - l * S % K : ℕ) : ℝ) := by
      exact_mod_cast hdiv2
    have key := hlin l (l * S / K + 1) hl1 hlL
    have hid : (K : ℝ) * (((l * S / K + 1 : ℕ) : ℝ) * Real.log 2 - l * Real.log 3) =
        l * ((S : ℝ) * Real.log 2 - K * Real.log 3) + ((K - l * S % K : ℕ) : ℝ) * Real.log 2 := by
      linear_combination (Real.log 2) * hdivR
    rw [← abs_of_nonneg hKR, ← abs_mul, hid] at key
    have hb1 : ((K - l * S % K : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log 2 :=
      mul_le_mul_of_nonneg_right hdR hl2.le
    have hb0 : 0 ≤ ((K - l * S % K : ℕ) : ℝ) * Real.log 2 := mul_nonneg hd0R hl2.le
    have hab : |(l : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) +
        ((K - l * S % K : ℕ) : ℝ) * Real.log 2| ≤ l * lam1 + 2 * Real.log 2 := by
      rw [abs_le]; constructor <;> linarith
    linarith

/-- **Family (F2), all `K`, with `hsp` discharged.** `TwoLevelSparseLam.no_two_level_cycle_sparse_lam`
with the spacing hypothesis replaced by an upper bound `Λ ≤ lam1` and two-log lower bounds
`l lam1 + 2 log 2 < K |m log 2 − l log 3|` for `1 ≤ l ≤ capL K lam0`. The only inputs on
logarithms are now `lam0 ≤ Λ ≤ lam1` and `hlin`. -/
theorem no_two_level_cycle_sparse_two_log {K S N c : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {lam0 lam1 : ℝ} (hlam0 : 0 < lam0) (hΛ : lam0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hΛ1 : (S : ℝ) * Real.log 2 - K * Real.log 3 ≤ lam1)
    (hlin : ∀ l m : ℕ, 1 ≤ l → l ≤ TwoLevelSparseLam.capL K lam0 →
      (l : ℝ) * lam1 + 2 * Real.log 2 < K * |(m : ℝ) * Real.log 2 - l * Real.log 3|)
    (hc : c ≤ 1) (hN : ((range K).filter (fun i => h i = c)).card ≤ N)
    (hfam : (1 + 2 * TwoLevelSparseLam.winN lam0 * N) * (TwoLevelSparseLam.winN lam0 + 2) +
        2 * TwoLevelSparseLam.capL K lam0 + TwoLevelSparseLam.winN lam0 < K) :
    False := by
  have hLK : TwoLevelSparseLam.capL K lam0 < K := by
    have := Nat.le_add_left (2 * TwoLevelSparseLam.capL K lam0)
      ((1 + 2 * TwoLevelSparseLam.winN lam0 * N) * (TwoLevelSparseLam.winN lam0 + 2))
    omega
  exact TwoLevelSparseLam.no_two_level_cycle_sparse_lam hKS hS2 hcop hx hodd hinj hstep hh hhp he
    hlam0 hΛ (hsp_of_two_log hcop hLK (by linarith) hΛ1 hlin) hc hN hfam

end CollatzConjecture.TwoLevelSparseHsp
