import Collatz.Community.Ledger.TwoLevelKLambda5Logs
import Collatz.Community.Ledger.TwoLevelKLambda5Walk1
import Collatz.Community.Ledger.TwoLevelKLambda5Walk2
import Collatz.Community.Ledger.TwoLevelKLambda5Walk3
import Collatz.Community.Ledger.TwoLevelKLambda5Walk4

/-!
# Two-level cycles: `12000 K Λ ≥ 1` on `[10^2000, 10^10499]`, kernel-checked

Part lean-3ea1c24938fb (constants and the continued-fraction analysis in n-f852573eba). Same
certificate as @svenullrich's `TwoLevelKLambda4`, at precision `10^21200`: the log bounds are
`TwoLevelKLambda5Logs.logs`, and the Stern–Brocot walk for `log₂ 3` (270954 steps, coverage check
`s P ≤ 12000 a² (r L2lo - s L3hi)`) is checked in 28 chunks (`TwoLevelKLambda5Walk*`), chained
here by `walkTo_sound`. Result `klam`: for `10^2000 ≤ K ≤ 10^10499` and `3^K < 2^S`,
`12000 K (S log 2 - K log 3) ≥ 1`.
-/

namespace CollatzConjecture.TwoLevelKLambda5

/-- **The `K Λ` table.** For `10^2000 ≤ K ≤ 10^10499` and `3^K < 2^S`: `12000 K Λ ≥ 1`. -/
theorem klam {K S : ℕ} (h1 : 10 ^ 2000 ≤ K) (h2 : K ≤ 10 ^ 10499)
    (hΛ : (K : ℝ) * Real.log 3 < S * Real.log 2) :
    1 ≤ ((12000 : ℕ) : ℝ) * K * (S * Real.log 2 - K * Real.log 3) := by
  have g27 := walkTo_sound (tp := 0) (tq := 0) (tr := 0) (ts := 0) (tc := 0)
    (fun h => absurd h (lt_irrefl 0)) _ _ _ _ _ _ walk_c27
  have g26 := walkTo_sound g27 _ _ _ _ _ _ walk_c26
  have g25 := walkTo_sound g26 _ _ _ _ _ _ walk_c25
  have g24 := walkTo_sound g25 _ _ _ _ _ _ walk_c24
  have g23 := walkTo_sound g24 _ _ _ _ _ _ walk_c23
  have g22 := walkTo_sound g23 _ _ _ _ _ _ walk_c22
  have g21 := walkTo_sound g22 _ _ _ _ _ _ walk_c21
  have g20 := walkTo_sound g21 _ _ _ _ _ _ walk_c20
  have g19 := walkTo_sound g20 _ _ _ _ _ _ walk_c19
  have g18 := walkTo_sound g19 _ _ _ _ _ _ walk_c18
  have g17 := walkTo_sound g18 _ _ _ _ _ _ walk_c17
  have g16 := walkTo_sound g17 _ _ _ _ _ _ walk_c16
  have g15 := walkTo_sound g16 _ _ _ _ _ _ walk_c15
  have g14 := walkTo_sound g15 _ _ _ _ _ _ walk_c14
  have g13 := walkTo_sound g14 _ _ _ _ _ _ walk_c13
  have g12 := walkTo_sound g13 _ _ _ _ _ _ walk_c12
  have g11 := walkTo_sound g12 _ _ _ _ _ _ walk_c11
  have g10 := walkTo_sound g11 _ _ _ _ _ _ walk_c10
  have g9 := walkTo_sound g10 _ _ _ _ _ _ walk_c9
  have g8 := walkTo_sound g9 _ _ _ _ _ _ walk_c8
  have g7 := walkTo_sound g8 _ _ _ _ _ _ walk_c7
  have g6 := walkTo_sound g7 _ _ _ _ _ _ walk_c6
  have g5 := walkTo_sound g6 _ _ _ _ _ _ walk_c5
  have g4 := walkTo_sound g5 _ _ _ _ _ _ walk_c4
  have g3 := walkTo_sound g4 _ _ _ _ _ _ walk_c3
  have g2 := walkTo_sound g3 _ _ _ _ _ _ walk_c2
  have g1 := walkTo_sound g2 _ _ _ _ _ _ walk_c1
  have g0 := walkTo_sound g1 _ _ _ _ _ _ walk_c0
  apply g0 (by norm_num) _ _ (by norm_num) K S (le_trans (Nat.one_le_pow _ _ (by norm_num)) h1)
    (by unfold LO; exact h1) (by unfold H; exact h2) hΛ
  · simp only [Nat.cast_one, one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · simp only [Nat.cast_one, Nat.cast_ofNat, one_mul]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← h4]
    exact Real.log_lt_log (by norm_num) (by norm_num)

end CollatzConjecture.TwoLevelKLambda5
