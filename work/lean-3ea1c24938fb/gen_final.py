"""Write TwoLevelKLambda5.lean: chain the walk chunks walk_c0 .. walk_c<n-1> and prove klam."""
import sys

n = int(sys.argv[1])
nfiles = int(sys.argv[2])
PRE = "Collatz.Community.Ledger.TwoLevelKLambda5"
imports = [f"import {PRE}Logs"] + [f"import {PRE}Walk{i}" for i in range(1, nfiles + 1)]
chain = [f"  have g{n - 1} := walkTo_sound (tp := 0) (tq := 0) (tr := 0) (ts := 0) (tc := 0)",
         f"    (fun h => absurd h (lt_irrefl 0)) _ _ _ _ _ _ walk_c{n - 1}"]
for j in range(n - 2, -1, -1):
    chain.append(f"  have g{j} := walkTo_sound g{j + 1} _ _ _ _ _ _ walk_c{j}")
body = "\n".join(imports) + '''

/-!
# Two-level cycles: `12000 K Λ ≥ 1` on `[10^2000, 10^10499]`, kernel-checked

Part lean-3ea1c24938fb (constants and the continued-fraction analysis in n-f852573eba). Same
certificate as @svenullrich's `TwoLevelKLambda4`, at precision `10^21200`: the log bounds are
`TwoLevelKLambda5Logs.logs`, and the Stern–Brocot walk for `log₂ 3` (@@STEPS@@ steps, coverage check
`s P ≤ 12000 a² (r L2lo - s L3hi)`) is checked in @@N@@ chunks (`TwoLevelKLambda5Walk*`), chained
here by `walkTo_sound`. Result `klam`: for `10^2000 ≤ K ≤ 10^10499` and `3^K < 2^S`,
`12000 K (S log 2 - K log 3) ≥ 1`.
-/

namespace CollatzConjecture.TwoLevelKLambda5

/-- **The `K Λ` table.** For `10^2000 ≤ K ≤ 10^10499` and `3^K < 2^S`: `12000 K Λ ≥ 1`. -/
theorem klam {K S : ℕ} (h1 : 10 ^ 2000 ≤ K) (h2 : K ≤ 10 ^ 10499)
    (hΛ : (K : ℝ) * Real.log 3 < S * Real.log 2) :
    1 ≤ ((12000 : ℕ) : ℝ) * K * (S * Real.log 2 - K * Real.log 3) := by
''' + "\n".join(chain) + '''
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
'''
body = body.replace("@@N@@", str(n)).replace("@@STEPS@@", sys.argv[3] if len(sys.argv) > 3 else "?")
open("out/TwoLevelKLambda5.lean", "w").write(body)
