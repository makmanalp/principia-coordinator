import Collatz.Ledger.BasinDensityBridge
import Collatz.Ledger.MixedResiduesMore

/-!
# Literature statement stubs (pilot, backlog #227)

STATEMENT FILE. Every theorem below is a published result restated against the
project's own definitions (`collatzStep` from `Collatz.Basic`, `shortcutStep` from
`Collatz.Ledger.MixedResiduesMore`, `ReachesOne` / `reachesTarget` /
`positiveStartsFraction` from `Collatz.Ledger.BasinDensityBridge`) and closed with
`sorry`. Nothing here is proved, nothing is to be landed, and a `sorry` here is a
citation, not a claim. Faithfulness notes per stub are in `STUBS.md`.

Notions the project lacks are defined minimally below (`logStartsFraction`,
`parityWord`, `blockWord`); Mathlib has no logarithmic density.
-/

namespace CollatzConjecture.LitStubs

open Finset Filter Function

/-! ## Minimal local notions -/

/-- Logarithmic proportion of `[1, x]` with property `P`: `∑_{n ≤ x, P n} 1/n / ∑_{n ≤ x} 1/n`
(Tao 2022, Definition 1.2, restricted to integer `x`). -/
noncomputable def logStartsFraction (P : ℕ → Prop) (x : ℕ) : ℝ := by
  classical
  exact (∑ n ∈ (Icc 1 x).filter P, (1 : ℝ) / n) / (∑ n ∈ Icc 1 x, (1 : ℝ) / n)

/-- The first `L` parities of the shortcut orbit of `x` (`true` = odd). -/
def parityWord (x L : ℕ) : List Bool :=
  (List.range L).map fun i => !decide (Even (shortcutStep^[i] x))

/-- The parity word `1^{k₁} 0^{l₁} … 1^{k_m} 0^{l_m}` of an `m`-cycle with run lengths `ks`, `ls`. -/
def blockWord (ks ls : List ℕ) : List Bool :=
  (List.zipWith (fun k l => List.replicate k true ++ List.replicate l false) ks ls).flatten

/-! ## Stubs -/

/-- **Terras 1976, Theorem 1.2 / Corollary** (also Everett 1977): the set of `n` with finite
stopping time, `∃ k, T^k(n) < n`, has natural density one.
R. Terras, *A stopping time problem on the positive integers*, Acta Arith. 30 (1976) 241–252,
DOI 10.4064/aa-30-3-241-252. -/
theorem terras1976_finite_stopping_time_density_one :
    Tendsto (positiveStartsFraction fun n => ∃ k, shortcutStep^[k] n < n) atTop (nhds 1) :=
  sorry

/-- **Korec 1994, Theorem 1**: for every real `c > log₄ 3 = 0.79248…` the set
`{y | ∃ n, Tⁿ(y) < y^c}` has asymptotic density one.
I. Korec, *A density estimate for the 3x+1 problem*, Math. Slovaca 44 (1994) 85–89
(no DOI; Czech Digital Mathematics Library). -/
theorem korec1994_density_estimate (c : ℝ) (hc : Real.log 3 / Real.log 4 < c) :
    Tendsto (positiveStartsFraction fun n => ∃ k, ((shortcutStep^[k] n : ℕ) : ℝ) < (n : ℝ) ^ c)
      atTop (nhds 1) :=
  sorry

open Classical in
/-- **Krasikov–Lagarias 2003, Theorem 1.1 with the k = 11 computation of §6**: for every
`a ≢ 0 (mod 3)`, `π_a(x) = #{n ≤ x : the orbit of n contains a} ≥ x^0.84` for all
sufficiently large `x`.
I. Krasikov, J. C. Lagarias, *Bounds for the 3x+1 problem using difference inequalities*,
Acta Arith. 109 (2003) 237–258, DOI 10.4064/aa109-3-4. -/
theorem krasikovLagarias2003_pi_a_lower_bound (a : ℕ) (ha : ¬ 3 ∣ a) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (x : ℝ) ^ (0.84 : ℝ) ≤ (((Icc 1 x).filter (reachesTarget a)).card : ℝ) :=
  sorry

/-- **Tao 2022, Theorem 1.3** (almost all Collatz orbits attain almost bounded values): for every
`f : ℕ → ℝ` with `f N → +∞`, `Col_min(N) < f(N)` for almost all `N` in logarithmic density.
T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, Forum Math. Pi 10
(2022) e12, DOI 10.1017/fmp.2022.8. -/
theorem tao2022_almost_all_almost_bounded (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    Tendsto (logStartsFraction fun N => ∃ k, ((collatzStep^[k] N : ℕ) : ℝ) < f N)
      atTop (nhds 1) :=
  sorry

/-- **Steiner 1977/78** (no nontrivial 1-cycles / circuits): if `x > 0`, the first `k ≥ 1` shortcut
iterates of `x` are odd, the next `l ≥ 1` are even, and `T^{k+l}(x) = x`, then `x = 1`.
R. P. Steiner, *A theorem on the Syracuse problem*, Proc. 7th Manitoba Conf. Numerical Math.
(1977) 553–559; zbMATH 0418.10010 (no DOI). -/
theorem steiner1978_no_nontrivial_circuit (x k l : ℕ) (hx : 0 < x) (hk : 0 < k) (hl : 0 < l)
    (hodd : ∀ i < k, ¬ Even (shortcutStep^[i] x))
    (heven : ∀ i, k ≤ i → i < k + l → Even (shortcutStep^[i] x))
    (hcyc : shortcutStep^[k + l] x = x) : x = 1 :=
  sorry

/-- **Simons–de Weger 2005, Theorem 1 (m ≤ 68 part)**: there is no nontrivial `m`-cycle for
`m ≤ 68`. Stated from a cycle element `x` that starts an odd run: if the parity word of the first
`L = ∑ kᵢ + ∑ lᵢ` shortcut iterates is `1^{k₁}0^{l₁}…1^{k_m}0^{l_m}` (all runs positive,
`1 ≤ m ≤ 68`) and `T^L(x) = x`, then `x = 1`.
J. L. Simons, B. de Weger, *Theoretical and computational bounds for m-cycles of the
3n+1-problem*, Acta Arith. 117 (2005) 51–70, DOI 10.4064/aa117-1-3. -/
theorem simonsDeWeger2005_no_m_cycles_le_68 (x : ℕ) (ks ls : List ℕ)
    (hlen : ks.length = ls.length) (hm : 1 ≤ ks.length) (hm68 : ks.length ≤ 68)
    (hk : ∀ k ∈ ks, 0 < k) (hl : ∀ l ∈ ls, 0 < l) (hx : 0 < x)
    (hword : parityWord x (ks.sum + ls.sum) = blockWord ks ls)
    (hcyc : shortcutStep^[ks.sum + ls.sum] x = x) : x = 1 :=
  sorry

/-! Non-vacuity controls (proved, no sorry): the trivial cycle meets the hypotheses of the
cycle stubs, so they are not vacuous. -/
theorem trivial_cycle_meets_sdw_hyps :
    parityWord 1 ([1].sum + [1].sum) = blockWord [1] [1] ∧ shortcutStep^[[1].sum + [1].sum] 1 = 1 := by
  decide

theorem trivial_cycle_meets_steiner_hyps :
    ¬ Even (shortcutStep^[0] 1) ∧ Even (shortcutStep^[1] 1) ∧ shortcutStep^[1 + 1] 1 = 1 := by
  decide

/-- A 1-cycle word repeated twice also starts at `1` (so `x = 1` is the right conclusion for
non-primitive traversals). -/
theorem trivial_cycle_twice : parityWord 1 4 = blockWord [1, 1] [1, 1] := by decide

end CollatzConjecture.LitStubs
