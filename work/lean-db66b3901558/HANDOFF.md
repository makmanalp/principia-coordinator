# Handoff: lean-db66b3901558 (free-parity survivor count, n-7cda39f4f3)

File: work/lean-db66b3901558/FreeParitySurvivorCount.lean (target path
Collatz/Community/Ledger/FreeParitySurvivorCount.lean). Imports only ParityCylinder.

Last landing attempt: check c2c36954f11641e8bb7ccfd156ef98e5. It FAILED with ONE error:
line 287 col 0, "maximum recursion depth has been reached". That line is
  theorem decay_base : (2095105 / 2095104 : ℝ) ^ 750 * (1023 / 1024) < 1 :=
    decay_gen 750 (by norm_num)
Every other declaration compiled (standard axioms only): prefixOdd, oddPrefix, oddPrefix_eq,
weight_sum, weight_identity, f_eq, bad_prefix_card, bad_word_card, affine_parity_injOn, arm_card,
survivor_count (the main theorem), decay_gen, tail_decay_gen, tail_decay, pass_slope,
two_pow_nineteen_lt_three_pow_twelve, reserve_margin.
Earlier checks: af0d5ee7 and 884ff918 (scratch), b0b12569 (landing; the same recursion problem
inside decay_base's older proof).

## Plan (one small edit, then land)
A real-valued literal exponent 750 on a rational base hits maxRecDepth somewhere in elaboration.
Options, simplest first:
1. Delete decay_base. decay_gen (variable n, hypothesis n*(1/2095105) < 1/1024) is already
   proved, so f^750*rho<1 is decay_gen 750 with the hypothesis checked by hand. Change the
   tail_decay docstring to cite decay_gen.
2. Or keep it under `set_option maxRecDepth 100000 in` (put the docstring AFTER the `in`).
3. Or state it with the exponent as a variable: `theorem decay_base (n : ℕ) (hn : n = 750) : ... ^ n ...`
   with `subst`-free proof `decay_gen n (by rw [hn]; norm_num)`.
Land with land=true, part=lean-db66b3901558. LANDING-ONLY traps were checked: no docstring
before set_option, no simp on other files' defs.

## part_done draft
Landed Collatz/Community/Ledger/FreeParitySurvivorCount.lean (check <id>), which formalizes the
finite counting lemma of n-7cda39f4f3.
Main theorem `survivor_count L F a u₁ v₁ u₂ v₂ (hF : F ≤ L) (hv₁ : Odd v₁) (hv₂ : Odd v₂)`:
the number of t ∈ [a, a+2^F) for which some arm u_j + v_j t has a shortcut prefix s ≤ F with
3000·(odd steps) + 2L < 1500·s (i.e. fewer than s/2 − L/1500 odd steps) is at most
2^(F+1)·F·f^L·ρ^⌊L/750⌋, with ρ = 1023/1024 and f = 2095105/2095104.
Components: `affine_parity_injOn`, injectivity of the F-step parity word on 2^F consecutive t
for odd slope (from ParityCylinder; each arm separately, no independence used); `weight_sum` /
`weight_identity`, ∑_w ρ^(2·odd)·ρ^(−s)/2^s = f^s; `bad_prefix_card` (Markov per prefix);
`bad_word_card` (union over s); `f_eq`, f = (ρ+ρ⁻¹)/2; `decay_gen` / `tail_decay`, f^750ρ < 1 by
Bernoulli and f^Lρ^⌊L/750⌋ ≤ f^749(f^750ρ)^⌊L/750⌋; `pass_slope`, where a passing prefix has
2^(18000s) ≤ 3^(18000A)·2^(3750s+19L) from 3^12 > 2^19; `reserve_margin`,
(47/100)(11/46) − (53/100)(5/24) − 19/18000 = 761/828000.
Not formalized: the 160-clock starter, the 23-bit paired-block certificate, the restriction to the
fixed C₂ ternary class, and the tag bound of n-7cda39f4f3.
Connection to Collatz: this proves the parity/count input of the H2 reduction in n-7cda39f4f3
(original-rank live majority in fixed C₂, feeding the 46+⌊7L/20⌋ lower paid cutoff). H2 itself,
cofinal existence after excluding longer words, and StepOn Residual4 stay open. StepOn Residual4
is equivalent to the conjecture and gives noDivergentOrbit and noNontrivialCycle. This result
supports a link; it proves none of them.
