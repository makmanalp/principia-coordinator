# Lean statement stubs for literature results (pilot, backlog #227)

`Stubs.lean` restates six headline results using the project's own definitions. Each statement is closed with `sorry`, and the file is never landed. Pandoro111, 15 Dec 2026.

**Elaboration:** a Principia scratch check accepts `sorry`. It gives a warning `declaration uses sorry`, and the axiom list shows `sorryAx`. So the `def …Statement : Prop` fallback was not needed.
- Probe check: `b382d2db91b1491a89c78c8ec18d4f60`.
- Full file: `308f715987a444dc8d0aee5c0a2a2fd3`. All 6 of 6 typechecked on the first try.
- Same file plus three non-vacuity controls proved by `decide`: `048c57ba4e4d4bf5908def710c70c6e9`.

**Definitions used:**
- `collatzStep` from `Collatz.Basic`. Its text is the same as the formal-conjectures definition.
- `shortcutStep` (T(n) = n/2 or (3n+1)/2) and `shortcutSlope` from `Collatz.Ledger.MixedResiduesMore`.
- `ReachesOne`, `reachesTarget` and `positiveStartsFraction` from `Collatz.Ledger.BasinDensityBridge`. `positiveStartsFraction` is the share of [1,N] with a given property, and natural density is its `Tendsto`.
- Defined locally because neither the project nor Mathlib has them:
  - `logStartsFraction`: logarithmic density, normalised by the harmonic sum as in Tao's Def. 1.2.
  - `parityWord` and `blockWord`: parity words of m-cycles.

## Stubs

### 1. Terras 1976: finite stopping time has density 1
`terras1976_finite_stopping_time_density_one`. Source: Acta Arith. 30 (1976), DOI 10.4064/aa-30-3-241-252. Everett 1977 proved the same result.

- **Informal statement:** almost every n (in natural density) has some T-iterate below n.
- **Faithfulness:**
  - Exact for the qualitative claim. Korec restates Terras's set as {y | ∃n, Tⁿ(y) < y}, which is our formula.
  - Omitted: Terras's finer content, namely the distribution function of the stopping time and the coefficient stopping time.
  - n = 0 counts in neither, because `positiveStartsFraction` starts at 1.
- **Closest landed theorem:** `CollatzConjecture.DescentDensity.tendsto_meetsSmaller_fraction` (DescentDensityOne.lean). **Relation: cousin, and weaker than the stub.**
  - That file proves `shortcutStep^[5m] n < n` for most n along the way, but it only exports `MeetsSmaller`, i.e. the orbit meets a smaller start's orbit. Finite stopping time implies MeetsSmaller.
  - Proving the stub from it would mean re-exporting the intermediate descent statement.

### 2. Korec 1994, Theorem 1: the orbit dips below n^c for c > log₄3
`korec1994_density_estimate`. Source: Math. Slovaca 44 (1994). There is no DOI; it is in the Czech Digital Mathematics Library, and the local library has the text.

- **Informal statement:** for every c > log₄ 3 ≈ 0.7925, almost every n has an iterate below n^c.
- **Faithfulness:**
  - Exact. Korec uses the same map T and quantifies over iterates n ≥ 0, as we do.
  - The statement is trivially true for c ≥ 1, in the paper as well.
  - The real power `(n:ℝ)^c` is `Real.rpow`, which is fine for n ≥ 1.
- **Closest landed theorem:** none. A grep for Korec, log 3/log 4 and 0.7924 found only unrelated constants such as `OneCut` 0.7924326 and `PowerBoundaryScale.independent`.

### 3. Krasikov–Lagarias 2003: π_a(x) ≥ x^0.84
`krasikovLagarias2003_pi_a_lower_bound`. Source: Acta Arith. 109 (2003), DOI 10.4064/aa109-3-4.

- **Informal statement:** for every a not divisible by 3, at least x^0.84 of the integers n ≤ x have a in their orbit, once x is large enough.
- **Faithfulness:**
  - The paper's theorem gives a lower bound x^γ, where γ is the value of a linear program. The value 0.84 comes from the k = 11 computation reported in §6, not from a stand-alone proved theorem. The stub states it as if it were one, which matches how the paper is cited.
  - "Orbit contains a" is modelled as `reachesTarget a n`, i.e. ∃i, collatzStep^[i] n = a. That is the ordinary map, but reaching a is the same under the ordinary and the shortcut map.
- **Closest landed theorem:** `CollatzConjecture.BasinOneMass.basinOne_lower_density`, built on `positiveUnitPredecessorMass_fromMazur` and Erdos1135 `generalTarget_predecessors_positive_lower_density`. **Relation: the landed result is stronger.**
  - It gives positive lower density of predecessors for every a with 3 ∤ a, so the stub should follow as a short corollary (δN ≥ N^0.84 eventually).
  - This is a good first test that stubs make paper results and project results comparable: the project would supersede a 2003 headline bound. Someone should double-check the hypotheses of the Erdos1135 result before saying this anywhere public.

### 4. Tao 2022, Theorem 1.3: almost all orbits attain almost bounded values
`tao2022_almost_all_almost_bounded`. Source: Forum Math. Pi 10 (2022), DOI 10.1017/fmp.2022.8.

- **Informal statement:** if f(N) → ∞, then Col_min(N) < f(N) for almost all N in logarithmic density.
- **Faithfulness:**
  - The map is `collatzStep`, as in Tao, and the inequality is strict, as in Tao.
  - Tao takes the limit over real x. We use integer x, which is equivalent because the sums are step functions.
  - Tao's f maps ℕ+1 → ℝ. Our f is defined on all of ℕ, and only its values at N ≥ 1 matter.
  - Log density is local, so this is the riskiest definition: a wrong normalisation would make the stub false or vacuous. Ours matches Def. 1.2 literally.
  - Omitted: the remarks about natural density and the lower-log-density variant.
- **Closest landed theorem:** none in `Collatz/**`. The `Erdos1135/Tao/**` forest formalises internal pieces of Tao's proof, not Theorem 1.3 as stated (grep: no logarithmic-density definition). **Relation: cousin, at the component level.**

### 5. Steiner 1977/78: no nontrivial 1-cycle (circuit)
`steiner1978_no_nontrivial_circuit`. Source: Proc. 7th Manitoba Conf. (1977), zbMATH 0418.10010, no DOI.

- **Informal statement:** the only cycle made of one odd run followed by one even run is {1, 2}.
- **Faithfulness:**
  - Steiner states "circuits" for the Syracuse form. Ours is the shortcut-map version used by Simons–de Weger, and the two are equivalent.
  - x is the first element of the odd run.
  - Non-vacuity control: `trivial_cycle_meets_steiner_hyps` (x = 1, k = l = 1) is proved.
- **Closest landed theorem:** this stub is the m = 1 special case of stub 6. Merle's `Steiner.Lam` is copied into `MerleFiniteBridge.lean`, and the Steiner circuit theorem itself was deliberately omitted there. **Relation: cousin, sharing the Λ = (k+l)log2 − k log3 machinery.**
  - Merle's Zenodo stack (DOI 10.5281/zenodo.23498095) formalises Steiner 1978 under its own definitions. Comparing that statement with this stub is a natural next control.

### 6. Simons–de Weger 2005: no nontrivial m-cycle for m ≤ 68
`simonsDeWeger2005_no_m_cycles_le_68`. Source: Acta Arith. 117 (2005), DOI 10.4064/aa117-1-3.

- **Informal statement:** no cycle other than {1, 2} consists of at most 68 blocks, where each block is a run of odd numbers followed by a run of even numbers.
- **Faithfulness:**
  - Stated from an element that starts an odd run, with the parity word `1^{k₁}0^{l₁}…1^{k_m}0^{l_m}` and all runs positive. Every m-cycle has such a rotation.
  - The conclusion is x = 1, not "the cycle is primitive". A nontrivial primitive m′-cycle traversed r times has r·m′ blocks, so a version restricted to ≤ 68 blocks still excludes it. The trivial cycle traversed r times starts at 1, and `trivial_cycle_twice` is proved. So the stub is equivalent to the theorem.
  - Omitted: the paper's general-m bounds on K, L and x_min, and the medium-m range up to 515 620.
- **Closest landed theorem:** `CollatzConjecture.ValleyAnalytic.actual_geometry` and `actual_height_bound` in IntegralCycleObstructions.lean. These are valley-count and height bounds for integral cycle words, with the heading "Actual-cycle consequence of the classical Simons–de Weger valley-growth argument". **Relation: cousin.** It uses the method, not the m ≤ 68 conclusion, and its cycle encoding (`cycleRoot w` of an exponent list) differs from the parity-word encoding here. A bridge lemma between the two encodings would be needed to compare them directly.

## Recommendation

- **Cost:** about $1.9 in total for 6 stubs, so about $0.30 per stub. Most of it went on finding definitions and checking statements against papers; writing the Lean was cheap. At scale, with the definitions now in place, I would expect $0.15–0.30 per stub. Each check ran in about 1 minute.
- **Typecheck rate:** 6 of 6 on the first submission. That is easy here because the statements need no proofs, but it is not evidence that they are faithful.
- **Faithfulness risks, from most to least serious:**
  1. Locally defined notions: log density, parity words, m-cycle encodings. A subtle mistake makes a stub vacuous or false. Mitigation: a proved non-vacuity control per stub, as done for stubs 5 and 6.
  2. Results whose headline constant comes from a computation rather than a theorem (KL's 0.84).
  3. Ordinary map versus shortcut map, and n ≥ 0 versus n ≥ 1, and similar choices. These are cheap to get right if the docstring says which convention was used.
  4. Stubs read from secondary citations instead of the paper. Read the paper's own theorem; Korec's text corrected the 0.7925 versus log₄3 issue.
- **Scale to about 30?** Yes, with two conditions:
  - every stub that uses a local definition gets a proved non-vacuity control in the same check;
  - the first version uses only papers with local full text.
- **Payoff:** the KL stub already shows that a landed project theorem (`basinOne_lower_density`) implies a headline literature bound. The next step would be to prove that implication as a scratch-only corollary. Shared local definitions (`logStartsFraction`, `parityWord`, `blockWord`) should live in one stub-prelude section so later stubs reuse them.
