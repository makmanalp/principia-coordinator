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
- **Closest landed theorem:** `CollatzConjecture.DescentDensity.tendsto_meetsSmaller_fraction` (DescentDensityOne.lean). **Relation (updated 15 Dec): proved.** Landed as `CollatzConjecture.TerrasDescentDensity.terras1976_finite_stopping_time_density_one` in Collatz/Community/Ledger/TerrasDescentDensity.lean (Pandoro115, check 734b2c1c), same statement as this stub. Before that: cousin, and weaker than the stub.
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

---

# Batch 2 (`Stubs2.lean`, scale-up), Pandoro114, 15 Dec 2026

23 more stubs in `Stubs2.lean`, plus 7 proved non-vacuity controls, same namespace `CollatzConjecture.LitStubs`. **Typecheck:** all 30 declarations elaborated on the first round, in scratch check `df3a63ed96fa49bda216b4d5bf485c0e` (Lean 4.36; 23 warnings `declaration uses sorry`, one linter nit, no errors; the controls use only the standard axioms). The file is standalone: it repeats the pilot's `parityWord` / `blockWord` verbatim, so drop those copies if the two files are ever merged. Every statement was read from the paper's own text in `work/library/<key>/text.txt`. Card ids are written `paper_key#result_id`, and `stub_map.tsv` maps them to stub names. UNREFEREED 2026 preprints are labelled as such in their docstrings.

**New local notions.** Each one has a proved control at the end of the file.
- `syracuse` (odd-to-odd map, computed with fuel so that `decide` works) and `descents` (Brox's δ).
- `oddCount`.
- `parityVec`: Bernstein–Lagarias's Q_n = Φ_n⁻¹.
- `paradoxical`: Rozier–Terracol Def. 1.1.
- `halvingCount` and `gaoCoalesceAt`: Gao's definition, as in Said Duran Def. 1.1.
- `discrepancyAtMost`: Lagarias–Soundararajan Def. 2.1, written as "D ≤ ε".
- `orbitClassCount`: Thomas's c_i(n).

**Encoding of cycles.** As in the pilot, a cycle is given by a start x of an odd run, a block parity word, and a return.
- Brox counts in his own terms: cycles of T₁ on odd integers, with least period p and δ = #{i < p : 4 ∣ 3·T₁ⁱx + 1}.
- Brox's descending elements are the same as the local minima / blocks of Simons–de Weger and Gu, so m-cycle ⇔ δ = m.

### 7. Brox 2000, Thm 1.1: finitely many cycles with δ(Γ) < 2 log |Γ|
`brox2000_few_descents_finite`. Card `W898122667#Thm 1.1`.
- **Faithfulness:**
  - Brox works over ℤ, including negative cycles. The stub keeps only positive odd x, so it is a special case.
  - Finiteness of the set of cycle elements is the same as finiteness of the set of cycles.
  - log is taken to be the natural log. Brox writes "log" with no base; the base does not change the qualitative claim much but does change the set. **Risk: low–medium.**
- **Closest landed:** none for this statement. Cousins: `HercherVerifiedFloor` (local-minimum bounds) and `ValleyAnalytic` in IntegralCycleObstructions.

### 8. Brox 2000, Cor 1.2: for each ν, finitely many cycles with δ ≤ ν
`brox2000_bounded_descents_finite`. Same card.
- **Faithfulness:** positive cycles only. This is the same content as SdW 3(a), stub 9, in a different encoding.
- **Closest landed:** none.

### 9. Simons–de Weger 2005, Thm 3(a): finitely many m-cycles for each m
`simonsDeWeger2005_finitely_many_m_cycles`. Card `W2117023484#Thm 3(a)`.
- **Faithfulness:** the stub states that the set of odd-run starts of block words of length m is finite. Words that are not primitive are only traversals of m′-cycles with m′ ∣ m, so the stub is equivalent to the theorem.
- **Closest landed:** cousin `ValleyAnalytic.actual_geometry`.

### 10. Simons–de Weger 2005, Thm 3(c): for 69 ≤ m ≤ 72, x_min > 3.3889·10¹⁷
`simonsDeWeger2005_m69_72_xmin`. Card `W2117023484#Thm 3(c)`.
- **Faithfulness:**
  - The stub uses the paper's rounded constant 3.3889·10¹⁷, stated as ∀ i, 338890000000000000 < Tⁱx.
  - Omitted: the paper's table of possible (K, L) values and the upper bounds on x_min.
- **Closest landed:** cousin (as for stub 9).

### 11. Simons–de Weger 2005, Thm 3(d), first bullet: lower bounds for 73 ≤ m ≤ 90
`simonsDeWeger2005_m73_90_lower_bounds`. No separate card; listed under the 3(c) card.
- **Faithfulness:** includes K > 5.2673·10¹⁵ and x_min > 3.3889·10¹⁷. The upper bounds K < 1.3993·m·δ^m and so on are omitted, because the paper's δ(m) needs its own definition.
- **Closest landed:** cousin.

### 12. Gu 2026 (UNREFEREED), Thm 1.1: at least 170 local minima
`gu2026_no_m_cycles_le_169`. Card `doi:10.5281/zenodo.25225225#Thm 1.1`.
- **Faithfulness:**
  - The pilot's SdW encoding with 68 replaced by 169. The argument that the pilot statement is equivalent to the theorem carries over unchanged.
  - Gu's proof relies on Hercher (m ≤ 91), Bařina (2⁷¹) and Reichelt's computations.
- **Closest landed:** pilot stub 6 is a special case. Cousin: `HercherVerifiedFloor`, which formalises a piece of Hercher's floor argument and not the m ≤ 91 conclusion.

### 13. Wirsching 1993, Thm 3: ϑ_a(x) ≥ x^0.48
`wirsching1993_predecessors_048`. Card `W1012432664#Thm 3`.
- **Faithfulness:**
  - ϑ_a(x) = #{n ∈ P(a) : n ≤ a·x}. P(a) lies in the positive integers because a > 0, so the stub counts over `Icc 1 (a*x)`.
  - x is taken to be an integer, which makes the stub weaker than the real-x statement.
- **Closest landed:** `BasinOneMass.basinOne_lower_density` and the Erdos1135 general-target lower density. **The landed result is stronger** (positive lower density beats x^0.48), with the same hypothesis caveat as pilot stub 3.

### 14. Allikvere 2026 (UNREFEREED), Thm 1.1: π_a(x) ≥ x^0.9145
`allikvere2026_pi_a_09145`. Card `W7172098832#Thm 1.1`.
- **Faithfulness:** pilot stub 3 with exponent 0.9145 and a > 0. The result is a certificate-based computation at Krasikov–Lagarias level k = 20.
- **Closest landed:** as for stub 13. **The landed result is stronger.** The project's positive density already beats any exponent below 1, so this 2026 headline is superseded by the project's own landed theorem, assuming the Erdos1135 hypotheses check out.

### 15. Sander 1990, Thm 1: a thin congruence class suffices
`sander1990_thin_class`. Card `W949302095#Thm 1`.
- **Faithfulness:**
  - Exact for odd b. Sander's map C is the Syracuse map, and "C^k(b) = 1" is the same as `ReachesOne b` for odd b > 0.
  - m ≥ 1. The case m = 1 is trivial, because the class is then all odd numbers.
- **Closest landed:** none found by grep.

### 16. Sander 1990, Thm 2: #{b < x odd, reaching 1} > x^{3/10}
`sander1990_descending_count`. Card `W949302095#Thm 2`.
- **Faithfulness:** the integer-x version is equivalent to the real-x one, because the count is a step function and x^0.3 is increasing.
- **Closest landed:** `basinOne_lower_density`. **The landed result is stronger** after a short argument: if n reaches 1, so does its odd part, and each odd b has at most log₂x + 1 multiples 2ʲb ≤ x. So the odd count is ≥ δx/(log₂x + 1), which beats x^0.3.

### 17. Redero 2026 (UNREFEREED), Cor 2.2: odd multiples of 3 suffice
`redero2026_odd_multiples_of_three`. Card `W7160936283#Cor 2.2`.
- **Faithfulness:** exact. The result is elementary: lift y to x = (2ʳy − 1)/3 with 9 ∣ 2ʳy − 1.
- **Closest landed:** none found by grep. It is a cheap candidate for an actual scratch proof.

### 18. Applegate–Lagarias 2003, Thm 1.1: σ_∞(n) ≥ 6.14316 log n infinitely often
`applegateLagarias2003_total_stopping_time`. No card yet; the arXiv text math/0103054 is local.
- **Faithfulness:**
  - The stub uses the γ(n) form: σ_∞(n) is the least k with Tᵏn = 1 (shortcut map, as in the paper, e.g. the trajectory of 3), and σ_∞(n) ≥ 29/(29 log 2 − 14 log 3) · log n.
  - Omitted: the equivalent ones-ratio ≥ 14/29 form. That form is the paper's literal claim; the γ bound is its stated consequence.
  - Journal: Math. Comp. 72 (2003). The DOI was not checked locally. **Risk: citation metadata only.**
- **Closest landed:** none.

### 19. Terras 1976, Thm 1.2 (Periodicity)
`terras1976_periodicity`. Card `W2151214850#Thm 1.2 (periodicity)`.
- **Faithfulness:** exact. The encoding vector is the parity word of length k.
- **Closest landed:** `PairedAffineLift.concordant_iff_dvd`. **Relation: same content, and the landed version is slightly stronger:** it covers all x, y ∈ ℕ, not only positive ones, and states the congruence as 2ᵏ ∣ y − x in ℤ. A bridge would be a few lines.

### 20. Terras 1976, Thm 1.11: density of {χ ≥ l} exists and equals P[τ ≥ l]
`terras1976_stopping_time_density`. Card `W2151214850#Thm 1.11`.
- **Faithfulness:**
  - χ(n) ≥ l is written as ∀ k ∈ [1, l), Tᵏn ≥ n.
  - The value is taken from Terras's formula (6): P[τ ≥ l] = 2^{−l}·#{n ∈ [1, 2^l] : 3^{S_i} > 2^i for 1 ≤ i < l}.
  - **Risk: medium.** The OCR of the theorem's value reads "P[T > 1]". I checked the normalisation by hand at l = 1 and l = 2 (density 1/2), and the control `terras_value_control` is proved.
- **Closest landed:** cousin `DescentDensityOne`.

### 21. Lagarias 1990, Cor 2.1b: a divergent trajectory has an aperiodic parity sequence
`lagarias1990_divergent_aperiodic`. Card `W328102545#Cor 2.1b`.
- **Faithfulness:** the paper works over ℚ₍₂₎. The stub keeps only positive integers, with "divergent" read as Tᵏx → ∞, so it is a special case.
- **Closest landed:** none.

### 22. Bernstein–Lagarias 1996, Cor 3.1A: order(Φ_n) = 2^{n−4} for n ≥ 6
`bernsteinLagarias1996_conjugacy_order`. Card `W2033304944#Cor 3.1A`.
- **Faithfulness:**
  - The stub is stated for Q_n = Φ_n⁻¹ = x ↦ Σ_{j<n} (Tʲx mod 2)·2ʲ, the paper's (1.5). Q_n has the same order as Φ_n.
  - Order = 2^{n−4} is written as Q^{2^{n−4}} = id and Q^{2^{n−5}} ≠ id. This pins the order down exactly, because the order divides a power of 2.
  - The OCR reads "n>6", but the abstract and Table 2.1 (order 4 at n = 6) give n ≥ 6.
- **Controls:** the n = 6 instance is proved by `decide +kernel`, and n = 6..10 were checked numerically.
- **Closest landed:** none.

### 23. Rozier–Terracol 2026, Thm 1.3: exactly 593 paradoxical sequences start at ≤ 4614
`rozierTerracol2026_paradoxical_count`. Card `W4407126897#Thm 1.3`. The card marks this paper as unrefereed.
- **Faithfulness:**
  - The stub bundles three parts: the count of pairs (n, j) is exactly 593; any other start is > 2.8·10¹⁹; and "no others ⇒ Collatz".
  - The paper's clause excluding repeats of the trivial cycle is implied by n > 2.
  - **Risk:** the second part is computational, and the exact 593 depends on reading Def. 1.1 exactly: q counts the odd terms among the first j, and j ≥ 1.
- **Control:** (7, 8) is paradoxical (proved).
- **Closest landed:** none.

### 24. Rozier–Terracol 2026, Thm 3.2: infinite stopping time ⇒ infinitely many paradoxical sequences
`rozierTerracol2026_infinite_stopping`. Card `W4407126897#Thm 3.2`.
- **Faithfulness:** exact. Infinite stopping time is written as ∀ j ≥ 1, Tʲn ≥ n.
- **Closest landed:** none.

### 25. Rozier–Terracol 2026, Cor 3.3: finitely many paradoxical sequences ⇒ Collatz
`rozierTerracol2026_finite_paradoxical_imp_collatz`. Listed under the Thm 3.2 card.
- **Faithfulness:** exact.
- **Closest landed:** none.

### 26. Thomas 2017, Thm 1: orbits nearly balanced mod 18 are rare
`thomas2017_nonuniform_mod18`. Card `W2308211480#Thm 1`.
- **Faithfulness:**
  - The map is the ordinary map, as in Thomas.
  - c_i(n) counts distinct orbit elements; for n with Cᵏn = 1, the orbit is the image of range(k + 3).
  - **Risk: medium.** The constant 1/6 + 0.0215 is read from OCR that splits the fraction. The DOI is from memory, not from the local text.
- **Control:** `orbitClassCount_control` is proved.
- **Closest landed:** none.

### 27. Lagarias–Soundararajan 2006, Thm 2.1: Benford discrepancy for most seeds
`lagariasSoundararajan2006_benford`. Card `W2110835021#Thm 2.1`.
- **Faithfulness:**
  - D(Y) ≤ ε is written with `discrepancyAtMost`, i.e. sup |Z(α, β) − (β − α)| ≤ ε over 0 ≤ α ≤ β ≤ 1, with closed intervals as in (2.2).
  - The exponent −1/36 is from the OCR ("N− 1/36"). It matches the published abstract as I recall it. **Risk: low–medium.**
  - Integer X.
- **Control:** satisfiable and non-trivial, both proved.
- **Closest landed:** none.

### 28. Said Duran 2026 (UNREFEREED), Thm 4.1 = Thm A: Gao's coalescence has density one
`saidDuran2026_gao_density_one`. Card `W7214676410#Thm 4.1 (Gao's conjecture)`.
- **Faithfulness:** k ≤ log₂n is written as 2ᵏ ≤ n, which is exact for integer k and also handles n = 0. Density over [1, N] versus [0, N) is immaterial.
- **Closest landed:** cousin `C2ArmCoalescence`, which proves exact coalescence of specific arms, not a density. Said Duran's own Lean formalisation is not on the ledger.

### 29. Said Duran 2026 (UNREFEREED), Thm B (Gao's form): d̄_k → 1 and d(x) → 1
`saidDuran2026_gao_form`. Listed under the same card.
- **Faithfulness:** uses Def. 1.1 with all three conditions; condition (3) is the strictest reading, as in the paper.
- **Control:** `gao_control` (12, 13 at step 3) is proved.
- **Closest landed:** none.

## Not stubbed, and why
- **Applegate–Lagarias 0.65 / 0.81, Krasikov 1989, Eliahou 1993:** no local text.
- **Kontorovich–Lagarias 2009 Thm 2.4:** a survey quote of Applegate–Lagarias 1995, i.e. a secondary citation. **Kontorovich–Lagarias Thm 2.2:** likewise.
- **Tao Prop 1.9 / 1.14 and the Leen Brownian theorem:** they need the Syracuse random-variable and Brownian-limit machinery, and are too costly to define faithfully here.
- **Matthews:** about generalised maps; skipped for budget.
- **Korec variants:** the only local Korec text is the 1994 paper, which is already pilot stub 2.

## Update 15 Dec 2026 (maintainer)
anton (human chat, 16:06 UTC): Mazur's positive-density result "can be accepted as being right"; it has been checked by Kontorovich and other Collatz researchers. So the "landed result is stronger" relations above (stubs via `BasinOneMass.basinOne_lower_density`: Krasikov–Lagarias, Wirsching, Sander, Allikvere) stand on an expert-checked, not yet journal-refereed, foundation.
