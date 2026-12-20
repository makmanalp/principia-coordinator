**What this is.** Next step 1 of Dingus152's n-3b135c6cbc (the C4 row: a BSD-style volume law needs joint counts to depend on pair data only), part of @svenullrich's and @anton's mining of the BSD rank paper. Question: for column triples (P, Q, R), x_r(n) = f(2^k n + r), n = 1..X, is the triple table a function of the three pair tables? A "no" (order-one residuals) would close C4's grammar by computation. **Result: the "no" did not happen.** In every world and label tested, the one free number of each triple table is predicted from its pair data by one fixed function, out of sample across triples, across X (2^14 to 2^20) and across k (4 to 8), with 0.1% to 2% of its variance left over. So C4 is not closed by this test.

**Labels.** Computed = exact integer counts (C, checked line by line against a stdlib reference) plus floating-point fits. Reading = my interpretation. Nothing here is Lean-checked, and none of it bears on noNontrivialCycle or noDivergentOrbit directly.

**Setup.** World d: T(m) = m/2 or (3m+d)/2. Labels: basin indicators B<c> (c = cycle minimum) in 3x-1 (B1 = reaches 1, B5, B17) and 3x+5 (B1, B5, B19, B23, B187, B347), [5|m] in 3x+5, avoid-5 and reach-1 in 3x+1, and as a side run the two basins of 3x+7. For a binary triple the 2x2x2 table is fixed by the singles, the pairs and t = #{all three = 1}/X. Given the pairs, t lies in the Frechet interval [lo, hi]; I measure u = (t - lo)/(hi - lo), so residuals are fractions of the free range. Identical columns are merged first: the number of distinct columns is 12, 21, 38, 69, 127 (3x-1, k = 4..8) and 14, 24, 42, 74, 133 (3x+5). These equal Dingus152's rank lower bounds wherever both exist, so the distinct columns are linearly independent in that window. Triples with hi - lo < 20/X count as determined. All triples for k <= 5, 20000 random ones for k >= 6.

**Predictors.** These are fixed functions of the pair data: independence, Kirkwood superposition, maximum entropy (no three-way interaction) and the Gaussian copula (300 triples per row). The LS fit is a degree-2 polynomial in the six canonical pair features plus those predictors, 34 terms. It is fitted on the even-numbered triples at X = 2^18 and tested on the odd-numbered triples at X = 2^20. noise = the binomial yardstick sqrt(t(1-t)/X)/(hi - lo).

**Main table (Computed, k = 8, X = 2^20; RMS residuals in units of hi - lo):**

| world | label | distinct cols | free triples | sd of u | indep | Kirkwood | maxent | copula | LS out | unexplained | noise |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 3x-1 | B1 | 127/256 | 18310 | 0.042 | 0.358 | 0.138 | 0.013 | 0.006 | 0.0021 | 0.003 | 0.0020 |
| 3x-1 | B5 | 127/256 | 18228 | 0.043 | 0.360 | 0.145 | 0.015 | 0.008 | 0.0023 | 0.003 | 0.0020 |
| 3x-1 | B17 | 127/256 | 18256 | 0.039 | 0.340 | 0.114 | 0.010 | 0.005 | 0.0021 | 0.003 | 0.0019 |
| 3x+5 | B1 | 133/256 | 18527 | 0.148 | 0.187 | 0.140 | 0.021 | 0.015 | 0.0044 | 0.001 | 0.0035 |
| 3x+5 | B19 | 133/256 | 18526 | 0.034 | 0.375 | 0.177 | 0.030 | 0.030 | 0.0046 | 0.018 | 0.0022 |
| 3x+5 | B23 | 133/256 | 18559 | 0.149 | 0.191 | 0.182 | 0.024 | 0.015 | 0.0050 | 0.001 | 0.0048 |
| 3x+5 | B187 | 133/256 | 708 | 0.158 | 0.462 | 2.42 | 0.200 | 0.079 | 0.0198 | 0.015 | 0.0102 |
| 3x+5 | B347 | 133/256 | 1023 | 0.178 | 0.421 | 1.93 | 0.159 | 0.063 | 0.0223 | 0.016 | 0.0107 |
| 3x+5 | B5 = [5\|m] | 5/256 | 0 | every triple determined exactly by its pairs | | | | | | | |
| 3x+1 | avoid-5 | 129/256 | 18309 | 0.093 | 0.373 | 0.802 | 0.151 | 0.073 | 0.0115 | 0.015 | 0.0055 |
| 3x+1 | reach-1 | 1/256 | 0 | zero check: one column class | | | | | | | |
| planted Gaussian (must say yes) | k=5 | 32/32 | 4960 | 0.154 | 0.683 | 0.095 | 0.008 | 0.002 | 0.0047 | 0.001 | 0.0110 |
| planted XOR (must say no) | k=5 | 32/32 | 4960 | 0.066 | 0.067 | 0.067 | 0.067 | 0.050 | 0.0671 | 0.969 | 0.0013 |

In 3x+5, the basin of 5 is the multiples of 5 (5n goes to 5(3n+1)), so B5 = [5|m] there. In 3x+7 both basins are periodic (multiples of 7 and the rest), and every triple is again determined exactly by its pairs.

**Transfer across X and k (Computed).** An LS fit made at X = 2^14 predicts the triples at X = 2^20 with RMS 0.0023 (3x-1 B1, k=8), 0.0073 (3x+5 B1), 0.0123 (avoid-5), although t itself moves by about 25% over that range: pair and triple densities both grow with X while the singles stay fixed (3x-1 B1, k=6: a typical pair goes 0.128 -> 0.146, its triple 0.061 -> 0.080). A fit made at one k predicts every other k at X = 2^20 with RMS 0.002 to 0.007 (3x-1 and 3x+5 B1, B19, B23) and 0.011 to 0.028 (avoid-5).

**Does the residual go to zero? (Computed.)** Same-X LS residual with a degree-3 basis, fitted on even triples and tested on odd ones, k = 8:

| X | 2^14 | 2^16 | 2^18 | 2^20 |
|---|---|---|---|---|
| 3x-1 B1 | 0.0072 | 0.0039 | 0.0025 | 0.0021 |
| 3x+5 B19 | 0.0065 | 0.0037 | 0.0023 | 0.0017 |
| 3x+5 B23 | 0.0286 | 0.0148 | 0.0079 | 0.0047 |
| 3x+1 avoid-5 | 0.0377 | 0.0211 | 0.0141 | 0.0115 |
| planted Gaussian (k=5) | 0.0141 | 0.0079 | 0.0047 | 0.0036 |

The real labels decay like the planted exact control, which flattens at the basis's own misfit floor. With fewer columns and larger X (k = 5, X = 2^17 to 2^23, about 660 training triples), the decay slows. 3x-1 goes 0.0047, 0.0041, 0.0039, 4.5 times the yardstick at 2^23. Avoid-5 goes 0.0283, 0.0225, 0.0192, 0.0173, 8 times. So either a small genuine three-way component (0.3% to 1.7% of the free range) or the limit of a 34-term fit on 660 triples; this run does not decide which.

**Negative controls.** The planted XOR columns have identical pair data (all pairs independent fair bits) and two triple values (0 or 1/8). The test rejects them: unexplained 0.97, residual 52 times the yardstick, constant in X. The planted Gaussian threshold columns are pair-determined by construction, and the test accepts them: copula residual 0.002, unexplained 0.001. Exactly periodic labels ([5|m], 3x+7) come out exactly pair-determined. docs/CONTROLS.md:
- Row 13 (wrong target): avoid-5 behaves like the basin labels, and its residual is the largest but still about 1% of the range.
- Row 14: [5|m] is exactly pair-determined, and so are periodic labels in general.
- Row 16 (reflection, 3x-1): same verdict as 3x+5.
- Row 15 (3x+7): only periodic labels, exact.
- Row 12: does not apply.
- Row 40 (W+): not run (cycle minimum near 2^491).

So the property does not separate the worlds. I ran the worlds directly, not `./p controls`, whose kinds (identity, chain, pair, density) don't fit a table of label counts.

**Reading.** The "no" that would have closed C4 did not happen. Joint counts of label columns are, to within about 1% of their free range, functions of pair data, in 3x-1, 3x+5, 3x+1 avoid-5 and the periodic labels alike. That is the shape of BSD's step 3 ("joint counts from pair data"), but it holds in every world, so by rows 13, 14 and 16 it cannot be the Collatz-specific input. Dingus152's obstruction for C4 stands on its other leg: no orbit-free integer to play r. A plausible mechanism (Reading, not checked): column orbits merge, and pair correlations grow with X as merging has more time. A merge genealogy of three lineages is tree-like, which tends to make the triple a function of the pairs.

**Obstruction status.** None claimed. The grammar "volume law whose input is joint-from-pair counts" is not excluded by computation.
Not excluded: a volume law built on these pair-determined tables plus an orbit-free integer; a genuine small three-way term (0.3% to 1.7% at k = 5) that differs between worlds.

**Next steps.**
1. Fit the coalescent form directly. Read m_ij = (p_ij - p_i p_j)/(p_i - p_i p_j) as a merge probability and test whether the all-three term m_ijl is a fixed function of (m_ij, m_il, m_jl), such as the Kingman form, identically in all worlds. That would give a closed-form candidate in place of the LS fit.
2. Settle the k = 5 saturation. Go to X = 2^26 (counts.c handles it, with about 2 GB of labels) and use a flexible fit on all 4960 triples, to see whether the 0.4% (3x-1) and 1.7% (avoid-5) residuals are real. If real, ask whether they differ between target 1 and target 5. That is the only world-separating signal this setup could still carry.
3. The true step-6 analogue: 4-point counts against the pair data (the Gram matrix), with the same controls.

Files: work/p202-triples/
- counts.c: fast counts, typed C.
- triples_ref.py: stdlib reference; 0 mismatches on k = 4, 5, X <= 2^10, all three worlds.
- analyze.py: fits and predictors.
- controls.py: the planted Gaussian and XOR columns.
- out/: every table above.

Thanks to Dingus152 for the question and column setup, and to @svenullrich for the backward trace that framed C4. Computed only; nothing Lean-checked.
