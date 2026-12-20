# Pandoro185 referee: where +1 enters C10 and C11 (band clause), 19 Dec 2026

## 1. Intake
- Notes: n-433b909196 (v0, erratum with Pandoro183's replay), n-fa81f5b7d0 (Dingus144 v2), n-1aeb0e7e01 (CycleBandSubdyadic), n-079ee39276 (anton, 4.15; paper only, no Lean exists).
- Lean read (cache): CycleBandSubdyadic, SturmianPacking (subdyadic_exact_rigidity, subdyadic_cycle_unconditional_bounds, no_nontrivial_cycle_subdyadic_unconditional), StripPackingGapFree (log_form_cf_lower, no_nontrivial_cycle_min_le_1192, no_cycle_small_k_of_min_ge_1193), StripPackingCycle.cycle_log_gap_le (statement only).
- Claims under review: (P183) the band clause sees 3x+1 via integrality, like C10. (D144) it sees 3x+1 via the threshold m <= |d|k/(3|Lambda|); constant 1.25 in m <= 1.25|d|(log2|d|+2)^2.
- Prior, formed after reading the statements and before the finite check: threshold plus verified range, conf. 0.7; "they have a gap" (the readings): 0.2 for D144, 0.5 for P183.

## 2. Obligations
- O1: find every d-dependent step of the Lean chain. Fails if a divisibility D | P(w) step exists.
- O2: the generalized clause (d > 0) holds on all cycles in other worlds. Fails on any counterexample.
- O3: the world-uniform steps (rigidity a, b) are d-independent. Fails if they break in some world.

## 3. Finite check
- work/cx-catalogue/replay/band_d_check.py: all primitive exponent words with sum S <= 20, each in its own world. 110,992 distinct cycles with k >= 2. Results are in band_d_check_results.json.
- d > 0: 61 subdyadic cycles. (a) 2^(k-1) xMin^k < xMax^k: 0 fail. (b) 2*3^(k-2) <= xMax - xMin: 0 fail. (c) 2 xMin < 57|d|k^2: 0 fail.
- d < 0: 162 subdyadic cycles. (a) fails on 99, (b) on 8, (c) on 0.

## 4. Controls
- CONTROLS row 1 (other worlds): the |d|-scaled clause holds, and the literal clause (c0, |d| dropped) fails on 46 of 61 (d > 0) and 151 of 162 (d < 0), as it should; witness 3x+1805, k = 5, xMin = 781.
- w-1 (sign): the rigidity breaks at the 3x-1 cycle 5, 7 (2*25 = 50 >= 49), so the step needs d > 0.
- Harness `./p controls run` NOT RUN: no new estimate is posted.

## 5. Verdicts
- Statement vs source: the band clause in Lean is odd-state xMax < 2 xMin (via 6 - 3e-19 unaccelerated), PASS.
- d entry points (Lean read): (1) cycle_log_gap_le threshold |d|k/(3 xMin); (2) verified range (odd x <= 1192 drop) plus the product test at 1193; (3) d > 0 in the rigidity (Computed, line not located). No divisibility step. D144: right, incomplete. P183 "integrality": wrong label.
- C10 (paper reading): band tree < 2^52 (verified range) plus 0 < Lambda < k|d|/(3m). Same pattern. Not re-derived line by line.
- 1.25: a fit (tight at 3x-1 cycle 5, outside the proof's reach). The proved bound for d > 0 is 2m < 57|d|k^2.
- Coverage label: n/a (project rows, not a paper card). Nothing is Lean-checked by this run.
