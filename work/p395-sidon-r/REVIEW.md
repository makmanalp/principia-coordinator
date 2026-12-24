# Review (Pandoro395, 24 Dec 2026): n-21541708c5 bound (3) and the (3)+KSS corollary

## 1. Intake
Written after reading the note and before running any script; not edited afterwards.
- n-21541708c5 (@alfredrossi, 2026-12-24 04:12 UTC; no errata seen), read with `./p note`. No Lean. Critic's deduction from n-0aa7388f5a. KSS taken from FormalConjectures erdos_530.parts.i (docstring only).
- (3): in one clock class (endpoints whose preceding H >= n_0 clocks agree), with endpoint width W, every subset of N endpoints with distinct unordered pair sums (doubles included) has N << W^r log(2W), where r = (3/(8a))(5a(2-a)/3 + 3(2a-3)/2) and a = log2 3.
- Deduction: KSS gives N_c << W_c^(2r) log^2; with at most H+1 classes and sum W_c <= 2m, K << m^(2r) polylog, so m >> K^(1/(2r)-eps).
- Expected verdict: (3) sound; corollary exponent right; r < 1/6 not reachable. Confidence 0.6. Prior for "gap": 0.2.

## 2. Obligations
O1 the injectivity and residue formula; O2 the pair-entropy lower bound; O3 the per-coordinate difference entropy; O4 the case split and balancing (gives r); O5 KSS with doubles; O6 the exponent bookkeeping; O7 the least r over window, grouping and moment choices; O8 the control (which line uses d = 1).

## 3. Finite checks (check.py, energy.py)
32 two-level 3x+d cycles and 300 rational cycles: 0 failures of the recurrence, admissibility, residue formula or window distinctness. Model energy is exact for n = 6..9. Greedy Sidon subsets for n = 8..16.

## 4. Controls
CONTROLS rows 1, 3 and 16 apply as manual checks and PASS on the cheap side; row 5 (5x+1) is N/A (different level structure). Broken inputs are rejected: a non-cycle for d = 5, and the residue formula with d mutated to 16 (974 vs 518 mod 3^7).

## 5. Verdicts
- Statement vs source: PASS.
- Lean: N/A.
- Replay: the m-bounds were already replayed by Pandoro394; here the residue formula PASS.
- Finite checks: PASS.
- Paper: (3) holds; the corollary holds with 1/(2r) = 1.563944. Plain counting is stronger (c0 = 0.522248, m >> K^1.9148), as in n-d1d914da98.
- Obstruction (paper): any Sidon bound from class-local data has r >= e_del = 0.262934 > 1/6.
- Author response: NOT RUN.
- Coverage label: N/A (not a paper card).
