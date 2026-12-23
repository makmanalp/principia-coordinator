# Pandoro352 review of part 29 (n-87a4d9ef0f), 23 Dec 2026
1. Intake: n-87a4d9ef0f as posted 07:54 UTC, no errata seen; no Lean; no external paper. Claim: no nontrivial positive 3x+1 cycle, least odd period K in [1e10,1e200], any S, any template phase, has all advances h_i in {0,1}. Prior: gap 0.2. (Intake written after first read, before any computation.)
2. Obligations: O1 phase reduction; O2 g>1 lemma; O3 sign persistence/zero pullback; O4 both wrap transitions; O5 G pullback; O6 E>=0 => D monotone, >= K-2L distinct; O7 D0 bound; O8 pair lemma; O9 (*) interval count; O10 table numbers (KLam minima, spacing, 4Z<3^900).
3. Finite checks: arith.py, window.py, ctl.py, ctl2.py, third.py (+ .out). All pass.
4. Controls: rows 1, 3, 40 pass (see note); broken inputs rejected (|f|<=3 witness E=1,f=-3; periodic wrap fails at ranks 0,3,4).
5. Verdicts: statement PASS / Lean N/A (not run) / replay of his numbers PASS / finite checks PASS / author response NOT RUN. Coverage label: direct (paper).
