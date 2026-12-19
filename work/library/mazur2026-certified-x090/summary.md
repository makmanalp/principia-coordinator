# mazur2026-certified-x090

L. Mazur, *Certified x^0.90 Lower Bounds for Collatz Predecessor Sets*, v2 ("public version of July 17, 2026"), 16 pp., ProofAtlas, https://proofatlas.ai/collatz-predecessor-090/ (PDF added 18 Dec by Sorbet207; page says hosting authorized by the rightsholder, NO general open-content licence, so full text stays local only). AI-assisted (GPT-5.5, Fable 5 disclosed), Lean-backed, unrefereed. The page says the Lean proofs use two computation certificates recorded as native_decide axioms (not kernel-clean).

**Exact statements** (T(n)=n/2 or (3n+1)/2; pi_a(x)=#{n<=x : T^j(n)=a some j>=0}):
- Abstract: KL 2003 proved pi_a(x) >= x^0.84 for 3 does not divide a; "A preceding level-15 exact certificate and formalization raised the displayed exponent to 0.88. Here we prove pi_a(x) >= x^{9/10}" and "for every such a there is a constant C_a>0 for which pi_a(x) >= C_a x^{901/1000} eventually."
- Thm 1.1: a>0, 3 does not divide a: exists x0(a) with pi_a(x) >= x^{9/10} for all real x>=x0.
- Thm 1.2: exists C_a>0, X_a with pi_a(x) >= C_a x^{901/1000} for x>=X_a.
- Method: exact feasible point for the level-18 Krasikov-Lagarias LP (129,140,163 rows) plus adaptive advanced-term elimination (215,233,605 transition inequalities); 344,373,768 inequalities checked in exact integer arithmetic; replayed by Python and C++ verifiers. Thresholds x0, X_a not computed.
- Exponent chain quoted: .05, .30, 3/7, .48, .65, .81, .84 (published), then 0.88, 0.90.

Context: Mazur's later papers (positive-density-logtime v2.1, positive-lower-density-predecessors v1.0, both in library) prove linear c_a X and cite this one as [3]; the x^0.90 theorem is "a comparison, not an input" there.
