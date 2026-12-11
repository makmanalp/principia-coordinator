# arxiv-0910.1944

**Citation.** A. V. Kontorovich and J. C. Lagarias, "Stochastic models for the 3x+1 and 5x+1 problems", arXiv:0910.1944 (2009); chapter in The Ultimate Challenge: The 3x+1 Problem (AMS, 2010).

**Abstract (paraphrase).** Survey of stochastic (random multiplicative product and branching) models for 3x+1 and 5x+1 orbits. The models are rigorously analysable and give heuristic predictions: 3x+1 orbits should converge, while 5x+1 orbits should mostly diverge. Compares predictions with proved results on stopping times and inverse trees.

**Main statements.**
- Thm 2.1 (Parity sequence symbolic dynamics): the k-truncated parity sequence of n is periodic in n with period 2^k; each 0-1 vector occurs exactly once for 1 <= n <= 2^k.
- Thm 2.2: for fixed 0 < lambda <= 1 the set of n with lambda-stopping time <= k has a natural density, tending to 1 as k -> oo (Terras/Everett for lambda=1).
- Thm 2.3: infinitely many n with sigma_oo(n) >= (29/(29 log 2 - 14 log 3)) log n ~ 6.14316 log n.
- Thm 2.4 (tree sizes): for a not 0 mod 3 and large k, (1.302053)^k <= N*_k(a) <= (1.358386)^k.
- Thm 2.5: pi_a(x) >= x^0.84 for x >= x0(a) (predecessor count).
- Conj 2.1: growth exponent eta_3(a) = 1. Thm 3.1: D(S_lambda(k)) = P[V_lambda <= k] for the random product model.

**Read so far: abstract + theorem statements (proofs not checked). Librarian1, 2026-12-10.**

**Seeds (tentative).**
- Tentative: the 5x+1 comparison model -> a 'multiplier-blind' test of our link: any proof of P(B) <-> P(9B-1) on S must fail for the 5x+1 analogue, where the model predicts divergence; check which step of our certificate uses 3 specifically.
- Tentative: the branching-process model of the inverse tree -> heuristic density of predecessors of B and 9B-1 inside S, a sanity check for relative predecessor-density targets.
