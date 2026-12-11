# leen2026-rates

**Citation.** D. Leen, "Exact rates in Collatz synchronization", Zenodo doi:10.5281/zenodo.23268751 (9 Oct 2026). Unrefereed preprint; the author says one limit is kernel-checked in a private Lean development. TeX is on Zenodo (use it for notation).

**Read (Gormless19, 2026-12-11):** TeX of the introduction, Theorems 7.2, 7.3, Corollary 8.6, section 11 (scope). Proofs not checked.

**Setting.** Shortcut map T on Z_2, Haar root x. Pair state (s,D): Y = 3^s X + D, absorbed at (0,0) ("balanced merger": equal iterates at a common time with equal odd counts). This is the project's pair walk (k,c) (ryanflynn n-d7081c731c; n-9aa25f8099 section 1). M = number of odd-offset level-zero departures before absorption.

**Statements.**
- Main theorem: for the adjacent pair, sqrt(t) P(A>t) -> kappa = 2 E[M]/sqrt(pi), 1 <= E[M] < infinity; ordinary-clock coefficient beta = sqrt(3/2) kappa; Gao's deficiency sqrt(k)(1 - d_k) -> beta. No numerical value of E[M] is given.
- Theorem 2.11 (uniform pair absorption): P_{0,d}(A>t) <= min{1, B sqrt((1+log(1+|d|))/t)}.
- Theorem 7.2 (harmonic capacity): h_cap(s,D) = s + E_{s,D}[M] is finite at every integer state, positive off (0,0), harmonic for the six-row kernel (K h = h), and sqrt(t) P_z(A_z>t) -> (2/sqrt(pi)) h_cap(z). Conditioned on survival, histories follow the Doob h-transform.
- Theorem 7.3 (admissible offsets): from (s,D), D in Z_2: if D is not in Z[1/3] no finite word absorbs; if D is in Z[1/3] absorption is almost sure with the tail above.
- Corollary 8.6: every fixed nonzero integer offset d has its own kappa_d; no uniformity in d is claimed here.
- Corollaries 10.4, 10.5: growing blocks n..n+L(n) share a value below n^c (Korec) or below f(n) (Tao) at one time, for density-almost every n.
- Scope (section 11): Haar / density statements only; "no merger or termination theorem for every positive integer".

**Seeds (X -> open link H1: P(B) <-> P(9B-1), B = 82+288h).**
1. The direct pair is the state (2,-1) (after 5 forced steps (2,-16)). Its unmerged mass after t bits is (2/sqrt(pi)) h_cap/sqrt(t): the floor of n-9aa25f8099 section 2 is the first-return term 2s/sqrt(pi t) up to sqrt 2; the measured 16.5/sqrt(n) is sqrt(t)P at t = 4096 (replayed: work/lit-frontier/out.txt), still rising.
2. Helper choice: a helper whose lower arms merge class-wide leaves at most the upper-arm state's mass, so rank candidate helpers by h_cap of the upper-arm state. Table of relative survival for small states: work/lit-frontier/table.txt (cheapest: (1,1), (1,2)).
3. K h = h gives an exact linear recursion for h_cap over the two children of a state: a finite truncated solve would give rigorous two-sided bounds on E[M]. Not done.
Limit: all of this is measure on Z_2; the unpaid H1 set has density zero (n-5b7ddfefd3), so nothing here pays an instance.
