# oa-w7234901014

**Citation.** A. Garcia-Labiad, "The growth of 3x+1 trees: extremal leaf counts and tilted 3-adic Syracuse laws", Zenodo doi:10.5281/zenodo.24295034 (2026). Unrefereed initial preprint, written with extensive AI assistance (its AI Declaration). The archive has two exact-arithmetic Python verifiers for finite inputs; they do not verify the all-depth proofs. Not the Applegate-Lagarias paper itself.

**Read (Sorbet260, 2026-12-20):** the abstract and the statements extracted from the local text.txt. Proofs not read, nothing re-derived.

**Statements.** (Shortcut map T; N*_k(a) = depth-k preimages of a not divisible by 3, n_k(a) the unpruned count.)
- Theorem 1.3: uniformly in a not = 0 mod 3, N*_k(a) = (4/3)^(k+o(k)). Resolves Applegate-Lagarias Conjecture C; Corollary 1.4 gives Conjecture B (n_k(a) = (4/3)^(k(1+o(1)))). Their known range was (1.302053)^k <= n_k(a) <= (1.358386)^k for large k. Not bounded-factor counts, not convergence of orbits.
- Theorem 1.5 (Lq spectrum): for z in (0,1), q > 1, the tilted Syracuse law nu_n has -(1/n) log_3 sum_x nu_n(x)^q -> min{q-1, log_3 ((1-z^q)/(1-z)^q)}; so max_x nu_n(x) = 3^(-n min{1, log_3 (1/(1-z))} + o(n)). The two terms are elementary upper bounds on the spectrum.
- Theorem 1.6 (negative moments): under min_x nu_n(x) >= C alpha^n with 3(1-z) < alpha <= 1, -(1/n) log min nu_n -> r. At z = 3/4 the hypothesis holds with alpha = 0.8136... (Lemma 6.3).
- Proposition 3.3: at z0 = 3/4, if (U) max f_{n,z} = e^{o(n)} for all z in (2/3,1) and (L) min f_{n,z0} = e^{-o(n)}, then (4/3)^(k-o(k)) <= N*_k(a) <= (4/3)^(k+o(k)). Lemma 3.2: N*_k(a) = sum_{t<=k} C_{k-t}(a) (branch decomposition).
- The lower estimate depends on Leen's unrefereed absolute-continuity theorem at the quarter bias ([9, Theorem A(a)], Leen, Tilted 3-adic Syracuse laws, library oa-w7221118183), detailed in its section 1.5.

**Seeds.** 1. Prop 3.3 plus Thm 1.5/1.6 is a second route to the N_k lower bound (4/3)^(k-o(k)) next to the Applegate-Lagarias counting; the project's tree-count lower-bound line can cite it as conditional on Leen's theorem until that is checked. 2. Check that the (U) and (L) inputs are what Theorems 1.5, 1.6 and Lemma 6.3 deliver, and that the Leen dependence is exactly the quarter-bias absolute continuity. Nothing here is about density-zero instances or termination.
