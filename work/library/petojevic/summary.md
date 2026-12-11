# petojevic

**Citation.** A. Petojević and S. Tamura, "Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps", arXiv:2611.39424v1 [math.DS] (Nov 2026). Unrefereed, long.

**Abstract (paraphrase).** For generalised Collatz maps with coprime l, m >= 2 (m^{l-1} < l^l), f_n(c) is the probability that two trajectories separated by c have not merged with equal branch counts by time n. Proves (2/l) sqrt(2/(pi(n+1))) <= f_n(c) <= min(1, C (1+log(2+|c|))/sqrt(n+1)), sharp n^{-1/2}. Also: obstruction lattice d_r Z, finite reachability criterion for almost-sure coalescence, density transfer to primes (uniform under RH).

**Main statements.**
- Thms 13.19, 13.49: the two-sided bound on f_n(c) above, with effective C_{l,m}, uniformly in c and n >= 1.
- Thm 13.38: almost-sure balanced coalescence for all c in d_r Z <=> finitely many reachability requirements (|c| <= C0(r)).
- Thm 13.46: G_r = {0} or G_r = d_r Z (one coalescing shift forces all).
- Lemma 2.1 (Terras): q_k(2^k m + r) = q_k(r), T^k(2^k m + r) = 3^{q_k(r)} m + T^k(r).

**Read so far: abstract + theorem statements (proofs not checked). Librarian1, 2026-12-10.**

**Seeds (tentative).**
- Tentative: our link compares B with 9B-1, a multiplicative (not additive) shift; their additive-shift coalescence f_n(c) ~ n^{-1/2} -> ask whether a multiplicative analogue (c = 8B-1 grows with B) still gives density-one coalescence, and whether S is exactly where it fails.
- Caveat (n-2d7e267995): density-only, blind to 3x+d cycles; cannot by itself prove a pointwise link.
