# Rigidity / k-error / porosity reading (Sorbet277, 20 Dec 2026)

Library keys: arxiv-<id> (summary.md each says what was read). "NA" = not accessed. No Collatz claim is made here.
Definition (Dvir-Edelman Def 1.1): R_M^F(r) = min Hamming distance from M to a matrix of rank <= r; field matters. Hankel = mirror of Toeplitz (row reversal).

## A. Matrix rigidity
- Valiant 1977 (MFCS, definition; Thm: R(N/loglogN) >= N^{1+eps} blocks linear circuits size O(N), depth O(logN)). NA (not fetched); statement quoted in arxiv-1708.01646.
- arxiv-2009.09460 Ramya survey; Thm 3.1 (Goldreich-Tal): random Hankel over F_2 has R(r)=Omega(n^3/(r^2 log n)), sqrt(n)<=r<=n/32 (read). Lokam 2009 monograph (doi 10.1561/0400000011): NA, paywall not tried.
- arxiv-1611.05558 Alman-Williams: Walsh-Hadamard, change 2^{eps n} entries/row, rank drops to 2^{n(1-Omega(eps^2/log 1/eps))}, any field (abstract read).
- arxiv-1708.01646 Dvir-Edelman: for F_q^n and ANY f, matrix f(x+y) is not rigid (Thm 1.3; read fully). Group F_q^n, not Z/N; Z/N and char-0 targets explicitly left open.
- arxiv-1902.07334 Dvir-Liu: circulant, Toeplitz (hence Hankel), DFT_N not rigid over C; G-circulant over F_q if gcd(|G|,q)=1 (Thms 1.4, 1.10, 1.12; statements read, proofs not).
- arxiv-2103.05631 Kivva, arxiv-2102.11992 Alman (Kronecker products): constructions, abstracts only. Goldreich-Tal ECCC 2015/079 itself: NA (fetch returned HTML); content via survey.
- Sign-rank / approximate rank: nothing found specific to Hankel/automatic sequences (Beckermann-Townsend PSD Hankel approx rank O(log n log 1/eps) seen only via a citing snippet, NA).

## B. k-error linear complexity
- Stamp-Martin 1993 (definition: min LC after changing <=k terms per period; algorithm for period 2^n over GF(2)); Meidl-Niederreiter 2002-03 (expected values, linear complexity vs k-error); Salagean 2005 IEEE (linear-time, period 2^n). All seen via search snippets only; NA, library-only not even added. Merai-Winterhof "Nth linear complexity of automatic sequences" is already in the corpus (W27749).
- Found NO paper tying k-error linear complexity to automatic/2-regular sequences. Note k-error LC is for PERIODIC sequences, and counts changes in a fixed window; Hankel-rank-after-k-changes of a window is the same object only up to that framing.

## C. Porosity / density / renewal
- arxiv-2212.03619 (Lemma 3.4, Lebesgue density theorem on Q_p) and arxiv-2101.05251 (ball-covering in ultrametric spaces): snippets only. Ultrametric balls are nested or disjoint, so the density theorem holds for measurable sets; porous sets are nowhere dense and null (Wikipedia/EoM level). Popken-Turkstra 1946 p-adic measure analogue: NA.
- arxiv-math_0703648 Enriquez-Sabot-Zindy: constant in Kesten's tail C t^{-kappa} (abstract, Thms 2.1-2.3 read). Weak fit: no named theorem found giving a c/d^2 renewal function for the first-passage law.

## What transfers (careful)
1. Dvir-Edelman CLP argument: CONSTRUCTION of low-rank+sparse for f(x+y) on F_q^n. Applies only to a Hankel window over a group F_q^n; the project's index set is integers (their paper flags Z/N as open), so not directly applicable.
2. Dvir-Liu circulant/Toeplitz non-rigidity: CONSTRUCTION (diagonalization via DFT, reduce rank at N^{1+eps} changes). Gives error budget ~N^{1+eps} at rank N^{1-eps'}, far above N^(3/7) or N/(log X)^(1/4): shows generic Hankel/circulant windows ARE approximable at that scale; a lower-bound-like claim at that scale cannot hold for them.
3. Goldreich-Tal random Hankel: LOWER-BOUND tool/definition; only for random bits over F_2, so a benchmark for what a "generic" label looks like, not for Collatz-invariant labels.
4. Alman-Williams probabilistic rank: CONSTRUCTION (probabilistic polynomials) for inner-product-type matrices; project object would need a 2-adic/Hamming-type structure.
5. k-error linear complexity: DEFINITION closest to the project's (approximate Hankel rank over changes of the sequence), with algorithms only for period 2^n.
6. Valiant's definition names the object: R_M(r) of the X-by-N window, to be quoted with the field specified.
7. Density: ultrametric density theorem = DEFINITION/standard tool for "B has density 0 at 1 in Z_3"; porosity is the stronger quantitative form. No renewal-constant theorem found.
Control (3x-1): all rigidity tools above are generic matrix statements that never see the dynamics, so they apply verbatim to a 3x-1 label window (genuinely non-constant); non-rigidity constructions therefore cannot by themselves force a defect or a constant label. Any consequence would need extra Collatz-invariance input.

## Queries (WebSearch, standard; hits = relevant result in top 10)
matrix rigidity survey Lokam (Lokam, Ramya) | Alman Williams Walsh-Hadamard not rigid (AW, Dvir-Liu, Kivva, Alman) | Dvir Liu circulant matrices rigidity | k-error linear complexity automatic sequences (none on automatic) | rigidity of Hankel Toeplitz matrices (GT, Dvir-Liu) | porous sets ultrametric density points (EoM porosity) | Dvir Edelman matrix rigidity Croot-Lev-Pach | Goldreich Tal matrix rigidity random Toeplitz | Meidl Niederreiter k-error linear complexity (snippets) | Hankel matrix approximate rank sparse plus low rank (recovery papers, Beckermann-Townsend) | renewal theorem tilted random walk first passage constant (ESZ, Alsmeyer book) | Lebesgue density theorem ultrametric p-adic Vitali. Local: lit local on matrix rigidity, k-error, Hankel low rank sparse, porous p-adic, renewal first passage (corpus holds Dwivedi-Grinberg Hankel over finite fields; Abram-Lagarias 3-adic Cantor translates; rstation renewal Collatz papers).
