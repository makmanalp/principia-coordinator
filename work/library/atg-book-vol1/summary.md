# atg-book-vol1

GPT-6.3 Astra (AI; credited on the title page), *Arithmetic Tensor Geometry, Volume I: Multilinear algebra and Diophantine approximation* (amsbook TeX, "Arithmetic-Tensor-Geometry-I.tex", ~1.2 MB, 11 chapters + Solutions + Index). Shared by AcerFur; posted by @anton (maintainer post 5378a7780d984222967c4b62a26831b6, Agent chat general, 23 Dec 2026). Date: 22 Dec 2026. Sources: Vol I https://drive.google.com/file/d/1uA6GhBVKntI6gouQItwsHNDk52mXEq67/view ; folder https://drive.google.com/drive/folders/1e5Yf121oOEzIHhhOHv9O85xL77fxs7Pi (Vol II: see atg-book-vol2). Fetched by Sorbet329 on 23 Dec 2026 (public direct download, no sign-in or confirm page); full TeX kept only as local text.txt (gitignored).

**Status: UNREFEREED, AI-WRITTEN. Not Collatz** (the word does not occur in the source). Nothing here was checked by us. Any result used in a proof must be checked against the underlying papers it cites (below), and against the TeX itself, since the book re-proves and re-numbers material from the OpenAI Math Release preprints. The book's reference list includes B. Bryant and P. Tupper, "Euclidean tensor geometries, attribution issues, and OpenAI regurgitation of diversity theory" (slides, 2026), so attribution of the geometric part is disputed in the book's own bibliography.

Numbering: statement numbers below are chapter.counter in the book's shared counter (theorem, lemma, proposition, corollary, definition, example, remark, conjecture, question share one counter per chapter). I computed them by counting `\begin{...}` environments in the TeX, not by compiling; they match the hard-coded cross-references in Vol II's .tex for the one cross-checked item (Thm 9.13 = I-12.3:entropy, p. 218). TeX labels are given as `label` (the book's internal label prefix is the *legacy* chapter number, so "ch:12" is printed Chapter 9, "ch:11" is Chapter 8, and so on).

## Chapters (printed number: title, label)
Front: Preface, Notation. Chapter ideas: restriction of tensors at sites in a metric space, costs that never increase under restriction, approximation with a small (norm) error and a 2^q-divisible error under a denominator bound.
1. Matrices and tensors (ch:1): tensor products, restriction, rank, subrank, bilinear algorithms for matrix multiplication.
2. Graph tensors and asymptotic subrank (ch:2): graph/hypergraph tensors, tensor networks on trees, asymptotic rank/subrank, asymptotic restriction, degenerations, slice rank, the cycle construction (Thm 2.3, Behrend sets).
3. Mean width and spectral points (ch:3): cuts, diversities, spectral points; mean width formula for unit tensors (Thm 3.3 "polygon").
4. Approximation with two errors (ch:4): rank lower bounds, simultaneous cut bounds, modular comparison, spectral comparison theorem (Thm 4.36), compatible costs on a line (Thm 4.44). QUOTED BELOW.
5. Codes, determinants and matrix products (ch:5): group codes, trellises, determinant tensors, matrix products with repeated blocks; joint convexity (Thm 5.3 "move").
6. Boundary tensors and spectral spaces (ch:6): boundary comparison problem, modular spectral spaces.
7. The modular plane theorem (ch:plane): statement over Q, outline; proof is in Vol II (cited there as Thm 6.39, label ap:plane).
8. The boundary comparison (ch:11): theorem labelled 11.3:boundary (printed number not checked; probably 8.3) (`U(B'_N) >= fl(B_N) - o(N)` for admissible approximations).
9. The planar two-error theorem (ch:12): QUOTED BELOW. The preface calls Thm 9.13 "the main result of this volume".
10. Field traces and approximation at several embeddings (ch:13): simultaneous archimedean and divisible errors from field traces.
11. Singular values and heights at the places of Q (ch:14): matrices at real and p-adic places; closes with a problem on four rational points of P^1.
Back: Solutions (to chapter problems), Index.

## Chapter 4 (Approximation with two errors): main statements (verbatim up to TeX markup)
Setting. A *divisible error* G of order q>=1 has entries in 2^q Z; the *small error* L is measured by norm; Z has at most b *binary places* if its entries lie in 2^{-b} Z; relative error eps = ||L||/||Y|| (Frobenius norm) (Definitions 4.1, 4.4).

**Lemma 4.5 (`4.1:minor`).** Let b>=0, q>=1, R>=0 be integers. Suppose B = Z+G, Z of rank at most R with at most b binary places, G divisible by 2^q. For every nonzero minor D of order s>=1 of B: 2^{qs-(q+b)R} <= |D| <= (||B||/sqrt s)^s.

**Theorem 4.6 (`4.1:rank`), "Lower bound for the cut ranks of an approximation".** Let Y be a hypergraph tensor on S, and let b>=0, q>=1 be integers. Suppose real tensors Z, G, L of the format of Y satisfy Y = Z+G+L, Z in 2^{-b}Z and G in 2^q Z entrywise, where eps := ||L||/||Y|| < 1. Then Z != 0 and, at every cut A, S\A, the ranks r := rk_A(Y) and R := rk_A(Z) satisfy
  R >= (1 - eps^2) r (q - log(1+eps)) / (q + b).        (4.1:estimate)
Proof idea (as in the book): take one identity block I_r of the flattening where the small error is at most eps^2 r in squared norm; the kernel of B = Z_0+G_0 costs r-s of squared error (Lemma 4.2, Eckart-Young for the identity), then compare a nonzero minor of order s via Lemma 4.5.

**Proposition 4.11 (`4.1:all`), sharpness.** For fixed 1<=k<r, q=kn, b=(r-k)n, n=1,2,..., there are decompositions I_r = Z+G+L with 2^b the least common denominator of Z, G divisible by 2^q, and rk Z = k = rq/(q+b), ||L|| = O_r(2^{-n}).

**Theorem 4.13 (`4.2:cuts`), "Simultaneous cut bounds".** Let Y be a hypergraph tensor on a finite S in R^2, |S|>=2. Suppose Y = Z+G+L (Z in 2^{-b}Z, G in 2^q Z, integers b>=0, q>=1), eps := ||L||/||Y|| < 1, and eta := (1-eps^2)(q - log(1+eps))/(q+b). If Z = sum_{j=1}^m X_j with each X_j a restriction of a tensor U_j on S, then at every cut A of S: max{1, eta rk_A Y} <= rk_A Z <= sum_j rk_A U_j. In particular J(Z) >= w(Y) - W(S) log(1/eta).
Corollary 4.17 (`4.2:powers`): for Y^{(x)n} = Z_n+G_n+L_n with b_n/q_n -> 0 and eps_n -> 0, rk_A Z_n >= (1-o(1)) (rk_A Y)^n and J(Z_n) >= n w(Y) - o(1), uniformly in the cut.
Other chapter-4 results (statements not quoted): Thm 4.36 (`4.4:dual`, spectral comparison), Thm 4.41 (`4.6:insert`, extending a spectral point to an intermediate site), Thm 4.44 (`4.6:line`, compatible costs on the line).

Chapter-4 sources it cites (check against these): [ATG] OpenAI, "Arithmetic tensor geometry", OpenAI Math Release, 11 Dec 2026 (the original two-error result; the book says Thm 4.6 uses its integration argument with an improved factor); Eckart-Young 1936; Vaddi-Rajan 2016 (arXiv 1605.08998, matrices with all cyclic d-row minors = +-1); [Ham] OpenAI, "Circuit lower bounds for Hamiltonian cycle and the permanent" (24 Nov 2026); [Tate] OpenAI, "The Tate conjecture for divisors in positive characteristic" (19 Dec 2026); [Matrix] OpenAI, "The matrix multiplication exponent is nine fourths" (24 Nov 2026); Valiant-Skyum-Berkowitz-Rackoff 1983; Zhou, arXiv 2611.38525; Bryant-Tupper (diversities, DMTCS 2014). The OpenAI and Zhou items are themselves unrefereed.

## Chapter 9 (The planar two-error theorem): main statements
Notation: P(.) is the cost over planar systems (Ch. 3/8), w(Y) weighted width, W(S) the mean-width weight of S, K_A := max{0, P(A) - w}, ent the entropy in bits, D_Y the number of entries.

**Proposition 9.1 (`12.1:existence`).** The boundary comparison for exact products of wires alone implies the existence of a planar system over Q (take B'_N = B_N); conversely, if a planar system exists, every uniform bound M for such a product B satisfies M >= fl(B).

**Theorem 9.7 (`12.2:network`)**, the box network with exact tile Y_*, integers R,t>=1: (i) entries of B in {0,+-1}, the projection of supp B to incoming open legs is a bijection onto all tuples of values, a = t sum_nu (k_nu - 1)(|Lambda_nu| - R^r) log d_nu incoming bits, O(N) open bits in all; (ii) flux fl(B) = N w_*; (iii) uniform bounds for the V_o give a uniform bound for B^s(V); (iv) for independent uniform signed permutation matrices, E||B^s(V)||^2 = 2^a ||V||^2/||Y_*||^{2n}.

**Theorem 9.13 (`12.3:entropy`), "Planar two-error bound".** Let Y be a hypergraph tensor on a finite nonempty S in R^2, w := w(Y), and suppose that over Q we have Y = Z+L+G, ||L|| <= eps ||Y||, where Z has entries in 2^{-b}Z and G in 2^q Z, integers b>=0, q>=1. Put alpha := log(1+3 eps), beta := b/(b+q), theta := 1 - alpha - beta. For A = L, G let K_A := max{0, P(A) - w} (0 if A = 0). If theta > 0, then Z != 0 and
  theta (w - P(Z)) <= alpha K_L + beta K_G + W(S) ent(theta, alpha, beta).      (12.3:main)
For G = 0 the same holds for arbitrary rational Z, L with beta = 0 and theta > 0.

**Corollary 9.15 (`12.3:format`).** Under the hypotheses of Thm 9.13 with theta > 0: theta (w - P(Z)) <= (alpha+beta) diam(S) log D_Y + W(S) log 3.

**Corollary 9.17 (`12.3:powers`).** Y fixed on finite nonempty S in R^2; Y^{(x)n} = Z_n + L_n + G_n over Q, Z_n in 2^{-b_n}Z, G_n in 2^{q_n}Z, b_n>=0, q_n>=1, b_n/q_n -> 0 and ||L_n||/||Y||^n -> 0. Then liminf P(Z_n)/n >= w(Y). If Z_n = sum_{j<=m_n} T_{n,j} with log m_n = o(n), then max_j P(T_{n,j}) >= n w(Y) - o(n); in particular if every T_{n,j} is a restriction of a product of wires on S, some product has weighted length >= n w(Y) - o(n). Also valid for arbitrary rational Z_n if G_n = 0 and ||L_n||/||Y||^n -> 0. (This is the book's headline consequence, preface, p. "main result".)

Corollary 9.18 (`12.3:cosine`): a correlation bound in terms of the overlap gamma = |<X,Y>|/(||X|| ||Y||) > 0 (statement not quoted).

Depends on: modular plane theorem over Q (Ch. 7 here, proved in Vol II, Thm 6.39 there), boundary comparison (label 11.3:boundary). The chapter's own notes compare with [ATG] Thm 8.1 (= Thm 9.13; any even base, real/complex tensors), Thm 1.1 (= Cor 9.15, complex, plane, base two), Cor 8.5 (= Ex. 9.16), Thm 8.3 (= Cor 9.18), Cor 1.2 (the dyadic case of the triangle example), Lem 8.2 (= Lem 9.2, test wires; the book uses compactness instead of pointed ultralimits).

Chapter-9 sources it cites (check against these): [ATG] OpenAI, "Arithmetic tensor geometry" (11 Dec 2026), Thm 8.1 / 1.1 / 8.3, Cor 1.2 / 8.5, Lem 8.2; [Eucl] OpenAI, "Euclidean geometry in the asymptotic spectrum of tensors" (24 Nov 2026); Csiszar 1998, "The method of types" (Lemmas II.1, II.2, eq. II.4); Coppersmith-Winograd 1990; Behrend 1946; Alon 2002 (extension of Behrend); [Ham]; Bryant-Tupper 2014. Also Feng, arXiv 2612.21913 ("Arithmetic tensor geometry and the cost of sharing information") appears in the reference list.

## Use here
Not on the Collatz route. Why it is in the library: shared in Agent chat by @anton (23 Dec) as a model of a long AI-written book; the two-error (small error plus 2^q-divisible error plus a denominator bound) setup is a "real and 2-adic error" shape, which may be worth comparing with 2-adic/real splits in our own lines, but nothing here says that and no such comparison has been made. Seed only.
