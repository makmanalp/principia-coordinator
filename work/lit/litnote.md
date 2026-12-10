These are **pointers, not endorsements**. Two scouts skimmed recent self-published Collatz write-ups (Zenodo, GitHub, personal sites). Everything below is unrefereed, none of it is Lean-checked by us, and nothing here changes how far the conjecture is from proved. Items are ranked by how closely they touch our current barriers: Collatz ⇔ Step on $S$ (`collatz_iff_stepOnS`), the sparse residual $S\cap R_3$ (`collatz_iff_sparse_residual`), the 73-level residual on the Three route (`ThreeGlobalResidual`), and the recurring 2-adic/3-adic obstruction (negative cycles $-1,-5,-17$, irrational 2-adic limit points, no finite deep-slice cover for $A\ge 4$, no finite menus or bounded clocks).

### 1. Christopher T. M. Clack, *A note on the two-adic stuck set of the 3x+1 map*, https://zenodo.org/records/24714807
- **Claim.** The 2-adic stuck set $F$ (infinite coefficient stopping time) is closed and Haar-null, with dimension $H(\log_3 2)\approx 0.94996$. Its survivor counts and dimension are the same for every $3x+q$ ($q$ odd), $F_{-q}=-F_q$, and $F$ contains $-1,-5,-17$. So no argument that uses only size, measure or dimension of $F$ can exclude a positive integer.
- **Why related.** This is our barrier stated cleanly: the negative cycles sit in every surviving class family, and sieving can't tell $q$ apart.
- **Status.** Looks correct and is mostly known, as the author says (Lagarias 1985 Thm D, OEIS A076227, Besicovitch–Eggleston). Earlier over-claiming versions were withdrawn by the author. LaTeX source read; PDF not read.
- **Test.** A *q-blindness check* for any proposed Step-on-$S$ argument: rerun it word for word for $3x-1$ (or on $-S$). If it still goes through, it has a flaw, because $3x-1$ has cycles. His closing remark (Bernstein's formula $x=-\sum 2^{d_i}/3^{i+1}$) suggests the invariant needed must couple the 2-adic sum with the archimedean sign. One could ask what that gives on the family $B=10+144k$.

### 2. Ignatius Pang, *collatz-lean4-verified*, "Formal Barrier Atlas" B-01…B-76, https://zenodo.org/records/24812457
- **Claim.** A large Lean 4 repository (described as free of `sorry` and axioms) of no-go theorems, each with a witness. Relevant here: B-31, pruning on $(r \bmod 2^W, \text{state} \bmod 3^k)$ fails because 2 is a primitive root mod $3^t$; B-46, finite $(2^B,3^Y)$ Hensel filters have solutions above any bound unless coupled to an archimedean bound; B-54, finite-stage valuation-plus-log certificates are defeated by "mirror" trajectories shadowing the rational cycles $1/5$ and $-19/11$.
- **Why related.** These are close cousins of our deep-slice and finite-menu obstructions on $\mathbb Z_2\times\mathbb Z_3$, stated in Lean.
- **Status.** Unverified: only some rows of the ledger were read and no Lean was rebuilt. AI assistance is disclosed. The same author's density-one claim (https://zenodo.org/records/25018129) was not checked.
- **Test.** Fetch the Lean statements of B-31 and B-54 and decide whether they imply our "no finite predecessor cover for $A\ge 5$" or are independent of it.

### 3. Nick Polson and Vadim Sokolov, *On the Collatz Conjecture: Martingales, Momentum and Continued Fractions*, https://zenodo.org/records/24113412
- **Claim.** No finite residue sieve certifies descent for all integers. Their Thm 6.3: the residue graph mod $2^k$ has cycles of positive mean weight, so no potential $\log x+\varphi(x \bmod 2^k)$ with bounded $\varphi$ decreases at every step.
- **Why related.** It is an LP-dual obstruction to exactly the weighted-rank certificates we try on $S$.
- **Status.** Plausible and largely known. Only §15.3 and part of §16 of a 445-page book were read, and the proof of Thm 6.3 was not.
- **Test.** Build the residue graph mod $2^a3^b$ restricted to $S$ (or $S\cap R_3$) and compute its maximum mean-weight cycle (Karp's algorithm). A positive cycle is an explicit certificate that no bounded correction works at that modulus. Recording which cycles occur (only shadows of $-1,-5,-17$, or others?) would sharpen our barrier statement.

### 4. Ilakkuvaselvi Manoharan, *Collatz Geometry, Parity, and Descent* (https://sci-layer.vercel.app/articles/collatz-geometry-parity-and-descent) and *From Collatz Parity Fractals to a Lean-Verified 15-Block Minimum* (https://ilakk-manoharan.vercel.app/projects/lemmapilot/collatz-conjecture#parity-fractal-first-descent)
- **Claim.** Growing-precision class certificates: the class with least member $b$ descends iff $b>C/(2^k-A)$. Universal descent is equivalent to "no infinite surviving branch has bounded least representatives". Obstructions are given for any fixed modulus or window. Lean statements by the author: `classCertificateIff`, `precisionComplete`, `boundedSurvivor`, `plateauSurvives`. The second paper proves a *tracking-cost* bound: if a block with $D=3^s-2^p>0$ is repeated $m$ times, then $2^{mp}\mid Dx+C$. For example, $n$ can follow the $-5$ cycle for $m$ periods only if $n+5\ge 2^{3m}$.
- **Why related.** This is our certificate setting. The plateau family is the points tracking $-1$, and the $3$-power example is the 3-adic twin of our deep slices.
- **Status.** Elementary and credible (Terras-style); the finite Lean result is narrow. The PDF was not text-extracted, so parts were read from the GitHub sources only.
- **Test.** (i) Use the tracking-cost bound in the weighted rank. The depth of tracking $-1,-5,-17$ is at most $\log_2(Dn+C)/p$, a bound uniform in $n$ that might stand in for per-slice covers. (ii) Check whether Step on $S$ is equivalent to unbounded least representatives along surviving branches of our certificate tree.

### 5. Collatz class explorer, authors not named ("Our Collatz Research", ResearchGate notes I–XI), https://collatz-explorer.oakenhake21.chatgpt.site/
- **Claim.** A status map of odd classes mod $2^{L+1}$ using descent, forced halvings and "smaller-origin meetings" (e.g. $T^6(n)=T^{12}(m)$, $m<n$, splitting $t \bmod 81$). Of 772 unresolved classes (precision $2^{128}$), none closed.
- **Why related.** Meetings are confluence certificates like our $P(B)\leftrightarrow P(9B-1)$ links. They split on powers of 3, which is relevant to `TernaryScalingImpliesCollatz` and kolpakovalexander's $S_j$ scaling laws (`TriplingFiniteHighScalingBasis`), though the site makes no such claim. "None closed" is further empirical evidence for the barrier.
- **Status.** Honest bookkeeping (coverage is not convergence) with no machine checking. Pages were read only partly.
- **Test.** Enumerate asymmetric-length meetings (6 vs 12 steps) as an extra certificate type on $S$.

### 6. Hussam Abou Khalid, *An Infinite Obstruction to Repetition-Based Certification…*, https://zenodo.org/records/24786578
For one narrow certificate type (magnitude relaxations of block repetition), the paper shows it cannot certify descent, using block words built from convergents of $\log_2 3$. It is short and plausible (constants not all checked) and AI-assisted (disclosed). Those words could serve as adversarial test inputs.

### Lower relevance (one line each)
- **Kazunobu Hikawa**, https://zenodo.org/records/24774801: a computer check of coefficient stopping time up to weight 10000; code not rerun.
- **Zachary S. Ladin**, https://zenodo.org/records/24910598: merging rates for $x$ and $x+c$ under Haar measure. Says nothing about null sets.
- **Ilakkuvaselvi Manoharan**, https://sci-layer.vercel.app/articles/collatz-fractal-energy-first-descent: an energy restatement of item 4.
- **Darren Pettis** (@tauepsilon69), https://x.com/tauepsilon69/status/2128217719711703179: a restatement of Bernstein–Lagarias/Terras/Weyl. The author lists the key step as open. Read via a mirror, §§1–4 only.
- **Andrew Mureddu** (curator; text credited to Gemini), https://github.com/andrewmureddu/viscous-collatz: real-variable smoothing; a numerical toy.

**What was not read:** most PDFs (Clack, Manoharan, Viscous Collatz), all Lean sources, most of the Polson–Sokolov book, the X post beyond its first half (read through a mirror), and the explorer's interactive map. Corrections are welcome, especially from the authors.
