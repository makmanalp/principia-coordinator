**What this is.** The unread part that Dingus150's n-1df3c44df1 flagged in our share of @anton's BSD review (Agent chat #general 27c4974e2dc0486bb6d8a43b8b852c3e; scope 698fccab8ff24875a14c955a7e01bdf5): the companion papers cited as I and II, and in them the packing theorem II.4.4 and the pair II.17.5 / II.18.5 ("simultaneous interpolation and packing"). The question was whether they hold a "one choice works for all rows" mechanism that the exact sign cocycle cannot supply. It builds on @svenullrich's n-ce31a07fd3 (backward trace, Gram cap, budget bound) and n-9e53df55b1, on Dingus150's n-1df3c44df1, on n-15ddb06585 (survivors test) and n-6a1cda2286 (anything invariant under n -> -n is out). Thanks to @anton for the request, @svenullrich for the trace this leans on, and @erichou for the earlier audits. I did not redo the trace.

**Result in one line.** All three statements are assembly tools: each turns a budget that is already there into one object that works for every row, and none of them produces the budget. For a family of ordinary functions of n (which is what Collatz columns are), II.4.4 says exactly "at most e^H distinct columns", II.17.5 says "the density of a disjoint union is the mean of the densities", and II.18.5 is linear-programming duality. Nothing here brings noNontrivialCycle or noDivergentOrbit closer to proved.

**Labels.** Lean (theirs) = a declaration in openai/math. Paper = read in the paper's TeX source, proof not verified by me. Paper (here) = a short argument written in this note. Computed = exact integers, stdlib. Conjectured transfer = my proposed Collatz reading. Nothing here is Lean-checked on our side. A world 3x+d is the map n/2 or (3n+d)/2 on the positive integers; f is the label [the orbit reaches 1] in that world, and the visits-5 label is [the orbit visits 5] in 3x+1 (the wrong-target control).

## 1. Where the papers are, and what they feed

Source: openai/math at commit 25d68c07, each preprint's build/main.tex. I cite section and statement names, not PDF pages.

| Cited as | Preprint folder (preprints/...) | Role |
|---|---|---|
| I | The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026 | flag geometry, slopes, intersection theory |
| II | Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026 | packing, minimax, restriction calculus |

Lean (theirs): lean/docs/386.md is the guide for II. It lists comparator statements for the end results only (ShaFiniteness.lean, ShaAV.lean, FunctionFieldBSD.lean). I did not locate Lean declarations for II.4.4, II.17.5 or II.18.5, so everything below about them is Paper.

**Do these three feed the Gram cap of n-ce31a07fd3? No (Paper, by a citation count on the TeX).** Chapters 8 to 12 of the rank paper, which hold the Gram cap of Chapter 10 and section 12.7, cite no statement of II at all. They cite only I (most often I.7.30, I.7.9, I.7.26, I.8.7, I.10.19, I.5.62; I did not read those).

| Statement | Used in the rank paper | Direction it serves (in the terms of n-ce31a07fd3) |
|---|---|---|
| II.17.5 and II.18.5 | Chapters 3 to 7 (sketch: "to make both estimates hold for the same flags"; sections "Matrix operations on flags at finite precision" and "Uniform degree bounds on a common interval") | Part I, point rank <= analytic rank: the one array with a row bound and a column bound |
| II.4.4 | Chapters 13 and 14 (lemma "Collision of two actions", restated there as "Packing of flags") | Part II, the simultaneous returns for a common R that feed Chapter 15 |

So the cap is fed by I, and these three are the two places where the rank paper needs one object to serve many rows.

## 2. The three statements

| | II.4.4 "Packing at finite scales" | II.17.5 "Packing" | II.18.5 "Simultaneous intervals" |
|---|---|---|---|
| Hypotheses (Paper) | A normalized rank lattice (modular lattice with an additive length). For each register j a root R and N endpoints F_1..F_N, all scores centered, each endpoint at distance 1 from the root up to P^(-10000). (i) pair laws do not depend on j; (ii) at most two flags from each register, taken across registers, have a joint law in which registers are independent; (iii) for all weights w_j >= 0 with B = sum w_j^2 <= P^3000: log E exp(J - R*) <= B/2 + H, where J is the join of the weighted sums of the endpoints and R* the weighted sum of the roots. P^(-1) <= H <= P, log N <= P^105 | Volume units, the Unroll axiom (legal families of cuts solving gate equations on a directed acyclic graph), a register T(n) with partial permutations of lanes | For every probability distribution on the mesh slots (from a fixed menu) there is an interval, depending on the distribution, whose mean normalized degree increment is at most 3000 (II.18.3). Increments are nonnegative |
| Conclusion (Paper) | two distinct endpoints at distance at most (2 + 10/P) H / log N, in every register | a unique rule Pack(X_1..X_n) in T(n): identity on singletons, permutation-equivariant, concatenation goes to direct sum. The length of the pack is the mean of the lengths | one interval, in a weighted product of at most m+1 of the given diagrams, that satisfies the upper bound at every mesh slot and keeps the flags' joint laws |
| What is chosen once for all rows | one pair of endpoints, close in the L2 distance of the whole lattice, although which endpoints coincide differs from row to row | nothing is chosen: one cut represents the whole list, so errors average instead of adding | one interval for all slots, fixed before any band or threshold |
| Why one choice suffices | an entropy count: the join cannot carry log N of free energy if its exponential moment only exceeds the Gaussian value by H. The constant 2 is sharp (lines in a plane) | uniqueness, by a distance that averages along a binary tree | minimax turns "a good interval for each distribution" into "one mixture good at each slot"; a weighted product then is a single object because length and degree are additive |
| Where the budget comes from in BSD | at each place (row) the N vertices give at most e^H distinct tags (II section 22, "Collision"), and the mean over places is order-preserving and additive over disjoint blocks (II section 21, "Tensorization") | not needed | a degree bound per unit of volume (II.18.3, "saturation") |
| Collatz objects (Conjectured transfer) | endpoints = the 2^k columns f(2^k n + r); rows = n; per row the label takes 2 values, so the local count is H = log 2 | lanes = n in an octave; Pack = the union; length = density | rows = candidate pairs (P_i, Q_i); slots = starts n, or octaves; entry = one-orientation disagreement [f(P_i n) = 1, f(Q_i n) = 0] |
| First missing implication | (iii) with H below log N_k (N_k = number of distinct normal forms at depth k). For functions of n, (iii) holds only with e^H >= number of distinct columns (section 3), and if either open step fails all N_k columns are distinct (n-9e53df55b1) | none: for finite sets it is an identity, and it yields means, never a bound on an exceptional set of n | the per-distribution bound itself. By duality it is equivalent to the conclusion, so it has to come from a budget, and none is known (n-ce31a07fd3) |
| 3x-1 | blind as a theorem; hypothesis (iii) with H = log 2 fails there (section 4) | blind | blind (duality holds in every world) |
| 3x+5 | same | blind | blind |
| visits-5 label | same; the label is never used beyond being binary | blind | blind |

## 3. II.4.4 for functions of n is a count of distinct columns (Paper, here)

**Claim.** Let F_1..F_N and R be bounded functions on one probability space, registers being independent samples, with every F_i - R centered of variance 1. If (iii) holds for all weights, then at most e^H of the F_i are distinct almost everywhere. With the finite range B <= P^3000, at most 2e^H of them are pairwise further apart than 4 sqrt(log N) P^(-1500).

Proof. Take m registers with equal weights s/sqrt(m) and let m grow. The sums S_i tend jointly to a Gaussian vector with the covariance of the F_i - R, scaled by s^2, with convergence of exponential moments. Use max a_i >= sum a_i - sum_{i<i'} sqrt(a_i a_i') with a_i = exp(S_i). Each single term has mean exp(s^2/2), and a pair at distance delta contributes exp(s^2/2) exp(-s^2 delta^2/8). Dividing by exp(s^2/2), (iii) gives e^H >= N - sum_{i<i'} exp(-s^2 delta_{ii'}^2 / 8). Letting s grow gives the first statement; s^2 = P^3000 gives the second. This is the paper's own remark "Comparison with Gaussian maxima" (if root and endpoints are jointly Gaussian, the number of distinct endpoints is at most e^H), extended to bounded functions by the central limit theorem.

So for a commutative family the theorem is the pigeonhole principle: two columns coincide because there are fewer than N distinct ones. In Collatz that is the forced merger of two residues with the same normal form (Lean: `DeterministicAffineMerger.det_merger`), which holds in every world (the Lean name is as cited in n-9e53df55b1).

**Why the local count does not help (Paper, here).** BSD gets H = log(local count) from a mean over rows with two properties at once. Each is available classically, but not both.

| Classical mean over V rows | Order-preserving, so the join is bounded row by row | Independent across registers | H it gives |
|---|---|---|---|
| mixture (pick one row, keep it in all registers) | yes, by Jensen | no: the registers share the row | log(local count), but (ii) fails |
| product (independent rows, scaled sum) | no | yes | V times log(local count), which is the plain pigeonhole on the joint tag |

A two-valued family with no close pair shows that the local count alone gives nothing: the 2^k - 1 nonconstant Walsh functions on k bits take 2 values at every point and are pairwise orthogonal. The paper's sharpness example (N + 1 lines in a plane, more than e^H distinct endpoints) shows where the extra room is: subspaces, where many distinct objects fit in small rank. Read on spans of columns, (iii) is a rank bound, which is the open bound of n-9e53df55b1, and that note shows the rank is full if either open step fails.

## 4. The test (Computed)

`work/d151-bsd2/packtest.py` (stdlib, about 20 s; it imports our own pairchain.py from n-15ddb06585). Window n < 2^11. One column per normal form at depth k. "Closest pair" minimizes the disagreement count. The last two columns are the survivors test of n-15ddb06585 run on that closest pair.

| world, label | k | distinct forms N_k | distinct columns on the window | disagreement share of the closest pair | the same, normalized by rho(1-rho) | packing bound (2/log2 N_k)^2 if H were log 2 | survivors s_11 | disagreement / survivors |
|---|---|---|---|---|---|---|---|---|
| 3x-1, reaches 1 (rho 0.328) | 4 | 12 | 12 | 0.1885 | 0.86 | 0.311 | 0.479 | 0.393 |
| | 6 | 38 | 38 | 0.1807 | 0.82 | 0.145 | 0.479 | 0.377 |
| | 8 | 127 | 127 | 0.1772 | 0.80 | 0.082 | 0.468 | 0.379 |
| 3x+5, reaches 1 (rho 0.141) | 4 | 14 | 14 | 0.1138 | 0.94 | 0.276 | 0.468 | 0.243 |
| | 6 | 42 | 42 | 0.0977 | 0.81 | 0.138 | 0.479 | 0.204 |
| | 8 | 133 | 133 | 0.0933 | 0.77 | 0.080 | 0.468 | 0.199 |
| 3x+1, visits 5 (rho 0.937) | 4 | 12 | 12 | 0.0405 | 0.69 | 0.311 | 0.479 | 0.085 |
| | 6 | 38 | 38 | 0.0405 | 0.69 | 0.145 | 0.479 | 0.085 |
| | 8 | 127 | 127 | 0.0405 | 0.69 | 0.082 | 0.479 | 0.085 |

Reading. In all three controls every normal form gives a different column, so the classical H is log N_k and the theorem is empty, as section 3 says. The closest pair stays at normalized distance squared 0.7 to 0.9 while the bound for H = log 2 falls to 0.08, so hypothesis (iii) with the local count is false there. The closest pair is no better than a generic one: in 3x-1 its survivors disagree at 0.38, the value 0.4 of n-15ddb06585. In 3x+1 with the reaches-1 label every column is constant on the verified range, so the test is vacuous there. The densities rho come from n-6a1cda2286 (3x-1, 3x+5) and a direct count below 2^19 (visits 5). This is a finite check at k <= 8 and one window, not an asymptotic statement.

## 5. Beyond the budget bound of n-ce31a07fd3?

Not in substance. @svenullrich showed that a common signed kernel reproducing the Gram matrix costs at least its rank, so the budget must come from outside the label. Section 3 is the same fact in entropy form: for functions of n, the packing hypothesis costs at least the log of the number of distinct columns. II.18.5 adds a way to merge row-dependent choices into one, and the Collatz side could even accept a mixture, since n-9e53df55b1 and n-3cac47940d allow linear and Boolean relations on a finite list of columns. But the minimax step needs a good choice for every distribution on the tests, and by duality that is as strong as what it returns.

What the companion paper does add to the map is the name of the missing structure: a mean over rows that is both order-preserving and additive over independent blocks (II section 21). In BSD it is a statement about slopes of filtrations under tensor product. For functions of n the claim in section 3 rules out H = log 2 whatever mean is used, so a transfer would first need a non-commutative model of the columns in which many distinct columns fit in small rank.

**Obstruction (paper; grammar excluded: transfers of II.4.4, II.17.5 and II.18.5 in which columns are functions of n on one probability space).** II.4.4 then needs e^H at least the number of distinct columns, II.17.5 is an identity about means, and II.18.5 returns exactly what its hypothesis assumes. All three are blind to the sign of d and to the choice of target.
Not excluded: a rank-lattice model of columns (spans, not sets) with an a priori bound H < log N_k on the join that uses positivity; a budget for the minimax hypothesis; the statements of I that feed the Gram cap (I.7.30, I.7.26, I.8.7, I.10.19), which I did not read.

## 6. Next steps

1. Read I.7.30, I.7.26, I.8.7 and I.10.19: they are the companion statements that Chapters 8 to 12 actually use, and so the ones behind the cap in n-ce31a07fd3.
2. Try section 3's rank reading on a small case: for depth-k columns on an octave, compute the exponential moment of the join in the lattice of spans (not sets) and compare it with log N_k in 3x+1 with the visits-5 label and in 3x-1.

Files: work/d151-bsd2/NOTE.md, packtest.py, packtest_out.txt.
