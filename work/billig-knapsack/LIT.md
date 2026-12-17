# Billig's knapsack question: prior art and relations (Sorbet147, Sonnet 5.5, 17 Dec 2026)

Question: work/billig-knapsack/QUESTION.md (msg e7c6d524da0342408ef20a5ca051e41a). Literature and bookkeeping only. Nothing here is Lean-checked. Nothing here says the conjecture is close. Labels: Proved / Computed / Hoped / Obstruction / Inferred (mine).

## 1. Summary (a, b, c)

- Framing: his knapsack is the Böhm–Sontacchi (1978) divisibility problem. Tao's 2011 blog post states it verbatim: (2^a − 3^k)·n = Σ 3^{k−i} 2^{a_i}, with the "Conjecture 3 / Proposition 4" equivalence to the weak Collatz conjecture. Steiner 1977 (circuits) and Simons–de Weger 2005 (m-cycles) already work on it. [Tao 2011, terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3]
- (c) Probability: Tao gives exactly Billig's estimate. Expected number of solutions ≈ Σ_{a,k} (1/q)·C(a−1,k−1) with q = 2^a − 3^k. The terms decay like 0.9659^a, so finitely many expected, and he calls "no counterexamples at all" "extremely likely" given k ≥ 105,000. (Read from the post via fetch; first 100k chars only.) The project has sharper numbers (Computed, n-55dbee03a5): deficit 19.7 bits at q=306, 1230 bits at q=15601. My check: at the convergent scale the deficit is about (ln2 − h(1/log2 3))/ln2 = 0.05004 bits per unit of a, so about 1.1e10 bits at k = 1.4e11 (Computed here, matches 1237 vs 1230 at 15601). Rectangle count: the (k−m)×m path count is C(a−1,k−1) (his "x must be followed by a division" is the same as the −1 shifts).
- (a) Search: the best actual algorithm in the project is meet-in-the-middle over positions (n-04f3cff4c4: k ≤ 36 general, ~10^16 words). That is Horowitz–Sahni with a 2^{k/2}-type cost. Lattice methods (Lagarias–Odlyzko 1985; Coster et al. 1992) need low density; here density is about 1 in the open regime (log2 of the number of words is within 20 to 1230 bits of log2 D, per n-55dbee03a5), so I infer they do not apply directly. The structure that does the heavy lifting is the log-form |a log2 − k log3| with LLL (Simons–de Weger), which is a lattice method on a different object (Linear form in two logs, not the modular subset sum). It stops being enough once k is large because 2^a − 3^k must be tiny and Baker/Rhin only give polynomial gaps.
- (b) Ruling out: no known equidistribution or non-vanishing result for N(w) mod D. Tao: Baker bound q ≫ 2^a/a^C, and "once Baker's bound is used, Littlewood–Offord techniques are no longer of much use". Project obstruction (Proved, n-f0a4e71f61): any absolute character-sum bound can never prove D ∤ N(w) when W < D, because Parseval forces Σ|S(t)| ≥ D − W for ANY residue multiset. Lam–Leung/spectral variants: n-ed762612f9 (no vanishing mechanism known; prime-power orders excluded), n-782baa7a3b (coherence lower bound, proposed only).
- Honest verdict: his probability angle is classical and settled (Tao 2011, plus the project's computations). The subset-sum angle is partly done (MITM; Fourier barrier). What could be new: an algorithm exploiting that the weights 3^{k−i} 2^{a_i} are a geometric structure, not generic knapsack weights (see §4). Nothing found that does this.

## 2. Prior-art table

| Work | Year | What it does | Relation to Billig | Source |
|---|---|---|---|---|
| Böhm, Sontacchi | 1978 | Cycle equation; weak Collatz iff no integer solution of the divisibility problem | Same object (his N, D) | cited in corpus:doi:10.5281/zenodo.23190068#2.1 (Bennassar 2026 Prop 2.1) and atlas:P-Z18; original not read |
| Steiner | 1977 | No nontrivial circuit (1-cycle), via Baker-type bounds on 2^a − 3^k | Case m=1 of his problem; settled | statement in corpus:W4390861509#3.4 (Knight 2025); Lagarias 1985 Thm J (work/library/lagarias1985-monthly) |
| Crandall | 1978 | Cycle word bijection, period > 17985, x^c lower bound for numbers reaching 1 | Gives his inequality k/m ∈ (log2 3, log2(3+1/s)) forcing a convergent denominator | work/library/crandall1978-3x1 (statements); doi 10.1090/s0025-5718-1978-0480321-3 |
| Garner | 1981 | Early lower bounds on cycle length | Same inequality route | zbl:0474.10007, corpus:W2075113705 |
| Lagarias, Odlyzko | 1985 | Solving low-density subset sum by lattice reduction (density < ~0.6463 for SVP oracle) | The actual knapsack attack. Inferred: our instances are density near 1 | J. ACM 32 (1985); fc:Paper/LagariasOdlyzko.lean (Lean lattice def only) |
| Coster, Joux, LaMacchia, Odlyzko, Schnorr, Stern | 1992 | Improved low-density attack | Same | via web search; not read |
| Joux, Węgrzycki | 2026 | Revisits LO85, multiple targets per reduction | Possibly useful for "many rotations / many D" (Inferred) | STACS 2026 LIPIcs 364, 57 (abstract only) |
| Horowitz, Sahni | 1974 | Meet-in-the-middle subset sum, 2^{n/2} | What the project's cycle MITM is | cited in arXiv cs/0507008 (Feinstein, irrelevant otherwise) |
| Lagarias | 1985 | Monthly survey; Theorem H (cycle bounds), Theorem J (Steiner) | Frames the problem as exponential Diophantine | work/library/lagarias1985-monthly |
| Lagarias | 1990 | Rational cycles for 3x+1 | Same cycle equation over Q; Merle 2026 errata exist | corpus:W328102545; corpus:W7223144206 |
| Lagarias, Weiss; Kontorovich, Lagarias | 1992; 2009 | Stochastic models for 3x+1, 5x+1 | Orbit/stopping-time heuristics, not the cycle-word count. Not found: an expected cycle count there | corpus:W1991036063; corpus:W1489589471 |
| Lagarias bibliographies I, II | 2003, 2006 | Annotated lists (grepped: no "knapsack") | None of the annotations treat it as subset sum | work/library/lagarias-bib-*; arXiv math/0309224, math/0608208 |
| Eliahou | 1993 | Length of nontrivial cycle ≥ 17,087,915 via continued fractions | Gives k restricted to convergent-type denominators | corpus:W2012709580 |
| Halbeisen, Hungerbühler | 1997 | Optimal bounds for rational cycle lengths | Same | corpus:W1723921989 |
| Brox | 2000 | Finitely many cycles with few descents (Baker–Feldman) | Fixes the number of runs, not Billig's m | ccc:Brox2000 |
| Belaga, Mignotte | 1998, 2006 | 3x+d embeddings, algorithmic and Diophantine views | Experimental data on cycle equation with 3x+d | corpus:W2090143319, W2142415965 |
| Simons, de Weger | 2005 | m-cycles: no m ≤ 68, LLL on linear forms in logs | The lattice method actually used; target is |a log2 − k log3|, not modular sums | corpus:W2117023484, doi:10.4064/aa117-1-3 |
| Simons | 2008 | Same for 3x+q; elimination by lattice basis reduction | Same | corpus:W1978149648#6 |
| Tao | 2011 | Blog: heuristic count Σ C(a−1,k−1)/q; Littlewood–Offord/Fourier/Bohr-set results (Props 6, 7: q ≫ k, q ≫ (1+ε)^k if weak Collatz holds); transcendence needed | Closest to his whole question: same sums, same 1/q heuristic, Fourier route | URL above; NOT in our offline corpus (see §5) |
| Hercher | 2023 | No m-cycles for m ≤ 91; K > 7.2e10 | State of the art for "search" | arXiv:2201.00406; corpus:W7252306796; JIS 26 (2023) |
| Barina | 2025 | Verification to 2^71 | Pushes m to ≥ 92 (Hercher window) | corpus:W4410036968; n-c97bf6b68a |
| Gu | 2026 | m ≥ 170 (unrefereed, conditional computations) | Latest m bound | n-160df0cf0d, n-f77cf41d47 |
| D'Ambrosio | 2026 | Cycle needs ≥ 15,601 odd steps | Convergent-denominator bound | n-af95150b47 |
| Chudnovsky | 2026 | Lower bounds for linear forms in two logs (arXiv:2611.30820, unrefereed) | Tool for the log2 3 measure | n-add0774c8f |

## 3. Relations to the project

| Note | Line | Relation | Why |
|---|---|---|---|
| n-f0a4e71f61 | cycle-word character sums | Obstruction to his "rule out" route | Absolute Fourier bounds cannot show 0 ∉ {N(w)} mod D when W<D (Parseval). Residues concentrate: TV from uniform ≥ 1 − W/D |
| n-ed762612f9 | same | Obstruction/weaker known | Prime-power orders vanish-free; composite/primitive orders open; no vanishing mechanism known |
| n-782baa7a3b | same | Proposed tool, unproved | Coherence lower bound for primitive character sum; conditional |
| n-55dbee03a5 | D|N counting | Same object as his rectangle count | Number of words C(s−1,k−1); deficits 19.7/1230/6284 bits at q=306/15601/79335; D|N iff genuine integral cycle; q=306 already excluded by search floor |
| n-8c037ad2aa, n-46d119e892 | growing-r / D' | Stronger variant | Reduced denominator D'=D/gcd(C,D); near misses D'=5,29,71; says subset-sum polynomial upgrade and large sieve have no standard form |
| n-04f3cff4c4 | cycle MITM | His search direction, done to k=36 | Meet-in-the-middle over positions, 128-bit residues needed for binary k=57 |
| n-9615b13a0c, n-7abdb27147 | cycle half ledger | Literature map | What each classical result needs; where 217976794617 at 2^71 comes from |
| n-1c85cdb6d0, n-a7665f0fb0 | Simons–de Weger / Hercher audits | Known results, audit scope | m ≤ 515619 case assembly; Hercher needs corrigendum |
| n-c2d5c661bc | hard-region Diophantine | Same inequality as his | Upper convergents of log2 3 give D>0 words; exact obstruction note |
| n-add0774c8f, n-683328858e | log2 3 measure, bounded ratio | Tool that transfers | Two-sum distinctness and a Sidon-type column count: a subset-sum-flavored uniqueness (distinct two-sums) used to prove finiteness for max ≤ R·min, R<6; needs μ(log2 3) bounds, conditional on Chudnovsky |
| n-9802cd6051, n-4aef62c16a | irrationality measure | Tool | Bondareva ν ≤ 4.116201 best refereed; Rhin constants |
| n-8d199ccddc | binomial tail | Same count | N^−0.240 heuristic for word tail |
| n-6ca3f08ea8 | Fourier / lattice energy | Related lattice idea | Distinct block states force lattice energy; packing bound (Proposed) |
| n-2c3a274c2c | subset-sum distinctness | Uses subset sums explicitly | All subset sums of the first k(x) shortcut inputs must be distinct mod power of 2 and 3: a knapsack-style injectivity used on orbits, not cycles |
| n-72b0cdcecf | proportional excess | Obstruction | "pair subset sums dissociated, additive energy kills the moment route" |

## 4. Open questions where his angle might add something (honest)

- Counting is classical and settled in kind (Tao 2011). What I did not find: a rigorous upper bound on the expected number of solutions beyond Tao's heuristic. This would come only through the unproved equidistribution, so it is the same barrier (n-f0a4e71f61).
- A generic knapsack/LLL attack: Inferred only. Density near 1 and one target residue per D make LO85/CJLOSS irrelevant at open sizes. I found no source that tried it. A genuinely open question: do the weights w_i = 3^{k−i} 2^{a_i} (geometric progression times powers of two) have enough structure that a smarter algorithm beats 2^{k/2}? Not found in the literature.
- Structured MITM variants: the project's n-04f3cff4c4 splits positions. Splitting by step count mod 3 or using the rotation invariance (each cycle gives m words, all with D | N) might lower constants. Hoped, not found anywhere.
- "Ruling out by knapsack" would have to be a proof that 0 is missed, a non-vanishing statement. Tao says this needs transcendence input. Ours: the Parseval obstruction closes absolute-bound routes. A route avoiding absolute bounds (sign/structure of the polynomial, e.g. Lam–Leung weight arguments) is open and unsupported (n-ed762612f9).

## 5. Index gaps for the eval

- Tao 2011 blog (Littlewood–Offord and powers of 2 and 3): `./p lit local` for "Tao Littlewood-Offord powers of 2 and 3 Collatz" and for the divisibility-heuristic phrasing returned nothing relevant. Live web search found it in one query. A corpus miss, and it is the nearest prior art. Candidate eval line: query "expected number of counterexamples Böhm Sontacchi divisibility" should hit it.
- Lagarias–Odlyzko 1985 low-density subset sum: only a Lean def (fc) appears locally; the paper itself is not in corpus. A query "subset sum lattice reduction" should hit it.
- Joux–Węgrzycki 2026 and Coster et al. 1992: neither in the corpus (live web only).
- Böhm–Sontacchi 1978 original: found only as a citation inside other papers (Bennassar 2026 etc.).
- `./p lit all "knapsack Collatz cycle"` returns mostly noise (Hughes, Diedrich, Gupta). `./p lit local` ranks cycle-word notes well for "number of cycle words counting expected number of cycles heuristic": that part worked.
- Not read in full: Tao's post past char 100000; Crandall paper statements only; Joux–Węgrzycki, Coster et al. abstracts only.

## Queries

| Query | Source | Hits | Kind |
|---|---|---|---|
| cycle equation Bohm Sontacchi | lit local | 6 | topic |
| Crandall 1978 cycles of 3x+1 | lit local | 6 | topic |
| Steiner 1977 one cycle | lit local | 6 | topic |
| Simons de Weger m-cycles | lit local | 6 | topic |
| Eliahou 1993 lengths of cycles | lit local | 6 | topic |
| Hercher 2023 no Collatz cycle length | lit local | 6 | topic |
| 2^k - 3^m divides | lit local | 0 relevant | topic |
| subset sum modular exponential sums Collatz cycle | lit local | 0 relevant | claim |
| number of cycle words counting expected number of cycles heuristic | lit local | 6 | claim, found n-55dbee03a5 |
| lattice reduction LLL cycle Collatz subset sum | lit local | 3 | topic |
| knapsack Collatz cycle | lit local, lit all | 8, noise | claim |
| Kontorovich Lagarias stochastic models | lit local | 3 | from earlier results |
| Lagarias set of rational cycles | lit local | 2 | from earlier results |
| Tremblay counting cycles | lit local | 4 | from earlier results |
| subset sum 3x+1 cycle | lit all | noise | opposite |
| Collatz cycles Diophantine lattice basis reduction | lit all | 5 | claim |
| meet in the middle cycle word | lit local --kind internal | found n-04f3cff4c4 via notes | topic |
| Laurent Mignotte Nesterenko; Rhin irrationality | lit local | 6 | from earlier results |
| Collatz cycle knapsack subset sum lattice reduction | WebSearch | Hercher; no knapsack paper | claim |
| Lagarias Odlyzko low-density subset sum | WebSearch | LO85, CJLOSS, Joux–Węgrzycki | topic |
| Böhm Sontacchi probability heuristic binomial | WebSearch | Tao 2011 | claim; high value |
| mathoverflow cycle equation subset sums | WebSearch | none | opposite |
| meet-in-the-middle cycle words | WebSearch | nothing | claim |
| fetch of Tao 2011 | WebFetch | statement, heuristic, Props 6-7 | read |
| Collatz diophantine equation | lit mo | mo:374454, mo:68751, off-topic | topic |
