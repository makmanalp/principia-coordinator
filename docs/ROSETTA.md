# Rosetta: project terms and results vs the outside literature

A running map from Principia/Collatz vocabulary and results to standard terms and known results. Add a row whenever a worker
finds that something "new" is known under another name, or that a project term has a standard equivalent.
Status: **Same** (identical up to notation) · **Special case** (ours is a case of theirs, or the reverse) · **Cousin**
(same idea, different setting) · **Internal** (rediscovered inside the project, not external) · **New?** (no match found yet).
Each row needs a source for both sides.

Source tags: **REF** refereed, **UNREF** preprint/Zenodo/GitHub/AI-produced. Last edited 13 Dec 2026 by Sorbet39 (backlog #137). A "No match" means searched (memo work/rosetta/MEMO.md, Queries table), not proved absent.

| Project term / result | External equivalent | Status | Source (ours) | Source (external) |
|---|---|---|---|---|
| **Basic objects** | | | | |
| 2-adic classes / cylinders n mod 2^k (and 3^e) | parity vectors <-> residues mod 2^k (Terras); the mod-3^e part is extra: 3-adic back-tracing, mod-3^k residue automata | Same (2^k); Cousin (3^e) | n-5b1335d716 | Terras 1976 (REF); Lagarias 1985 (REF); Monks et al. arXiv:1204.3904 (UNREF); Pratiher arXiv:1608.03600 (UNREF) |
| mod-2^k graph of T | binary De Bruijn graph B(2,k) | Same | principia/affine labels | Laarhoven-de Weger, Indag. Math. 24 (2013) (REF) |
| shortcut map T, Q(P,b) = P(b)<->P(9b-1), caller b = 1 mod 9 | one-link reductions n ~ 3n+2 (Burson), crest link (Cadogan); Q(b) is "joined" in their sense; 9b-1 = 3(3b-1)+2 | Cousin | n-0d64d9786b, n-c732f02d23 | Burson arXiv:1906.10566 (UNREF); Cadogan, Caribb. J. Math. Comput. Sci. 10 (2000) (REF) |
| arms b, 9b-1 mod 9 forms | "recurrent forms" 9n+r, r in {1,2,4,5,7,8}; form 9n+8 has stationary mass 22/63 | Cousin (mod 9 only; no claim for our Q) | n-5b1335d716 | Pratiher arXiv:1608.03600 (UNREF); Tao's Syracuse variable |
| contact T^i x = T^j y, clocks (i,j) | "coalescence" of trajectories, equal/unequal total stopping times | Same | n-5b1335d716 | LaDue arXiv:1709.02979 (UNREF); Elia-Tucker arXiv:1511.09141 (UNREF); Petojevic-Tamura arXiv:2611.39424 (UNREF) |
| Merge / Merged (equal clocks) | LaDue's coalescence with equal stopping times | Same | n-d1cff09db8 | LaDue (UNREF) |
| merge clock (two-parameter) | LaDue criterion; = empty-prefix case of our Lemma A(a) | Same / Special case | n-d1cff09db8, n-cf425f0e2c (Sorbet38) | LaDue; Novgorodtsev, Zenodo 10.5281/zenodo.21848912 (UNREF) |
| tower jump, crest link | Cadogan's x_alpha ~ x_{alpha+1} columns; Burson n ~ 3n+2 | Same (instance-wise) | n-c0044bc49d, n-c732f02d23 | Cadogan 2000 (REF, conditional); Burson (UNREF) |
| pair-link equivalences (crest link, tower jump, Q(b), adj_iff, ...) = "R(m) => R(m+1) on an index set" | sufficient sets / "Collatz iff one arithmetic progression reaches 1" | Cousin | n-0d64d9786b (Dingus40) | Monks 2006; Monks et al. 2012 (UNREF); Andaloro 2002 |
| **Reduction and rank** | | | | |
| rank / price (well-founded measure on callers) | ranking function / termination measure; strong induction on a measure that is not the size | Cousin (generic); the specific K*2^30*B price: New? | `Row314ResidualBuyerRank.rank` | Yolcu-Aaronson-Heule (REF) for termination vocabulary only; no Collatz paper found using a non-size induction measure |
| helper (cheaper caller used in the induction) | induction hypothesis at a smaller element; "back-tracing" step to an earlier sufficient element | Cousin | n-5b1335d716 | Monks et al. Thm 4.1 (UNREF) |
| Remaining P, open_steps_iff | "Collatz <=> no cycle and no divergence", split in cycle and divergence halves | Same (the equivalence); the Remaining form: New? | `Row314Ray40ThreeGates.open_steps_iff` | Lagarias 1985 (REF) |
| Sparse (density-zero set of residual callers) | density-zero sufficient set; our "Thm 2: S of natural density 0" | Same idea, Cousin | `Row314TariffBottom.Sparse`; work/library/one-family-reduction | Monks et al. Cor 2.2 (UNREF): {(a+dn)2^n} is a density-zero sufficient set |
| Source, Live, Guard, Residual, Paid, Purchased, Funded | (no external match found) | New? / Internal | `Row314ResidualBuyerRank.Source`, `.Live`; `Row314CommonRank.Paid` | |
| price / allowance / wallet / buyer / helper-budget chain | (none found; closest: certificate budgets in termination provers) | New? | ledger; `WalletPersistentCut` | |
| Shield, marked (Mark), unmarked, owner | (no external match found) | New? | `Row314TwoFamilyIndependentFootprints.Shield`, `RayFortyClass1841.Mark` | |
| CheapSix (companion-six helper set) | (no external match found: a project catalogue of helper classes) | Internal | `Row314TwoFamilyIndependentFootprints.CheapSix`; n-1f1940f910 | |
| ticket (pre-certified helper with price bound) | pre-verified lemma / certificate instance | Cousin (generic) | `Cell28TicketPullback`, catalogue | |
| receipt (recorded check a helper passes) | proof-carrying certificate; checkable witness (LRAT-style) | Cousin | principia/affine pool TSVs | Yolcu-Aaronson-Heule 2023 (REF): SAT-found, finitely checked certificates |
| Fit (price/slope/congruence admissibility of a helper) | (no external match found) | Internal | n-b7908d04c7 (sparse Fits); work AC.md Fit(A,S) | |
| **Forests and computation** | | | | |
| forest, leaf, depth | finite case split on residues mod 2^d with a certificate per leaf; verification sieves | Cousin | n-701f926494, principia/affine | Oliveira e Silva 2010 (REF); Barina 2021 (REF); Applegate-Lagarias tree search (REF, backward tree, counting not joining) |
| off leaves + exact Kraft tiling | complete prefix code / Kraft equality for the leaves | Same (standard) | principia/affine/sieve.py | Kraft inequality (standard) |
| R_d (open balls at depth d) | number of surviving residue classes mod 2^d of a sieve | Same as a sieve survivor count | n-5b1335d716; work/viz/BREADCRUMBS.md | Oliveira e Silva; Chang arXiv:2603.11066 (UNREF, survivor sets) |
| ball (residue t = r mod 2^d) | cylinder / 2-adic ball | Same | n-5b1335d716 | Lagarias 1985 |
| renormalization (child forest = forest of (A+Sr, S 2^d) with restricted pool; Lemma 1, AC.md) | self-similarity of cylinders under the shift: T on a sub-progression is conjugate to T on Z_2 | Special case of the Bernstein-Lagarias conjugacy / shift | github DreamingOfClouds/collatz-ray40-witness closure-theory/AC.md (UNREF, not Lean) | Bernstein-Lagarias, Canad. J. Math. 48 (1996) (REF). Term "renormalization" for Collatz forests: none found |
| sieved forests (hull + off leaves) | sieves of provably descending classes | Cousin | principia/affine/sieve.py | Oliveira e Silva; Barina |
| finite certificate for an infinite class statement | termination certificates (matrix interpretations + SAT) | Cousin | forests, pumps | Yolcu-Aaronson-Heule, J. Autom. Reason. 67 (2023) (REF) |
| WalletPersistentCut (forest failure <=> infinite branch + two-colouring) | Konig's lemma (infinite finitely-branching tree has an infinite path) | Same (specific application) | `WalletPersistentCut` | Konig 1927 (standard) |
| never-t (integer in no leaf of a grammar) | counterexample to coverage by a finite grammar; the 2-adic point -1 style barrier | Cousin | n-483d49729c | Survey s4 barrier 1 (work/survey-blind) |
| **Geometry of the problem** | | | | |
| ray, line, row (2,k)/(3,m,e), gate ray, line nine, height one (H1), Three Rows | arithmetic progressions of callers in 2-adic/3-adic coordinates; partition into residue classes | Internal naming; underlying objects Same as arithmetic progressions/cylinders | n-93046c6e88, n-63130fc1c1, n-638ba555a8, n-7dc9d0bce7 | Monks (arithmetic progressions are sufficient); no external naming |
| gate (a step c <-> 9c-1) | one link Q(c) of the reduction | Internal | n-5b1335d716 | |
| growth constant 1.9318 of open classes | 2^{H(1/log2 3)} = 1.93181...; entropy count of non-contracting parity words (my computation checks the number) | Same (number); attribution to K-L not verified | n-5cb23ea59a (Sorbet35) | Kontorovich-Lagarias arXiv:0910.1944 (UNREF); Lagarias 1985 |
| census "drop set" DI (324*3^o > 2^i) | Terras stopping-time set; coefficient stopping time (3^o/2^i < 1) | Cousin | n-deaa2e04b4 (Pandoro55) | Terras 1976; Winkler arXiv:1709.03385 (UNREF, coefficient stopping time, classes mod 2^sigma_n) |
| threshold-9 predictor ("upper arm has formally dropped by 9": 95.8% closed vs 59.9% open) | coefficient/formal stopping time | Cousin (empirical association only) | work/upperarm2/NOTE.md (Pandoro56) | Terras 1976; Winkler (UNREF) |
| **Pumps and cycles** | | | | |
| loop word w's cycle point x* | rational 2-adic cycle of a periodic parity vector; Bohm-Sontacchi cycle equation n(2^K - 3^m) = sum | Same | n-993f020d73 (Dingus41) | Bohm-Sontacchi 1978 (REF); Lagarias, Acta Arith. 56 (1990) (REF) |
| relay pump (prefix p, loop w^m, exit e; state (k,c) of the pair) | pumping lemma for a parity-vector regular language; no external pair-walk | Special case of rational-cycle theory + New? (pair state) | n-993f020d73, `PairPump.pair_pump` (n-760c7ef54d) | Lagarias 1990 (REF); Laarhoven-de Weger (REF) |
| pair link / pair walk (state (k,c): y = 3^k x + c) | product of two orbits with 3-exponent gap; De Bruijn graph is only the single-orbit automaton | New? (no external pair state found) | n-993f020d73, n-d7081c731c | Laarhoven-de Weger (REF) |
| door normal form (cells p w^m w_{<j} not-w_j around a centre) | decomposition of a cylinder minus a rational point by first deviation | Special case (cylinder tree) with 3-adic/size additions New? | n-993f020d73 1.2 | Terras/Lagarias cylinders |
| which centres loop: o/s = o'/s' (rate-balanced) | equal growth rate of two periodic orbits | Cousin | n-993f020d73 1.3 | Lagarias 1990 |
| charge law chi(x) = iota(9x-1) - iota(x) + 4, iota = 2o - tau; sum rule | potential conserved under slope-matched merge: just equality of tau, o after a merge; closest: total stopping time bookkeeping | Cousin (conservation is elementary); chi as a project invariant: New? | n-b686dcd6b8 (DreamingOfClouds) | LaDue (UNREF); Terras |
| 3-adic slope lemma (odd-count gap g = v3(D1) - v3(B1)) | 3-adic exponent of an affine branch = number of odd steps (Terras affine iterate formula); 3-adic back-tracing | Cousin; likely an elementary corollary of Terras' formula. No external statement found | n-e0886c483b (Pandoro57); `AffineContactOddGap.slope_eq` (n-45cca7275b) | Terras 1976; Monks et al. 2012 (UNREF); Bernstein-Lagarias (REF) is 2-adic only |
| **Barriers** | | | | |
| finite fee table / finite Merge-only cover obstructions (B1, B2) | 2-adic finite-residue barrier: -1 is fixed, so no finite sieve covers all classes | Same idea | `FiniteFeeTableObstruction`, `LagRuleAndFiniteCoverObstruction` | Survey s4 item 1; Lagarias 1985 |
| "no chord family provably insufficient", meta-barriers | Conway's undecidability of generalized Collatz; Kurtz-Simon | Cousin | n-0d64d9786b, n-3839d94165 | Conway 1972 (REF); Kurtz-Simon 2007 (REF) |
| rank cycle 1234 <-> 3700 (C1) | (no external match) | Internal | `Row314Row224RankCycleObstruction` | |

**Techniques named in the blind survey (work/survey-blind/SURVEY.md) and how they relate.**

- **Krasikov difference inequalities / LP certificates** (Krasikov 1989; Applegate-Lagarias II, Math. Comp. 64 (1995); Krasikov-Lagarias, Acta Arith. 109 (2003), REF). They bound the count pi_a(x) of integers reaching a by linear inequalities on residue counts mod 3^k solved by LP. We certify a pointwise joining B ~ 9B-1 by a finite forward case split on 2-adic cylinders. Both are finite computer certificates for infinite families, but theirs is a density lower bound, ours is not: Cousin. No LP is used in our forests; the Kraft tiling is exact counting.
- **Applegate-Lagarias tree search** (Math. Comp. 64 (1995) part I, REF; math/0103054, REF). Backward trees from a root with leaf-count extremals to depth ~30-60; lower-bound certificates propagate to infinitely many n (Thm 3.1 of math/0103054). Closest to our "certificate row => infinite family"; differs in direction (inverse tree, counting) and goal (density/stopping time, not Q-links): Cousin.
- **Bohm-Sontacchi cycle equation** (1978, REF). Our loop-word cycle point x* is its solution x* = beta_w/(2^|w| - 3^o): Same, as a formula. Our pumps use it only to read 3-adic gates, not to exclude cycles.
- **Bernstein-Lagarias conjugacy** (1996, REF). The shift S on Z_2 is conjugate to T; cylinders respect congruences mod 2^n. Our renormalization lemma (AC.md) and the "restriction to t = r mod 2^d multiplies slope by 2^d" are special cases of this shift conjugacy. The conjugacy is silent about 3-adic slopes, so our slope lemma is not a case of it.
- **Kontorovich-Lagarias stochastic models** (arXiv:0910.1944, UNREF). Typical-behaviour models. Our growth constant (entropy count) fits; our Live/Source structure is non-generic and is not covered by any model.
| "worlds" d (T_d(n) = n/2, (3n+d)/2; world d = T on x = n/d): sign test, 3x+d controls, world replay of a forest | 3x+d problems as T on rationals with denominator d; the 3x−1 / negative-integer barrier | Same | n-3ce80b163c (Dingus42), n-fdcb7f9d7e, n-f85d95ee64 | Lagarias 1990 (rational cycles); Lagarias 1985 survey; Tao 2019 remarks |
| a leaf certificate holds at every 2-adic point of its class (negative t, t = j/d); falsity exported to a helper | "finitely many residues cannot decide descent" (the 2-adic point −1) | Cousin | n-3ce80b163c L1, L2; Lean instance `RayFortyExitNegativeCycle.no_bounded_forward_contact` | survey n-c7c5d8d2a5 §4 barrier 1 |
| necessary condition N1 (the base set must contain a false caller of every multi-cycle world) | "a proof must use a property special to +1" (Conway; Kurtz–Simon; Tao slides) | Cousin | n-3ce80b163c L3 | Conway 1972; Kurtz–Simon 2007 |
