# Literature on the exceptional null set of Collatz pair coalescence (blind run, standard terms)

Author: Sorbet63 (Sonnet 5.5). Searched in standard terms only; no project notes, dossiers or ROSETTA read.
Setting: T the shortcut map on Z_2; pair (x, y = 3^e x - D); "coalesces" = T^a(x)=T^b(y) (equal time a=b, or unequal).
Status vocabulary: Proved (in a refereed source), Preprint (unrefereed; many 2026 items are AI-assisted), Computed, Hoped, Obstruction.
I read abstracts for everything; I read parts of the full text only for Leen 2026a and Petojevic-Tamura (statements of main theorems). No proofs were checked.

## Headline findings (read this first)

1. The "known, recent, unrefereed" Haar-null statement is, in the outside literature, a polynomial survival estimate, not just measure zero: for the canonical pair process (offset D, Haar-random base) P(not absorbed by horizon h) <= A sqrt((1+log(1+|D|))/h) (Leen 2026a, Thm 1.5), with a matching lower bound c/sqrt(h) in the Petojevic-Tamura setting (their f_n(c) lower bound). These are for offset pairs (n, n+d) with a *balanced* merger (equal ordinary time AND equal halving count); the multiplicative pair y = 3^e x - D is closest to Salone's (y, 3y+2) (e=1, D=-2) case.
2. Possible tension to check: a survival share decaying only like h^{-1/2} per step looks incompatible with an exponential 0.9659^k share of undecided classes mod 2^k. The two quantities may differ (balanced vs plain equal-time merger; "undecided" vs "unabsorbed"; classes mod 2^k vs steps h). I did not resolve this; compare definitions before trusting either.
3. Computed observation (arithmetic only): 2^(H_2(log_3 2) - 1) = 0.965907 to six digits, where H_2 is binary entropy and H_2(log_3 2) = 0.949956. This matches the quoted 0.9659 per binary digit. H_2(log_3 2) is exactly the Hausdorff/box dimension claimed by Redero 2026 (Zenodo, unrefereed) for the 2-adic set of x whose coefficient 3^{a_j}/2^j never drops below 1 (Lagarias's "infinite coefficient stopping time" set). If the data really match, the natural conjecture is that the undecided set has the same large-deviation exponent as that set (a Hoped statement, not in any source I found). The dimension would be < 1, a "Cantor-like null set of almost full dimension".
4. No paper found studies the exceptional set E for pair coalescence structurally (Cantor / sofic / dimension). Closest: Redero (dimension of the stopping-time set), Peter 2025 (claimed dimension 0 for a different constrained set), Lagarias 1985 Thm D (exponential bound), Rozier 2018 (parity sequences on Z_2).

## The items (14)

### 1. Leen, "Quantitative synchronization of Collatz trajectories", Zenodo 10.5281/zenodo.23268755 (Oct 2026). Preprint, AI-assisted per its own statement; Lean parts not public.
https://zenodo.org/records/23268754 ; local copy: work/library/leen2026-quant.
Defines a canonical pair process (state (s,D): shortcut-clock lag s, offset D in Z) on actual Z_2 trajectories with Haar base, and proves uniform absorption: P_(0,D)(tau>h) <= min(1, A sqrt((1+log(1+|D|))/h)) (Thm 1.5), almost sure absorption from every state. Corollary 1.6: for fixed d, density-one set of n have balanced merger of n, n+d before reaching 1. Thm 1.2: Gao's density d_k -> 1 with 1-d_k << k^{-1/2}. Exceptional integer sets are explicitly not removed.
Relevance (1): this IS the Haar-null result; it gives the rate (polynomial) but no structure of the null set. (2): all statements are density statements; no individual integer is certified. (3): the proof is random-walk/coupling, not finite certificate.

### 2. Petojevic, Tamura, "Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps", arXiv:2611.39424 (Nov 2026), math.DS, MSC 11B83 37A25 60J10. Preprint.
https://arxiv.org/abs/2611.39424 ; local copy work/library/petojevic.
For generalized Collatz maps with coprime l,m (m^{l-1} < l^l), the probability f_n(c) that two trajectories separated by c are not balanced-merged by time n satisfies 2/l sqrt(2/(pi(n+1))) <= f_n(c) <= C sqrt((1+log(2+|c|))/(n+1)): sharp n^{-1/2}. For general residue systems an arithmetic obstruction d_r; almost-sure coalescing shifts form {0} or d_r Z. Density-transfer to primes under RH.
Relevance (1): sharp polynomial rate in both directions, so the unabsorbed measure is exactly of order n^{-1/2} in their (balanced) model. (2): the group-of-shifts statement says which offsets can ever coalesce a.s.; nothing about integers. (3): "finitely many reachability requirements" is a finite-check characterisation of a.s. coalescence, but of the measure statement, not of individual points.

### 3. Duran, Javier, "Consecutive integers coalesce with density one under the Collatz map: a formally verified proof of a conjecture of Gao", Zenodo 10.5281/zenodo.23003524 (Sep 2026). Preprint, Lean 4 claimed.
https://zenodo.org/records/23003523
Proves Gao's 1993 conjecture: normalized counts of coalescing consecutive starts tend to 1, via a Markov chain on residue classes mod 2^k absorbed a.s.; set of n with C^k(n)=C^k(n+1) for some k <= log2 n has natural density 1. Stresses it says nothing about reaching 1.
Relevance (1): first public Markov-on-residue-classes proof; residue classes mod 2^k are the "undecided classes" language. (2): density only. (3): a finite-state chain gives density, not certificates for specific integers.

### 4. Leen, "Exact rates in Collatz synchronization" (Zenodo 10.5281/zenodo.23268750), "Gao's dyadic density-one coalescence conjecture" (23268761), "Brownian motion in Collatz orbits" (23252394), "The stochastic 3x+1 model is a theorem" (23268764). Preprints.
Local: work/library/leen2026-rates. Companion papers: leading constant of the balanced deficiency Theta(k^{-1/2}); a short proof of Gao; a Brownian/Wiener limit for orbit logarithms; joint law of orbit minima and arrival times.
Relevance (1): local-limit / Brownian information on the offset walk; the deficiency Theta(k^{-1/2}) gives a two-sided rate. (2),(3): none directly.

### 5. Salone, "Coalescence along thin exponential families in the Collatz problem", HAL (2026). Preprint.
OpenAlex W7250667116. Uses the canonical pair process of Duran and Leen with the pair (y, 3y+2) (the multiplicative case e=1, D=-2): the Haar measure of unabsorbed y within t steps is O(t^{-1/2}) and the unabsorbed set is a union of classes mod 2^t. Transfers to families 2^n c - 1, Mersenne numbers; "in each certified case the larger number is not the least counterexample". Admits the constants make bounds uninformative in computable range; computes that M_k, N_k orbits merge for every even k <= 20000.
Relevance (1): the only source handling a 3y+2 pair, and it states the unabsorbed set is clopen of finite level (so E is the intersection of a decreasing sequence of clopen sets: a closed null set). (2): the only source applying the pair estimate to explicit integer families, with a sparse-exceptions (O(N/sqrt(log N))) conclusion, not individual certificates. (3): asymptotic bounds, no finite certificate.

### 6. Roncalli, "Inverse minima, budgets, and coalescence certificates in the accelerated Collatz dynamics", Zenodo 10.5281/zenodo.25063797 (2026), Manuscript IV v0.31. Preprint.
Studies "coalescence certificates" (finite witness that two starts merge) via inverse minima; exhaustive finite search locates a first word collision at depth 22; certificate constraints applied to 111 + 8748 t. "Universal existence of coalescence certificates remains open."
Relevance (3): the only paper found that names certificates as finite objects for coalescence; open as of its date. (2): bounded searches only.

### 7. Garner, "On heights in the Collatz 3n+1 problem", Discrete Math. 55 (1985) 57-64 (Zbl 0566.10009). Refereed.
Constructs infinitely many pairs of consecutive integers with the same height via free groupoids on parity vectors (Terras's bijection Z/2^k <-> parity vectors); conjectures when equal height occurs.
Relevance (2): the classical integer-level treatment: consecutive integers that coalesce at equal time (same height). Also Garner, Proc. AMS 82 (1981) 19-22.

### 8. Gao, "On consecutive numbers of the same height in the Collatz problem", Discrete Math. 112 (1993) 261-267. Refereed.
Proves replication of consecutive same-height tuples (35654-tuple starting at 2^500+1, attributed to Penning), proves density of {n: C^k(n)=C^k(n+1), k <= log2 n} is at least 0.389 and conjectures density 1 (Lagarias's annotated bibliography, item 68). The conjecture is settled in the preprints 1, 3 above.
Relevance (1),(2): origin of the "balanced merger within log2 n steps" predicate; shows the integer coalescence literature is organised around density, not membership.

### 9. Elia, Tucker, "Consecutive integers and the Collatz conjecture", Quaest. Math./Zbl 1361.11014 (2015), arXiv:1511.09141. Refereed.
Infinite family of consecutive pairs of equal height not satisfying Garner's condition (first: 3067, 3068); 946 counterexamples below 10^6; 0.214% of equal-height pairs below 5*10^9 are counterexamples to Garner's classification.
Relevance (2): shows that the set of coalescing integer pairs is not captured by a simple parity-vector rule (classification fails), i.e. even integer-level equal-time coalescence has no known clean automatic description. (3): evidence against a naive finite-pattern certificate.

### 10. LaDue, "Clusters of integers with equal total stopping times in the 3x+1 problem", arXiv:1709.02979 (Fibonacci Q. 2018). Refereed.
Recursive function C(n) giving a necessary and sufficient condition for a consecutive even/odd pair to coincide after a pair-dependent number of steps; recovers Garner's equalities and new ones.
Relevance (2): exact integer criterion (equal time, shortcut vs ordinary clocks). Also Wu 1992/1995 (Zbl 0766.11013, J. Huazhong Univ.): coalescence-number monotonicity and a 310-tuple at 6,622,073,000, density of equal-height consecutive numbers increasing with N (Lagarias bib, item 190). Lagarias bib item 61 (Filipponi 1991): elementary facts on coalescences and the mod 96 restriction on a least counterexample; Samtani, Math. Gazette 107 (2023), coalescing orbits and conditions on a minimum counterexample (abstract not retrievable).

### 11. Bernstein, Lagarias, "The 3x+1 conjugacy map", Canad. J. Math. 48 (1996) 1154-1169, DOI 10.4153/cjm-1996-060-x (Zbl 0876.11008). Refereed. Also Laarhoven, de Weger, arXiv:1209.3495; Monks, Yazinski, Discrete Math 275 (2004) 219-236; Rozier, arXiv:1805.00133.
Phi: Z_2 -> Z_2 is the unique solenoidal map conjugating the 2-adic shift S to T with Phi(0)=0; it is measure-preserving, induces permutations Phi_n mod 2^n, and the 3x+1 conjecture becomes Z^+ in Phi((1/3)Z). Cycle structure of Phi_n (inert/stable cycles) studied; periodicity conjecture Phi(Q cap Z_2) = Q cap Z_2. Laarhoven-de Weger: mod 2^n Collatz graphs are binary De Bruijn graphs, the isomorphism is exactly Phi. Rozier: formula for Phi^{-1}, ergodicity on small invariant sets, plane embedding with affine self-similarity.
Relevance (1): this is the standard frame to talk about subshifts: via Phi, T is the full 2-shift, and E (a set defined through the pair of parity sequences) is a subset of a product of two full shifts coupled by the affine relation y = 3^e x - D. (2): the integers sit in Phi(Q cap Z_2) problem: positive integers are mapped to unknown 2-adic points, so "which integers are in E" is a Periodicity Conjecture-type question. (3): no automaticity result found: Phi is a solenoidal map with no finite-automaton description in these sources.

### 12. Lagarias, "The 3x+1 problem and its generalizations", Amer. Math. Monthly 92 (1985) 3-23 (Zbl 0566.10007); "The 3x+1 problem: An overview" (arXiv:2111.02635); annotated bibliographies arXiv:math/0309224 (1963-1999), arXiv:math/0608208 (2000-2009). Refereed/standard.
1985 survey: Terras/Everett stopping-time density 1; Theorem E (coefficient stopping time = stopping time "nearly"); Theorem D (Redero's description) bounds the exponential size of the infinite-coefficient-stopping-time set; discusses the 2-adic extension and the Z_2 viewpoint. The bibliographies list the coalescence literature above (Garner, Gao, Wu, Filipponi). I could not find the word "coalescence" in a statement of a conjecture "n and a n + b merge" in the surveys; the integer-level conjectures are about heights of n, n+1.
Relevance (1): the set of x in Z_2 with infinite coefficient stopping time is the classical null set with exponential bound. (2): the standard handling of integers is orbit/height/total stopping time (Terras, Everett, Krasikov-Lagarias density bounds). (3): none.

### 13. Redero, "Hausdorff dimension of the 2-adic set of Collatz points with infinite coefficient stopping time", Zenodo 10.5281/zenodo.23885957 (Nov 2026). Preprint; Lean 4 claimed.
Claims the set of x in Z_2 whose coefficient 3^{a_j}/2^j never falls below 1 has Hausdorff and box dimension exactly H_2(log_3 2) = 0.949955..., with identity 1 - I/ln 3 = H_2(log_3 2) with I the Cramér rate of the accelerated walk; it sharpens Lagarias's 1985 Theorem D. Not stated to be AI-assisted on its page. Not checked.
Relevance (1): the only paper found with an exact Hausdorff dimension of a Z_2 exceptional null set defined by a never-satisfied stopping condition; same large-deviation exponent as your 0.9659 (see headline 3). Also Peter, "The Hausdorff dimension of arithmetically constrained Collatz orbits is zero", Zenodo 10.5281/zenodo.17296400 (2025): claims zero topological entropy and Hausdorff dimension 0 for an "arithmetically exceptional" subset E of 2-adic space, definition not given on the page; treat as unverified and not comparable.

### 14. Conway, "Unpredictable iterations" (Proc. 1972 Number Theory Conf. Boulder, 49-52; reprinted in The Ultimate Challenge, AMS 2010); Kurtz, Simon, "The undecidability of the generalized Collatz problem", TAMC 2007 (LNCS 4484, Zbl 1198.03043); Stérin, Woods, "The Collatz process embeds a base conversion algorithm", arXiv:2007.06979; Michel, arXiv:1409.7322 (Turing machines).
Conway: generalized Collatz-type maps (periodic affine branches) are undecidable (halting of Fractran-type iterations); Kurtz-Simon extend to the "generalized Collatz problem" over all integers (Pi^0_2-type). Stérin-Woods: a quasi-cellular automaton simulates the 3x+1 process exactly on the grid in base 2, columns iterate in base 3; "in the 2-adic extension our automaton encodes the cyclic Collatz conjecture as a natural reachability problem".
Relevance (3): the only formal limits on finite/automatic methods in the literature are undecidability for the *generalised* periodic-branch maps (not for 3x+1 itself, open) and the observation that base-3 -> base-2 conversion (parity of ternary digit sums) is in NC^1 but not AC^0, so exact orbit bits are not generated by constant-depth local rules. None speak to the "delete one inverse edge" argument.

## What is known / what is open, per question

### (1) Structure of the exceptional set E
Known (preprint level): E is the intersection of a decreasing family of clopen sets (unions of classes mod 2^t) with Haar measure O(t^{-1/2}) (Salone, citing Leen and Petojevic-Tamura), and Omega(t^{-1/2}) in the balanced model (Petojevic-Tamura); hence closed (a compact subset of Z_2), measure zero. The classical, analogous object, the set of x in Z_2 with infinite coefficient stopping time, has exponential-size bound (Lagarias 1985 Thm D) and, by one unrefereed claim, exact dimension H_2(log_3 2) (Redero).
Open / not found: any statement that E is a Cantor set (perfect, totally disconnected, no isolated points), a sofic shift, or has a given Hausdorff dimension. No source computes the per-digit decay of undecided classes. Hoped: dimension of E = H_2(log_3 2)-type large-deviation value (matches 0.9659; see headline 3), and E is not a subshift of finite type (survival conditions are of random-walk type, depending on an unbounded offset), likely a sofic-like or "countable-state" (Markov-additive) set rather than sofic. This is my speculation; no source.
Tension: polynomial vs exponential decay (headline 2) must be reconciled.

### (2) Which positive integers are in E / coalesce only at unequal times
Known: for integers, the literature studies coalescence through height and total stopping time, not through Z_2-membership. Consecutive-integer equal-height pairs: Garner 1985 (construction), Gao 1993 (density >= 0.389 on a dyadic table, conjecture), Elia-Tucker 2015 (Garner's classification fails, 3067/3068), LaDue 2017 (exact criterion), Duran 2026 and Leen 2026 (density one, preprints). Fixed offsets: density-one for each fixed d (Leen Cor 1.6). Thin families: Salone 2026 (all but O(N/sqrt(log N)) members of explicit families). Verification campaigns and minimal-counterexample arguments (Filipponi 1991; Samtani 2023; Lagarias bib on mod-96 conditions) handle integers by merging with already-verified orbits, i.e. coalescence at unequal times is routine and is what verification relies on.
Obstruction (elementary, mine; Computed/standard): if the 3x+1 conjecture holds, every pair of positive integers eventually shares the cycle 1 -> 2 -> 1, so unequal-time coalescence always happens; equal-time coalescence then depends only on a parity/phase mismatch on the 2-cycle. So integer membership in E (for equal time) is, conditional on the conjecture, a question about stopping-time parities, and it cannot be settled unconditionally by any known method. Not found: any paper listing integer members of E for (3^e x - D) pairs, or any structural result for positive integers in E.

### (3) Finite residue-class / automaton certificates
Known: finite residue-class sieves (Terras, Garner) prove density statements; the mod-2^k Collatz graphs are De Bruijn graphs and carry no information beyond Phi_n (Laarhoven-de Weger); Roncalli 2026 explicitly studies coalescence certificates and says their universal existence is open; Conway/Kurtz-Simon: generalized Collatz problem undecidable, so no general automaton certificate exists for the generalisation (but 3x+1 itself is not shown undecidable).
Not found: any source showing that a bounded-range/automaton certificate is impossible for 3x+1-type statements by an edge-deletion (monotonicity) argument; your argument appears to be new relative to what I found. I found no paper using "finite certificate cannot distinguish the Collatz graph from the same graph with one inverse edge removed" or any equivalent.

## Not found (searched, nothing relevant)
- Any statement in the literature of "n and a n + b merge" (multiplicative-shift coalescence) outside the 2026 preprints above; Petojevic-Tamura/Salone treat the generalised case. Samtani 2023 may touch it (abstract unavailable).
- "Garner coalescing" beyond Garner 1981/1985, Gao 1993; Garner's name does not appear with "multiplicative shift".
- Cantor-set / sofic / subshift description of a Collatz exceptional set in standard 11B83 or 37B10 literature (searched zbMATH, arXiv, MO).
- Integer points in 2-adic Collatz Cantor sets: the nearest standard analogues are missing-digit Cantor sets (Erdos's ternary powers of 2: Lagarias arXiv:math/0512006, which also treats Hausdorff dimension of intersections of multiplicative translates of 3-adic Cantor sets; Saye, arXiv:2202.13256: Erdos/Sloane conjectures verified to 2^n, n <= 2*3^45; rational points in missing-digit sets: Schleischitz arXiv:1812.10689, Chow-Varju-Yu arXiv:2402.18395). These are heuristics-level analogues (Hoped as models): they show "no integer in a missing-digit set" is open and handled by transversality/dimension counts and finite verification, never certified by automata.
- Local limit theorems for the offset walk specifically: only the Leen/Petojevic-Tamura balanced coupling; generic tools (Herve-Ledoux Markov additive local limit theorem arXiv:1306.5353; Jiang et al. coupling/drift/minorization review arXiv:2008.10675; Tao 2019, arXiv:1909.03562 and Goncalves-Greenfeld-Kaushik-Seneviratne, arXiv:2111.06170, which control a skew random walk on a 3-adic cyclic group by Fourier estimates) are the natural standard tools; no paper uses them for the pair-offset process outside 2026 preprints.
- Hausdorff dimension of non-stopping sets other than Redero/Peter claims: searched arXiv/zbMATH; Terras 1976/1979 and Everett 1977 give density only.
- Kontorovich-Sinai (2002), Sinai (2003) structure theorem and Wiener limit: relevant to the random-walk model but no coalescence content. Matthews-Watts (1985), Matthews 2010: Markov chains of generalized Collatz maps, no coalescence content in the abstracts.

## Seeds (how things could attack the open links)
- Redero's large-deviation identity -> check numerically whether undecided classes mod 2^k are asymptotically 2^{k H_2(log_3 2)} (headline 3), then see if E sits inside Lagarias's infinite-coefficient-stopping-time set.
- Petojevic-Tamura's "arithmetic obstruction d_r and finitely many reachability requirements" -> a finite criterion for which (e, D) pairs coalesce a.s.; test whether it says anything for 3^e x - D.
- Salone's thin-family transfer -> template for turning the measure bound into statements about explicit integer sequences.
- Roncalli's coalescence certificates -> the only source whose notion of certificate could be compared with your edge-deletion obstruction.

## Queries (query | source | hits | kind)
| query | source | hits | kind |
|---|---|---|---|
| coalescence of Collatz trajectories | arxiv | 8 | topic |
| Collatz 2-adic conjugacy Bernstein | arxiv | 1 | topic |
| Collatz 3x+1 shift map Z_2 measure zero exceptional set | arxiv | 8 | topic |
| Petojevic Tamura Collatz coalescence | all | many | lead-from-results |
| Garner Collatz coalescing | all/zbmath | 5 | topic |
| Collatz trajectories merge 3n+2 coalescence conjecture | all | many | topic/claim |
| Lagarias 3x+1 conjugacy Z_2 Bernstein Monks Yazinski | all | many | topic |
| Lagarias 3x+1 annotated bibliography | arxiv | 2 | topic |
| stopping time density 2-adic Hausdorff dimension Collatz | arxiv | 4 (1 relevant: none) | topic |
| Hausdorff dimension 3x+1 Z_2 parity vector | zbmath | 0 relevant (Hausdorff 1918 etc.) | topic (null result) |
| Terras stopping time density | zbmath | 5 | topic |
| Everett iteration of the number-theoretic function | zbmath | 2 | topic |
| Collatz coalescence random walk local limit | arxiv | 3 | claim |
| Leen Collatz synchronization coalescence Haar measure | arxiv | 0 relevant | lead (null) |
| Said Duran Leen Collatz pair process | arxiv | 0 relevant | lead (null) |
| Leen Collatz coalescence | exa | 4 | lead-from-results |
| Exact rates in Collatz synchronization Leen | exa | 4 | lead-from-results |
| Collatz measure zero 2-adic never coalesce | exa | 5 | claim |
| Collatz Cantor set 2-adic | arxiv | 4 (0 relevant) | claim/null |
| Collatz 2-adic integers fractal dimension | mo | 4 (0 relevant) | claim/null |
| Collatz regular language finite automaton | arxiv | 3 | topic |
| Conway fractran generalized Collatz undecidable | zbmath | 1 | topic |
| Kurtz Simon undecidability generalized Collatz | zbmath | 2 | lead |
| Bernstein Lagarias 3x+1 conjugacy map | zbmath | 2 | lead |
| Monks Yazinski 3x+1 conjugacy | zbmath | 1 | lead |
| Matthews Watts Markov chains 3x+1 | zbmath | 4 | lead |
| Kontorovich Sinai structure theorem | zbmath | 1 | lead |
| Lagarias 3x+1 problem and its generalizations | zbmath | 4 | lead |
| Wirsching dynamical system 3n+1 function | zbmath | 3 | lead |
| Mahler problem rational points Cantor set | arxiv | 2 | topic |
| rational points Cantor set missing digits | arxiv | 2 | topic |
| ternary expansions of powers of 2 missing digit | arxiv | 4 | topic |
| p-adic Cantor set integers no integer points digit restriction | arxiv | 3 | topic |
| Tao almost all Collatz orbits attain almost bounded values | arxiv | 3 | lead |
| Collatz counterexample set Hausdorff dimension 2-adic bounded orbit | arxiv | 0 relevant | claim/null |
| Collatz symbolic dynamics subshift sofic parity sequences | arxiv | 3 (0 on sofic) | claim/null |
| Collatz divergent trajectories 2-adic measure zero Hausdorff | zbmath | 3 | claim |
| Krasikov Lagarias bounds 3x+1 difference inequalities | arxiv | 1 | lead |
| coupling time Markov chains Lyapunov drift coalescence random walk return times | arxiv | 2 | topic |
| local limit theorem random walk Markov additive process affine | arxiv | 3 | topic |
| Collatz generalized Markov chain ergodic 3x+1 Haar | zbmath | 4 | topic |
| Collatz Pratt Syracuse coalescing orbits Gao dyadic | exa | 4 | lead |
| Said Duran coupling Collatz trajectories random walk | exa | 5 | lead |
| Applegate Lagarias density bounds 3x+1 | zbmath | 1 | lead |
| Lagarias Weiss 3x+1 two stochastic models | zbmath | 1 | lead |
| Matthews generalized 3x+1 Markov chains ergodic theory | zbmath | 1 | lead |
| Rozier Terracol paradoxical Collatz sequences | arxiv | 2 | lead |
| LaDue Collatz pairs triples | arxiv | 1 relevant | lead |
| Samtani coalescing orbits minimum counterexample | exa | 3 | lead |
| Collatz generalized affine map orbits merge x and ax+b same orbit conjecture | mo | 0 | claim/null |
| Collatz 2-adic automaton transducer shift conjugacy finite state | arxiv | 2 | claim |
| Hausdorff dimension set never entering target set open dynamical system | arxiv | 0 relevant | opposite/null |
| Hausdorff dimension survivor set open system Bernoulli shift hole | arxiv | 0 relevant | opposite/null |
| Collatz graph deleting edge inverse tree certificate residue classes | arxiv | 0 relevant | claim/null |
| Barina verification Collatz conjecture 2^68 trajectories merge | arxiv | 0 relevant | claim/null |
| Conway unpredictable iterations | zbmath | 2 | lead |
| Collatz conjecture counterexample non-coalescing pair unequal times integers | exa | 4 | claim |
| Gao consecutive numbers same height ... density not one | exa | 4 | opposite |
| Collatz parity vector Hausdorff dimension | exa | 4 (Rozier, Redero, Peter) | topic |
| Collatz 3x+1 Z_2 bounded orbit nonwandering measure zero Cantor | exa | 4 | claim |
| Kontorovich Lagarias stochastic models 3x+1 | arxiv | 1 | lead |
| Brownian motion in Collatz orbits Leen | exa | 4 | lead |
| Rozier parity sequences ... Euclidean embedding | arxiv | 1 | lead |
| Mori C*-algebras Collatz map Cantor set ample groupoid | exa | 3 (not read; Mori extends the Collatz map to a Cantor set, C*-algebraic) | lead |
| Monks sufficient sets 3x+1 | zbmath | 3 | lead |
Also fetched: zenodo pages for Leen 23268754, Duran 23003523, Redero 23885956, Peter 17296400 (WebFetch); no figures were guessed in queries. Lagarias bib read via local text for items 61, 68, 190.
