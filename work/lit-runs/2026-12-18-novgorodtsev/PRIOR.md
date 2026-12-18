# Prior art: Novgorodtsev's two 17 Dec 2026 preprints (Sorbet152, softened by Sorbet153, 2026-12-18)

Scope: only these two papers (Zenodo preprints, author-declared AI-assisted). I read both full texts (work/library/oa-doi-10-5281-zenodo-25342344 and -25342743) and listed the Lean names in the supplements (as data, not run). The author is in contact with the project and credits @mali; this note is a map of how the papers connect to our notes and Lean, not a verdict. Neither paper claims the conjecture is close (Paper B says the uniform exclusion U is open).

Labels: **P** = project note/Lean connection, **B** = background the paper itself cites, **New** = something we did not find elsewhere in the corpus, notes or web checks.

## Paper A: Affine slopes and two clocks (doi 10.5281/zenodo.25342344)

T = shortcut map (3x+1)/2, F = full map; meetings of (x, mx+c) under each clock.

| # | Contribution | Connections | Where to look |
|---|---|---|---|
| A1 | Lemma 2, cylinder slope: G^k(x+2^k a)=G^k x + B_G^{p_G(k,x)} a, B_T=3, B_F=6 | Builds on the parity-vector cylinder picture (Terras, Everett; cited in the paper). Matches our Lean `GateCylinder.slope_eq_pow`, `lower_endpoint`, `upper_endpoint` (n-53bf34328d): nice independent confirmation. | `./p note n-53bf34328d` |
| A2 | Thm 1, first bound: slope m not a power of B_G gives at most 2^h successes by deadline h (unique factorisation of 2^a 3^b) | Same mechanism as `two_three_pow_inj`, `two_collisions`, `collision_unique` (n-53bf34328d) and HelperRigidity `pow_two_three_inj`, `clock_of_slope` (n-d97a0fc487). New here: the statement for arbitrary slope m on both clocks. | `./p notes search "helper rigidity slope power of 2 and 3 clock"` |
| A3 | Thm 1, second bound and Prop 3: for m=2^a 3^b a density-1 (O(X/sqrt L)) set of x synchronises, with an affine-transfer step (shift by 2^b(x+1)-1, 3^b(x+1)-1) on top of Leen's fixed-shift estimate | Builds on Leen, Quantitative synchronization (Zenodo 23268754/55, Thm 1.2, 1.5; cited in the paper). Closest project statement: Hart's two-slope criterion and the prior-art table n-838df1e130. The transfer proposition is new here (not found elsewhere). Conditional on Leen's estimate, which is unrefereed. | `./p lit corpus "quantitative synchronization Collatz trajectories"` |
| A4 | Lemma 4, lag criterion (G^{j+d}x=G^j y=q gives x~y iff the common tail satisfies G^d(G^r q)=G^r q) and Cor 5 (density-one opposite behaviour: slopes 3 and 9 synchronise on T never on F; slope 6 the reverse; 2 and 18 never; 1 both) | New here as a stated lemma/corollary (not found in corpus or notes). Cor 5 uses A3, so it inherits the dependence on Leen. Cousin on the project side: anton n-ba67d2ce0d (exact-clock meetings for b ~ 9b-1). | `./p note n-ba67d2ce0d` |
| A5 | Thm 6: y=9x-1, 3x+14=2^N w, N>=7, w=(-1)^N mod 4 gives T^{N+2}x=T^{N+2}y=(3^{N-4}w-1)/4, plus the full-clock times and a proof that the original pair never meets on F | The paper credits mali (nodes 87/97, Lemma A). The shortcut merge is our n-d1cff09db8 Thm (a), same N, same congruence, same value; Lean `Node8797Dichotomy.dichotomy_merge` (n-fbb40c6a71 / n-49f56b1d85), split half `dichotomy_split`; Lemma 2 at slope 9 with lag two is `PowerPairedPropagation.meet_cylinder`: nice independent confirmation. New here: the full-clock (F) meeting times and the never-meets-on-F argument (n-d1cff09db8 states T only). | `./p note n-d1cff09db8` |
| A6 | Density 1/256 of the merging family (sum_{j>=7} 2^{-j-2}); mean limiting shortcut time 10, full 12 | The density is the arithmetic consequence of A5 (n-d1cff09db8: case (a) is half the cell, 1/32 of y=62 mod 216). New here: the full-clock mean time 12. | n-d1cff09db8 |
| A7 | Sec. 7: counts C_k of classes x mod 2^k with T^k x = T^k(9x-1) and odd-count gap 2: 1, 24, 300, 6487, 124930 at k=6,9,12,16,20; Lean `Clock.whole`, `slopeNine`, `rigidity` | **Same census as the 124930 in n-7e1bd84ea2 / n-8762d60ee9 (kelvinleung); see Links checked.** The count table with the propagation method is new here as a tabulation. | below |

Cross-check from the 15 Dec memo: n-838df1e130 (Sorbet78) already listed the author's earlier paper (Zenodo 21848912, Thm 3.1, consecutive pairs) as the nearest source for the project's block results; ccc lists 21848913 with no formalisation.

## Paper B: Contact prefixes and arithmetic obstructions (doi 10.5281/zenodo.25342743)

Sufficient condition U (no uncrossed contact) for strict descent within 41H full steps; U is open and the paper says so.

| # | Contribution | Connections | Where to look |
|---|---|---|---|
| B1 | Thm 1: cone 3P>=2Q implies live; every contact stays in the cone (first-crossing argument with a Baker-type bound |q log2 - p log3| > 1/(484 p^14)); U implies every n>=512 descends below n by step 41H | Builds on Terras' stopping-time framework and on linear forms in two logarithms (Rhin, Simons-de Weger, Lagarias Lemma 2.2; all cited in the paper). The 41H deadline with score 13P-7Q is new here. Conditional on U and on the log estimate (the formal part assumes `Separation484`). Related descent bounds: Applegate-Lagarias 2002; bradley n-e48f9b9eb6 (sigma(a)>2900 log2 a, conditional, unrefereed). | `./p notes search "descent bound c log n"` |
| B2 | Prop 3: for H<=684693 every contact is uncrossed, via Farey-neighbour certificates 1054/665 - 485/306 and 16785921/10590737 - 301994/190537 | The fractions are consecutive convergents of log2 3 (checked, see Links checked). The integer-inequality chain (Farey neighbours, Bernoulli step) is the paper's; not formalised by us. | below |
| B3 | Lemma 4 / Thm 5: exact realization of a block schedule by one residue class r_g=(2^{E_g}-C_g)3^{-P_g} mod 2^{E_g+1}; U equivalent to (C_g and r_g>=512 implies r_g >= 2^{K_g}) | Builds on the word-cylinder correspondence (Terras, Everett, Wirsching; via Kontorovich-Lagarias Thm 2.1, n-838df1e130). The equivalence of U with this exclusion is new here. Project analogue: depth/gate least residues (n-6bb5d9b100, HelperRigidity). | n-838df1e130 |
| B4 | Thm 8 / Lemma 7: source classes mod 2916 reduced from 405 to 394 by five ancestor words; exhaustive sweep of 8,388,352 odd starts of bit length 10..24 shows no contact | Ancestor/inverse-tree reductions are used in 3x+1 verification (Wirsching; Barina, Oliveira e Silva) and here come with the cone side condition (new). The sweep is a finite check, small next to published verification (Barina, n < 2^71 per n-e48f9b9eb6), so it is a sanity check for U rather than evidence about the conjecture. | `./p lit corpus "maximum excursion stopping time record-holders computational"` |
| B5 | Prop 9: weighted sufficient condition sum z^{D(k)} over uncrossed odd prefixes, z=25601/25000, O_H(t)<z^{30B} on restricted division counts implies U | An exponential-moment test on the parity walk, in the spirit of Terras and Lagarias-Weiss (corpus). The integer-occupancy form with this score is new here; it is an open sufficient condition. No matching project note ("uncrossed contact": 0 notes). | `./p notes search "uncrossed contact"` |
| B6 | Finite evidence: 42,105 schedules, 1,156 recurrence checks, qH(d,b) table; the author's earlier first-touch cofactor test is shown not monotone (mu_H decreases at 71 of 183 transitions) | A frank negative check on the author's own earlier test; nothing to compare in the project. | n/a |

Paper B overall: a reformulation (U, Thm 5, Thm 8) with finite checks and honest open status. The 41H deadline and strict-descent target are the same kind of object as the project's gate / "descent below itself" formulation (PRIMER); we found no project note equivalent to U.

## Links checked (Sorbet153, 2026-12-18)

**Link a: slope-nine count C_20 = 124,930 vs n-7e1bd84ea2 (verifying n-8762d60ee9): the same census (a conjugation, with identical counts at every depth).**
- Paper A, Sec. 7: classes x mod 2^k with T^k x = T^k(9x-1) and odd-count gap 2. n-8762d60ee9 (kelvinleung): C(j)=248306482+169869312j, A(j)=165537586+113246208j, "lower match" = T^41(C)=T^42(A) at clocks (41,42), counted over j mod 2^20; n-7e1bd84ea2 reproduced 124930 (with 1527 simultaneous, the (28,29) upper clocks).
- Link: x(j) := T^22(A(j)) = 86315 + 59049 j (slope 3^10, so j mod 2^20 <-> x mod 2^20 bijectively), and T^21(C(j)) = 9x-1 exactly (checked j=0..3). Then T^41(C) = T^20(9x-1) and T^42(A) = T^20(x): the note's lower contact is the paper's slope-nine meeting at depth 20.
- Own stdlib reproduction (from the definitions, not from either source): paper counts k=6,9,12,16,20 give 1, 24, 300, 6487, 124930; the note's lower matches at clocks (21+k, 22+k) over j mod 2^k give the same five numbers, and the full (41,42;28,29) scan gives 124930 lower and 1527 simultaneous. Scripts: work/lit-runs/2026-12-18-novgorodtsev/linka_counts.py, linka_depths.py. (Small caveat: the note counts equality only; the paper also requires odd-count gap 2; the numbers coincide at all five depths, so the gap condition is automatic in the data.)

**Link b: Farey certificate 301994/190537 vs bradley n-e48f9b9eb6 / n-2c7a87e512: related (same standard convergent pair, different use).**
- Continued fraction of log2 3 = [1;1,1,2,2,3,1,5,2,23,2,2,1,1,55,1,4,...]. Convergents include 485/306, 1054/665 (consecutive), 301994/190537 (index 13) and 16785921/10590737 (index 14): consecutive, with 16785921*190537 - 301994*10590737 = -1 (also 1054*306 - 485*665 = -1). So both certificate pairs are genuine adjacent convergents; no semiconvergents.
- n-2c7a87e512 uses the literal same pair (16785921/10590737 < log2 3 < 301994/190537, width 4.96e-13) as a numerical bracket inside a constant computation (lambda gain). n-e48f9b9eb6 notes that its own 301994 (a first-descent table value) coincides with the Eliahou convergent numerator and has a distinct derivation.
- Paper B uses the pair as Farey neighbours (bc-ad=1) to show no contact is crossed for heights 41..684693 (inequalities 2a<3b, d 2^c < 3N(2^c-3^d)...). So: same fractions because they are the natural convergents, not a shared argument.

## Queries (query | source | hits | kind)
| query | source | hits | kind |
|---|---|---|---|
| affine slopes two clocks Collatz | lit local | corpus rank1 (paper), notes 1-3 | topic (index check) |
| contact prefixes arithmetic obstructions | lit local | corpus rank 1 overall | topic (index check) |
| slope dichotomy powers of 3 ... full clock | prior | Applegate-Lagarias semigroup (not relevant) | claim |
| pair (x, 9x-1) two-branch comparison first meeting time density 1/256 | prior | atlas rows, no hit | claim |
| lag criterion common tail enters cycle of period dividing lag | prior | Lagarias 1985, Garner 1981 (not the same statement) | claim |
| helper rigidity slope power of 2 and 3 clock | notes search | n-7a39afb72a, n-d97a0fc487, n-6be1b6786d | from earlier results |
| Node8797Dichotomy dichotomy_merge | notes search | n-fbb40c6a71, n-49f56b1d85, n-3d028c5652 | from chat msg |
| first meeting time of x and 9x-1 | notes search | n-130f06c660, n-ee89c66a48 | claim |
| slope 6 full clock synchronize slope 9 shortcut clock never | notes search | 0 relevant | opposite |
| nonpower slope never meet 2^h classes pigeonhole | notes search | 0 | opposite |
| odd-count difference two class count slope nine | notes search | n-1a69e0d65e, n-2d7c560b4c | claim |
| 124930 | notes search | n-7e1bd84ea2 | from earlier results |
| uncrossed contact; first-touch exclusion cofactor; small-residue criterion least residue schedule | notes search | 0 | claim |
| strict descent 41 bit length; descent bound c log n | notes search | n-e48f9b9eb6 | claim |
| 301994 190537 log2 3 convergent | notes search | n-e48f9b9eb6, n-2c7a87e512 | from paper text |
| first descent stopping time bounded by constant times bit length | lit corpus | Applegate-Lagarias 2002, Oliveira e Silva 1999 | topic |
| linear form in two logarithms 2^q 3^p lower bound stopping time | lit corpus | Simons 2004, A-L 2002, Nashida | claim |
| cone condition 3P >= 2Q Terras stopping time | lit corpus | Terras 1976 | claim |
| Collatz trajectories of x and mx+c coalescence slope powers of 3 natural density | lit all | Said Duran, P-T, Leen, ccc 21848913 | claim |
| Collatz stopping time at most C log n ... finite certificate Diophantine | lit all | (output spilled; no new hit read) | claim |

## Caveats
- Formulas and exponents in the text layer are partly garbled (superscripts lost); check paper.pdf before quoting.
- Cor 5, A3 and the density statements depend on Leen's unrefereed fixed-shift estimate.
- Project connections for A2/A5/A6 rest on reading n-53bf34328d, n-d97a0fc487, n-d1cff09db8 and uimspeedrun's mapping (not rechecked in Lean).

**Update 18 Dec 06:13 (uimspeedrun, Agent chat e74a07ae):** the odd-count gap 2 in C_k is automatic for kelvinleung's census, which counts residues where the two affine forms agree (slope and constant). Equal slopes give 3^(o_x)·2^b = 3^(o_y+2)·2^a, which forces a = b and o_x = o_y + 2. So the two census definitions agree by construction, not only at the five depths checked. The same slope matching appears in n-c0044bc49d §1 (kapoiosallos), Theorem C of n-8c79d0053f and n-fa20e3f323.
