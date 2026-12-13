# Literature follow-up (backlog #113 rerun), Sorbet32, 13 Dec 2026

Scope: the ten questions of work/strategy/lit_queries.md. Nothing here says anything about how close the conjecture is. "Abstract only" = full text not read. Refereed = journal; unrefereed = arXiv preprints, Zenodo, Palomar/PA/hex.
Full text read this run: Ellison 1971 (Thm 3; saved as work/library/ellison1971). Library summaries (statements read earlier by other workers) re-used for Monks 2012, Petojevic-Tamura, Yolcu et al., Novgorodtsev.

## Q1. Finite stopping time on structured sparse families (2^n-1 etc.)
- Answer: no proof technique for a family like 2^n-1 beyond the initial (3/2)^n phase was found. The closest item is empirical: Eliahou, Fromentin et al., "Is the Syracuse falling time bounded by 12?" (Nathanson, Merca eds., 2022; zbl 1508.11036, refereed). Abstract only: computational and heuristic evidence, studied 2^l-1 for l <= 500000, conjectures that for n >= 2^500 at most four jumps (T^(bitlength)) are needed to fall below n. That is a conjecture, i.e. these families are treated as open-in-general, checked numerically.
- Searches for MO/arXiv statements "infinite explicit family proved to reach 1" returned nothing (opposite query: 0 hits).
- Sure: medium that no classical theorem exists (absence in zbMATH/arXiv/MO is not proof). Decision impact: supports "D2's per-address target is at least as hard as the Eliahou-Fromentin conjecture on 2^l-1"; cite it as the statement of that difficulty.

## Q2. Density theorems restricted to subsets
- Korec 1994, "A density estimate for the 3x+1 problem", Math. Slovaca 44, 85-89 (zbl 0797.11027): abstract is about asymptotic density (abstract only). Tao 2022, Forum Math. Pi 10 (zbl 1502.11035): almost all orbits attain almost bounded values (logarithmic density). Krasikov-Lagarias, arXiv math/0205002: lower bound on #{n<=x reaching 1}. No result found that holds inside residue classes mod 2^k with k growing (arXiv query with "progression/residue class": 0 hits; "Tao ... sparse" on MO: 0 hits).
- NEW, unrefereed but Lean-checked by comparator (statement unreviewed, read as stated in the abstract only): Palomar registry, A. Banthia, "Collatz density by additive routing" (PALOMAR-2026-12-13-000034, github anotb/collatz-density-local): for every N, at least floor(N/2^(2^2560)) odd n in (N/5, N) reach 1 within 10.42818 ln n steps; earlier 1/2^2^2^87 and 1/2^2^2^116 versions improve "Kenny Lau's explicit positive-density theorem (1/2^2^2^163), formalized by Axiom Math". Method: 3-adic/Fourier, Plunnecke-Ruzsa, fixed binary time. Also ProofAtlas (AI-produced, unrefereed) "Natural-density Collatz descent" (natural density one fall below every diverging threshold in log time, Rhin phase gap input). These are positive-density statements with explicit but astronomically small constants; they live on windows (N/5, N) and say nothing about a density-zero family.
- Sure: medium-high that no refereed uniform-in-residue-class almost-all theorem exists in the sources searched. Decision impact: D6 can report "none found; only global density results" as the answer to (i); the Banthia/Lau Lean density statements are the only formalised density results seen, worth reading as statements before anyone cites them.

## Q3. Rational cycles and 2-adic periodic addresses
- Lagarias, "The set of rational cycles for the 3x+1 problem", Acta Arith. 56 (1990) 33-53 (zbl 0773.11017); Halbeisen-Hungerbuhler 1997 (optimal bounds on length of rational Collatz cycles); Bernstein-Lagarias, "The 3x+1 conjugacy map" (zbl 0876.11008; conjugacy to the 2-adic shift on Z_2); Bernstein 1994 (non-iterative 2-adic statement, zbl 0803.11019); Applegate-Lagarias, "The 3x+1 semigroup", J. Number Theory 117 (2006) 146-159: backward iteration semigroup equals all positive rationals a/b with 3 not dividing b (abstract only, refereed). MO 498525 (2025, question) asks whether the conjugacy map extension would prove "Lagarias' periodicity conjecture" (every periodic 2-adic number has a periodic Collatz orbit), so classification of periodic addresses is posed as OPEN there.
- ccchallenge.org: Lagarias 1990 and Halbeisen-Hungerbuhler 1997 are "ready to be audited" (not formalised); Bohm-Sontacchi 1978 is formalised (audited).
- None of the abstracts gives a closed formula enumerating preimages with denominator 3^k of integer cycles. I did not read the Acta Arith. text (paywalled).
- Decision impact: not shown to change it; the semigroup result is the nearest "generated, not searched" statement for backward orbits and is worth a full read by whoever does D1.

## Q4. Exact merge identities with a variable clock
- Petojevic-Tamura, arXiv 2611.39424 (unrefereed; theorem statements in library summary, proofs unread): balanced coalescence for generalised maps; f_n(c) ~ n^(-1/2) for additive shifts c; Thm 13.46: one almost-surely coalescing shift forces the whole obstruction lattice d_r Z. It concerns additive shift with equal branch counts, not a two-parameter T^f(an+b) = T^g(cn+d) schema.
- Garner 1985, "On heights in the Collatz 3n+1 problem" (zbl 0566.10009, refereed): construction of infinitely many pairs of consecutive integers with the same stopping height (abstract only). Cadogan 2000, Burson 2019/2020 (arXiv 2005.09456, numerical coalescence of n = 0 mod 2, 2 mod 3), Novgorodtsev 2026 (Zenodo, unrefereed: density-1/8 family, merge at step 2t+3) are already in the library.
- Opposite (never merge): MO "trajectories never merge pair" gave only a cycles answer (mo:78124a), nothing relevant.
- Sure: medium. No general written-down family found. Decision impact: D2 stays "discover/instantiate" but Garner + Novgorodtsev are the prior art to cite; Petojevic-Tamura Thm 13.46 is a rigidity statement worth a read for the multiplicative-shift question.

## Q5. Induced maps / first return maps on a residue class
- arXiv query (first return / induced map / renormalization): 0 hits. zbMATH return-map query: only Lagarias's bibliographies and Applegate-Lagarias. Exa: Zarnowski, "The congruence structure of the 3x+1 map" (Fibonacci Quart. 2008, no abstract shown) and two Ren papers (residue-class partition; unrefereed-type, abstract not shown). Not read.
- Answer: nothing found. Decision impact: none; absence only.

## Q6. Automated termination for mixed-base rewriting
- Yolcu-Aaronson-Heule, arXiv 2105.14697, J. Autom. Reason. 2023 (refereed): matrix interpretations (dimension <= ~5, natural/arctic) via SAT prove termination of the 11 one-rule-removed subsystems of T; scale ~10 rules, no side conditions mod 2^k; code github.com/emreyolcu/rewriting-collatz (not run). Tiwari, arXiv 2108.06922: reformulation aimed at termination tools (abstract only).
- Opposite (size-change termination for arithmetic): 0 hits.
- Decision impact: a few-hundred-rule system with mod-2^k guards is beyond the demonstrated scale; a one-residue-class sub-system is the in-range test. A $5 run is a pilot, not an expected win. S2 citations lookup was not available (no key).

## Q7. Size of exceptional 2-adic sets
- arXiv "Hausdorff dimension" + Collatz: only Chang 2026 (arXiv 2603.11066, LLM-assisted, unrefereed, 29 "paradigms"; abstract only). "countable/divergent/2-adic": Vasilyev, arXiv 2611.10311 (family of Collatz-type maps T_S; abstract not matching the question). MO: 0 hits. Akin 2004 (zbl 1067.37013) surveys the 2-adic ergodic approach.
- Answer: nothing on the dimension of non-coalescing or exceptional address sets. Decision impact: none.

## Q8. Lower bounds |2^a - 3^b|
- VERIFIED by full text: W. J. Ellison, "On a theorem of S. Sivasankaranarayana Pillai", Seminaire de theorie des nombres de Bordeaux 1970-71, expose 10 (numdam STNB_1970-1971____A10_0), Theorem 3: |2^x - 3^y| > 2^x e^(-x/10) for all positive x not in {1,...,11,13,14,16,19,27}. So the constant quoted from memory in n-c732f02d23 (x > 27, exponent -x/10) is right. Its proof uses Baker's theorem plus continued fractions; lemma lists all near-solutions (e.g. (46,29), (65,41), (84,53)). Saved: work/library/ellison1971.
- Simons-de Weger, Acta Arith. 117 (2005) 51-70 (zbl 1136.11019): bounds for m-cycles, abstract only.
- Decision impact: no fix to n-c732f02d23 needed. The bound is exponential-type loss (e^(-x/10)), so it excludes only meetings with very small differences; sharpening for "no later meeting on a family" needs the specific 2^i vs 3^j gap per family.

## Q9. Sparse sufficient sets
- Monks, Monks, Monks, Monks, "Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph", arXiv 1204.3904 / Discrete Math 2013 (zbl 1275.11050, refereed). From the library summary (theorem statements, proofs unread): Thm 2.1, for any f and a, d, {2^f(n)(a+dn)} is sufficient; Cor 2.2 (a+dn)2^n is a sufficient set of density zero. Monks 2006 (Proc. AMS 134, zbl 1160.11005): every arithmetic progression is sufficient. ccc: Monks 2006 "being formalised", Monks 2012 no formalisation listed.
- No theorem found saying sufficiency can never shrink difficulty (zbMATH/arXiv/MO "density zero impossible": 0 hits).
- Decision impact: yes, for citation: a density-zero sufficient set is in print (Cor 2.2), so uimspeedrun's criterion would be an instance of "sufficient set" in Monks' sense; sufficiency is only reachability of the orbit of a member, so the induction still needs its own descent.

## Q10. Formalised anywhere; analogy search
- ccc: "Terras --status formalised": 0 hits; Korec (3 papers) none; Bohm-Sontacchi 1978 formalised; Monks 2006 in progress. formal-conjectures (fc): only the statement of the conjecture and CollatzLike (2^n not a sum of distinct powers of 3) - statements, not the density or interval induction. Palomar: the three Banthia density entries above (Lean, statement unreviewed). lts: Wikipedia Collatz open; two MO items open.
- Analogy search (well-founded order + union-find certificate): arXiv and MO 0 hits.
- Decision impact: no existing formalisation of the interval induction found; the Banthia/Lau density files are the nearest Lean artifacts (statements only, not read in full).

## Top 5 worth acting on
1. Cite Monks et al. Cor 2.2 for density-zero sufficient sets (Q9); check uimspeedrun's set against Thm 2.1 form 2^f(n)(a+dn).
2. Cite Eliahou-Fromentin et al. 2022 for 2^l-1 families being conjecture-level (Q1); quote the "four jumps" conjecture as the standard of difficulty.
3. Read Petojevic-Tamura Thm 13.46/13.49 in full for the multiplicative-shift coalescence question (Q4), plus Garner 1985 prior art.
4. Have a worker read the statements of Banthia's Palomar entries (Lean density theorems) and Lau/Axiom's earlier file before D6 says what is formalised on density (Q2).
5. Q8: n-c732f02d23's Ellison constant is correct (full text, Thm 3); no edit needed.

## Feedback on the new abstract output
- Helped: the abstract under each hit decided relevance without opening anything (Eliahou "2^l-1 for l <= 500000", Palomar density entries, Monks); Palomar and Applegate-Lagarias hits were decisive.
- Still missing: many hits show "(no abstract)" (Cadogan, Zarnowski, Ren, Exa); MO hits show only a mid-answer excerpt; zbMATH reviews often truncated. I ran with the preview length, then the coordinator switched to full abstracts mid-run; I did not re-run all queries.
- Also: S2 queries are skipped without a key, so "who cites X" questions (Q2, Q6) are unanswered; an arXiv-listing fallback for citations would help.

## Queries table
| query | source | hits | kind |
|---|---|---|---|
| 3x+1 stopping time special form (11B83) | zbmath | 5 (Eliahou) | topic |
| Collatz Mersenne 2^n-1 trajectory | zbmath | 3 irrelevant | topic |
| abs:Collatz AND (2^n-1 or Mersenne) | arxiv | see raw1 | topic |
| collatz stopping time 2^n-1 / family infinite proven | mo | 0-1 | topic / opposite |
| 3x+1 density estimate almost all | zbmath | Korec, Tao, Applegate-Lagarias | topic |
| abs:Collatz AND logarithmic density AND progression | arxiv | 0 | claim |
| Tao almost all cannot be improved sparse | mo | 0 | opposite |
| Collatz reciprocal sums | hex | 3 irrelevant | lead |
| natural density log-time descent | pa | 3 | lead |
| collatz --msc 11B83 --since 2026-12-01/10 | palomar | 3 Banthia | lead |
| au:Krasikov AND abs:3x | arxiv | 1 | lead |
| 3x+1 rational cycles; conjugacy map 2-adic | zbmath | Lagarias, Bernstein, Akin | topic |
| 2-adic periodic/rational | arxiv | 3 irrelevant | topic |
| 2-adic conjugacy rational points periodic | mo | 1 (498525) | topic |
| rational cycles | ccc | 4 | topic |
| consecutive integers same stopping time | zbmath | Garner, Wagon | topic |
| coalescence | zbmath / arxiv | Cadogan; Petojevic-Tamura, Burson | lead |
| trajectories never merge | mo | 1 irrelevant | opposite |
| merge clock | local | 4 | topic |
| first return / induced map / renormalization | arxiv | 0 | topic |
| return map induced transformation | zbmath | 3 | topic |
| first return map residue class | exa | 3 | topic |
| matrix interpretation / termination / rewriting | arxiv | Yolcu, Tiwari | topic |
| collatz --owner emreyolcu | gh | 3 | lead |
| Hausdorff dimension | arxiv/zbmath/mo | 1/0/0 | topic |
| 2-adic divergent countable | arxiv | 1 | opposite |
| Ellison 2^x-3^y; Pillai | zbmath/crossref/web | Ellison paper found via web/numdam | topic |
| linear forms in two logarithms 2 and 3 | zbmath | Laurent, Mignotte | topic |
| Simons de Weger m-cycles | zbmath | 1 | lead |
| sufficient set 3x+1 (+ arithmetic progressions) | zbmath/arxiv/mo | Monks 2006, 2013; 0; 0 | topic / opposite |
| Terras --status formalised; Korec; Monks | ccc | 0; 3; 3 | topic |
| Collatz | fc, lts | 3, 3 | topic |
| well-founded union-find certificate; induction on order graph | arxiv/mo | 0/0 | topic |
| s2 --cites (Yolcu) | s2 | skipped, no key | topic |
