# Paper ideas (running list)

Started 23 Dec 2026 at the user's request: collect clean, well-packaged, helpful paper IDEAS first; drafts come later.
Each entry: one-sentence claim, what it rests on (notes, Lean, data), status, novelty risk, what's missing, venue fit.
Venue notes: work/publishing-bar/NOTE.md (Hexagon first, code DOI on Zenodo; human author with ORCID; AI-use section).
Ranking key: clean (one idea, honest scope) · helpful (others can use it) · ready (how much is already checked).

## Ranking (Dingus178, scout pass, 23 Dec 2026)

Scores 1–5. clean / helpful / ready: higher is better. risk = rediscovery or priority risk: higher is worse.
These are a scout's readings of our notes, memos and digest lines, not verified mathematics.
Novelty checks done in this pass: GitHub only (`gh search repos` with 12 short queries, `gh search code` with 5; repo search
matches names and descriptions only, so an empty result is weak evidence). One neighbour found, for #8. **No `./p lit all`,
`./p lit local` or `./p prior` pass was run on entries 7–11** (context cap reached): each needs one before drafting.
Seed 1's lesson applies to all: a GitHub repo can hold the result weeks before any note or paper does.

| Rank | # | Idea | clean | helpful | ready | risk | Why here |
|---:|---:|---|:-:|:-:|:-:|:-:|---|
| 1 | 2 (+8, 9) | Impostor controls, with the barrier theorem as its core | 4 | 5 | 4 | 2 | Ours alone; 50 runnable controls already written; a stated theorem (8) gives it a spine; saves other people time |
| 2 | 7 | No cycle reducible by binary returns (joint, @anton's theorem) | 5 | 4 | 4 | 3 | One theorem; Lean chain landed with one published bound as hypothesis; contains Steiner's 1-cycle case. Needs anton's OK and lead |
| 3 | 8 | Barrier for cycle arguments (stand-alone form) | 5 | 4 | 3 | 3 | Short and exact; lemmas probably classical, and a 15 Dec repo works nearby; value is the stated grammar |
| 4 | 9 | One-point surgeries: what a proof must use | 4 | 3 | 3 | 2 | Clean no-go with explicit witnesses, elementary; small enough to be a section of 2 |
| 5 | 11 | Kernel-checked cycle toolkit (Lean release) | 3 | 4 | 4 | 3 | Not a paper by itself; the tagged release that 1 and 7 cite. Cheap, do it first |
| 6 | 3 | Where routes die (survey), with the "+1 enters" table | 3 | 4 | 3 | 1 | Useful map; many authors to credit; better after one theorem paper is out |
| 7 | 1 | Survivors of the low-complexity exclusion (rewritten) | 3 | 3 | 2 | 4 | Core bound is Pusalkar's (SAME); what is left is real but smaller, and one piece is not yet compared |
| 8 | 10 | abc and S-unit bounds on cycle identities | 3 | 3 | 3 | 3 | Timely control plus Lean statements; statement (a) must be restated from the Lean files |
| 9 | 4 (+6) | Rosetta + knowledge graph as one resource deposit | 2 | 5 | 3 | 1 | High use, but a living table is a resource, not a theorem paper; consent from many |
| 10 | 5 | Experience report | 2 | 3 | 3 | 1 | Not mathematics; different venue |

Suggested order (Hoped, user decides): 11 (release) → 2 with 8 and 9 inside it (first preprint, ours alone) → 7 if anton agrees → 1 as a short follow-up that credits Pusalkar.
Demoted: 1 (from "new bound" to "refinements and survivors"), 4 and 6 as stand-alone papers (merge into one resource record), 5 (kept, lowest).

## Candidates

### 1. Survivors of the low-complexity cycle exclusion: Theorem S, the 9/8 transfer, and exact refinements (REWRITTEN 23 Dec, Dingus178, after Pandoro365's verdict)
- Prior art, stated first: the core bound of the original seed (a cycle's parity word has many distinct factors of each length, slope γ = log 3/log(3/2); our Theorem 2 and its count lemma) is **Theorem 24.1(a) of samarthpusalkar/collatz-effort** (docs 23–24, commits 9 Dec 2026, GitHub-timestamped), same proof, with their own Lean at the rational slope 306/113. Their 24.1(b) is the single-length exclusion (slope 2.7, O(log² K) threshold), 24.2 a multi-valley version, and they state the positive-entropy barrier informally. Verdict SAME: work/p365-collatz-effort/COMPARE.md (Pandoro365). The method's older credit is Dubickas 2009 Thm 5 (work/lit-dubickas/MEMO.md).
- Claim (what is plausibly still ours; each item to be confirmed against their docs line by line): (i) **Theorem S**: an explicit positive-entropy family of words that provably survives the method, i.e. a proved instance of the barrier Pusalkar states informally; (ii) at slope 1/2 the survivors are @matthewhart's 9/8 climb closed into a loop (n-a7b4441d80; **not yet compared** with the repo); (iii) refinements of the bound: the exact level sandwich with offset μ, the sharpness remark, the window form, criterion (E), and the general-slope corollary with Rhin giving an O(log K) threshold with explicit K₀ (theirs is O(log² K) at one length); (iv) Lean with the exact irrational γ and Rhin as an explicit hypothesis.
- Original seed claim, kept for the record: "a 3x+1 cycle's parity word has at least min(S, γ(L − log2 m − λ) − 1) distinct factors of each length L, γ = log 3/log(3/2); with Rhin, no cycle has complexity ≤ αL + β < S beyond an O(log K) length."
- Rests on: n-d0ae4bd635 (+ errata), n-764a718210, n-989279b6f9, n-a7b4441d80, n-0a892ca463; Lean: LocalTwoAdicRepeatBound, CycleLevelSandwich, CycleComplexityRhin, CycleComplexityAllLambda, DelayedJumpNormalForm, DelayedJumpBlocks.
- Status: audited (work/d176-audit/AUDIT.md): unconditional bound Lean-checked as stated; corollary Lean-checked with Rhin as hypothesis; λ gap repaired on paper (Lean in progress, Duet job 6); **Theorem S, now the headline, has no full written proof yet.**
- Novelty risk: HIGH for the bound (known, SAME); MEDIUM for Theorem S and the transfer until (ii) is compared and a lit pass is run on "positive entropy" survivors.
- Overlap with #7 to settle (Hoped, not checked): periodic Sturmian (Christoffel/Beatty) words have two return lengths at every derivation step, so the Beatty family of n-f652709347 is probably inside anton's reducible family and excluded there too. Earlier exclusions of the Christoffel family to cite: Knight and the ledger's `SturmianPacking` (n-329c0e76ad), `SturmianSurvivors` (authors not checked here).
- Missing: Theorem S written in full; the 9/8 transfer compared with the repo; Rhin ⇒ RhinTwoLogBound written out; a note to Pusalkar (courtesy, and to ask whether a joint statement of the barrier makes sense; the 9/8 part also needs @matthewhart's OK).
- Venue: Hexagon short note, title naming the survivors, not the bound; "Comparison with prior work" section quoting 24.1 and 24.2 by number. If Theorem S does not survive its write-up, this becomes a Lean-formalization remark inside #11.

### 2. Impostor controls for cycle arguments (methods note)
- Claim: every argument that excludes 3x+1 cycles must fail in the worlds 3x+d (and 3x−1) where cycles exist; a small test suite catches most wrong cycle proofs, with worked examples of where real arguments stop.
- Rests on: docs/CONTROLS.md, the impostor page (artifact MZ9vu5n9FK8hGGzYZmSbaZ), n-96a32bac93, n-b190b21d83, n-e72fb1d37d, n-46a6847814; the audit's 3x+d replays (work/d176-audit/check.py).
- Status: material exists; never written as one piece.
- Novelty risk: LOW as a contribution (methodological; the idea of testing on 3x+d is folklore, cite Lagarias 3x+d papers); value is the packaged, runnable suite.
- Venue: Hexagon short note (5–10 pp) + code DOI.
- Dingus178 (sharpen): give it one theorem as a spine instead of "a suite": the barrier theorem of #8 (every parity word is an integer cycle of some 3x+d; arguments valid on rational cycles with denominator prime to 6 exclude nothing). Organise the suite by what each control removes: world transfer (CONTROLS rows 1, 24), reflection (16), lattice and integrality (2, 3), W+ = 3x + (2^485 − 3^306), a d > 0 world whose cycle minimum is 2^491.2, above any verified range (row 40, n-4851607ea3), lag coset law (row 25, three-line proof), surgery worlds (#9). docs/CONTROLS.md has 50 rows with scripts; work/matrix/ holds a pre-registered run (104 predicted cells logged before any run, 84 of 97 right), worth a section. Credit and consent: the q-blindness test is C. T. M. Clack's (work/positive-ingredients), 3x+1091 is @svenullrich's (n-4b1f068a30), balanced-word worlds follow @kolpakovalexander's planted (485,306) control. Classical sources to compare (from memory, not re-opened here): Lagarias 1990 on rational cycles, Belaga–Mignotte's 3x+d cycle census.

### 3. Where Collatz routes die: one hard case, three cores (survey)
- Claim: 25 routes (ours and others') end at residuals that collapse into three cores: no positive integer cycle point (Core I), no divergence (Core II), and their conjunction (Core III, via a Lean equivalence); with the known relations between them.
- Rests on: n-5838102e42, work/p297-one-hard-case/CATALOGUE.md, Row314Ray40ThreeGates.open_steps_iff; Dingus177's relations map (running).
- Status: catalogue posted; cross-core relations and literature being mapped now.
- Novelty risk: LOW (survey); credit every route's author.
- Venue: Hexagon survey; pairs naturally with #4.
- Dingus178 (sharpen): its backbone should be the table "where +1 enters": routes × mechanisms × controls (n-4851607ea3; seven mechanisms, 15 routes), on top of the counterexample property catalogue (n-433b909196, n-fa81f5b7d0, 46 rows; the catalogue idea is @anton's, the priority is @erichou's steer) and the barriers × approaches grid (n-0fe421d002, work/barriers-table). A possible section: all-or-nothing statements (the √k saving is zero or ≍ 2^k/√k, n-178f647b57 §1; SmallLateMass ⇔ noDivergentOrbit, n-d50059cdcd; Lean `SlowShareCircularity`), which rest on Mazur's lower-density theorem and @matthewhart's criterion. Joint by nature: needs OKs.

### 4. A Rosetta stone for machine-era Collatz results (dictionary/survey)
- Claim: ~180 project results matched to their classical names and sources (Same / Special case / Cousin / New?), so readers can tell rediscovery from progress.
- Rests on: docs/ROSETTA.md, the Ideas/Rosetta page (TSDw1x8vcUALkXJAdPdeZr), the prior-art sweeps.
- Status: living table; needs curation and a narrative.
- Novelty risk: LOW (survey), high usefulness; must credit many contributors and get their OK.
- Venue: Hexagon; could merge with #3.
- Dingus178 (demote as a paper): a living table is a resource, not a theorem-sized unit. Proposal: deposit it with #6 as one versioned Zenodo resource record (table + graph + the 145 result cards of work/result-cards + work/paper-lean-map/MAP.md) and let #3 cite it. Only two rows are graded "New?" (ROSETTA lines 59 and 106), which is itself the finding.

### 5. How an agent fleet worked on Collatz (experience report, not math)
- Claim: costs, what produced outside attention per dollar, model choice by task, failure modes (rediscovery, unchecked claims), and the controls that caught them.
- Rests on: Insights page (5t6L9E9UVQVxoULgSr4MBJ), log/workers.jsonl, work/insights/.
- Status: data exists; page refreshed 23 Dec.
- Novelty risk: low; venue question (cs/AI venue, blog, or Hexagon's AI-provenance section?).
- Dingus178: kept, lowest priority for a mathematics venue. Its strongest piece (pre-registered predictions, controls that caught errors, and now the seed-1 rediscovery as a worked failure case) is better used inside #2.

### 6. The Collatz knowledge graph and corpus (data paper)
- Claim: an open dataset of ~3.5k project notes/Lean files/papers with citations and PageRank, nightly on HF (principia-math/collatz-knowledge-graph).
- Status: exists; card/structure changes need the user's OK.
- Venue: data venue or Zenodo dataset record with a short description.
- Dingus178 (merge): fold with #4 into one resource record; see #4.


## New candidates (Dingus178, 23 Dec 2026)

Labels as in our notes: Lean = landed and named; Paper = written argument, not Lean; Computed = exact scripts. Nothing below says the conjecture is close: every item is a necessary condition, a no-go for a stated class, or tooling. I read the notes' openings and our memos, not every proof.

### 7. No 3x+1 cycle is reducible by binary returns (JOINT: @anton's theorem; needs his OK and probably his lead)
- Claim: code the parity word of a cycle by return blocks (pick a letter A; if the gaps between successive A's take exactly two values a < b, recode by AB^a, AB^b; repeat). No nontrivial positive cycle reaches a singleton this way, for any sequence of choices; so every such cycle has a coding in which both letters have at least three return lengths. Steiner's 1-cycle theorem is the one-step case.
- Rests on: @anton n-2c042a003c (incidence determinant, Paper); our audit n-4247f72fd8 (no gap found); our completions n-57dcb1f1eb (minimal reducing chain closes the d = 1 gap; "last step d ≥ 2" is false for 34 words, S ≤ 16), n-354a9642bb (two-block identity Δ(A,B)·N_A = D·q), n-0a92bd9622 (reducible words number at most 2^{O(log² S)} and at least S^{Θ(log S)}), n-01a5160236 (irreducible words have density 1), work/p292-hercher-mcycles (dictionary with m-cycles: m = 1 is Steiner, m = 2 is reducible or stuck). Lean, all landed: `ReturnIncidence`, `ReturnIncidenceSize`, `ReturnIncidenceHeights`, `BlockCommutatorCocycle`, `ReturnIncidenceEightRChain`, `ReturnIncidenceEightReducible.eight_of_reducible`, `ReturnIncidenceReducibleCutoff` (S < 10^12 under Matveev), `ReturnIncidenceRhinCutoff.no_reducible_cycle_of_rhin` with `shortCycleCheckSmall` unconditional (n-57d63a50ba), `ReturnIncidenceMatveevOnly` (n-da910441b8).
- Status: Lean-checked with one published transcendence bound (Rhin's exponent 13.3, or Matveev) as an explicit hypothesis; the finite remainder is kernel-proved without native_decide. The excluded family has density 0 among words, and our own note says so.
- Novelty risk: MEDIUM, lit pass not run. Return words and derived sequences are classical (Durand; Sturmian theory); the Collatz use was not found by Sorbet274/275 on neighbouring statements. GitHub: no repo for "collatz return word(s)", "collatz derived sequence cycle", "collatz christoffel", "collatz sturmian"; no code hit for two phrase queries (weak evidence). To run: `./p prior n-2c042a003c`, lit on "return words 3x+1 cycle", and a look inside samarthpusalkar/collatz-effort for a return-word section.
- Missing: anton's consent and authorship plan; Rhin's original page read (n-3815f7505f lists the citation traps); the exact relation to #1 (which family contains which).
- Venue: Hexagon + Lean release (#11); a Palomar entry for `no_reducible_cycle_of_rhin` fits.

### 8. A barrier for cycle arguments: every parity word is a cycle somewhere, and the verified range comes for free (core theorem of #2; could stand alone at about 5 pp)
- Claim: (i) every primitive word w with Δ = 2^S − 3^K > 0 is the word of a positive integer cycle of 3x + d_w, d_w = Δ/gcd(Δ, N_w); (ii) every element of a positive cycle of 3x+d at (S,K) is at least d·(3^K − 2^K)/Δ ≈ d/Λ, so past that floor "above the verified range" follows from positivity alone (2^73.25 at the first band pair); (iii) hence an argument whose inputs hold for positive rational cycles with denominator prime to 6 holds for every word at (S,K) and excludes none. What singles out d = 1 is gcd(N_w, Δ) = Δ, a condition at the primes of 2^S − 3^K (all ≥ 5), invisible to 2-adic, 3-adic and real window data.
- Rests on: n-96a32bac93 (Pandoro348; Lemma 1 and the barrier theorem, Paper + Computed; it has 3 errata, read them), work/p312-cycle-classes §1(a), n-4f2b4e89b6 §1–2 (Dingus172: conserved prime-to-6 denominator; 5,274 exact rational witnesses for k ≤ 12, with a mutated-denominator control that is rejected every time), n-4851607ea3 (W+), Lean `CycleOffsetEquation.cycle_eq` and `CycleOffsetConverse`.
- Status: paper proofs, elementary; exact replays exist; the cycle equation in both directions is Lean. The barrier statement itself is not Lean.
- Novelty risk: MEDIUM. The note itself calls Lemma 1 "surely classical, no priority claimed"; Lagarias 1990 (rational cycles) and Böhm–Sontacchi are the sources to compare. GitHub neighbour found: **absolutelies/collatz-rational-cycles** (created 15 Dec 2026; "rational Collatz cycles, parity-word constructions, denominator bounds", explicit words whose reduced denominator stays large, PROOF.md + verify.py). README read only; different aim (constructions, not a barrier statement), but compare before drafting and cite it.
- Missing: comparison with Lagarias 1990 theorem by theorem and with that repo's PROOF.md; one clean statement of the excluded grammar with its "Not excluded" line; the decision whether this is §2 of #2 or its own note.
- Venue: Hexagon short note, or the theorem section of #2.

### 9. One-point surgeries of the 3x+1 map: what a proof must use at every point
- Claim: for every u prime to 3 outside {1, 2, 4, 8} that reaches 1, let T_u = T except T_u(u) = n*(u), the least integer whose orbit contains u. Then the cycle {1,2} is untouched, every n < n* reaches 1, n* is the least non-reaching integer, and the label "avoids u" is T-invariant at every point except u. So an argument all of whose hypotheses survive one failure of invariance (least-element, first-failure and bounded-future statements included) cannot prove a statement equivalent to the conjecture; the number J(u) of true steps before the defect is unbounded.
- Rests on: n-178f647b57 (Dingus120; Proposition 1 proved on paper, five u computed to k ≤ 26; write-up n-3940484b97), CONTROLS row 37; related one-point plants n-5899ec0961 (delete the inverse edge at 341), n-3d14772311 (T(20):=9, T(92):=47), n-83136719bc (escape rays). Lean used: `ReachesOneLowerDensity`. The note's application to the √k saving leans on @anton's Statement D (Paper) and is his context; the surgery construction stands without it.
- Status: Paper + Computed; not Lean; one reader.
- Novelty risk: LOW–MEDIUM, lit pass not run. Changing a map at finitely many points as a counter-model is old in spirit. GitHub: nothing for "collatz counter-model planted" (weak evidence).
- Missing: a second reader on Proposition 1(c),(d); a headline statement free of the project's √k criterion (for instance "a least non-reaching integer with a prescribed true glide"); lit pass.
- Venue: a section of #2, or a 4–6 page Hexagon note.

### 10. abc and S-unit bounds on whole cycle identities: Lean bounds and one control
- Claim: (a) run-growth bounds for parity words follow unconditionally from Evertse's S-unit corollary, and in another form from abc (Lean, hypotheses explicit); (b) control: the r-lap tuples of the trivial cycle, (4^r, −3^r, −4^i·3^{r−1−i}), satisfy every hypothesis of many-term abc and S-unit statements (zero sum, gcd 1, no vanishing subsum, radical 6) and lie in the exceptional set for every r, so no n-uniform bound applies to whole cycle identities; fixed-length uses are unaffected.
- Rests on: n-be3218d283 (Dingus113; 3 errata), n-9b3ea4da8d (Dingus122), docs/TOOLKIT-ABC-VOJTA-RH.md, CONTROLS row 38; Lean `RunGrowthEvertse`, `RunGrowthAbc`, `DBPrimeEvertse`, `TrivialCycleLapAbcControl` (`lap_mem_exceptional`, `not_uniformManyTermAbc`). Neighbour to cite: @matthewhart n-0761b91ac5 (cycles with a fixed number of runs under a sharp higher abc).
- Status: Lean landed for (a) and (b). I did not re-read the plain-language statement of (a) from the Lean files: restate it before anything else.
- Novelty risk: MEDIUM. With effective abc available, others will write "abc and Collatz cycles"; the control is the part most likely to stay ours. GitHub: no repo for "collatz abc" or "collatz abc cycles", no code hit for "collatz lap abc exceptional" (weak evidence). Lit pass not run.
- Missing: exact statement of (a) with constants; what abc gives against Rhin/Baker at reachable sizes (work/abc-map/baker_vs_abc.py); lit pass.
- Venue: Hexagon short note; (b) alone also fits inside #2.

### 11. A kernel-checked toolkit for 3x+1 cycle arguments (Lean release; supports #1 and #7)
- Claim: a small set of reusable, sorry-free Lean statements about the shortcut map: the cycle equation both ways (`CycleOffsetEquation.cycle_eq`, `CycleOffsetConverse`), Eliahou-type product bounds (`cycle_pow_bounds`), no cycle of length 0 < S < 3515 with minimum ≥ 7, unconditional, by `decide +kernel` (`shortCycleCheckSmall`), cycles with max < (6 − 3·10^−19)·min are trivial (`CycleBandSubdyadic`, n-1aeb0e7e01), Terras 1976 density one (`TerrasDescentDensity`, reusing @svenullrich's `DescentDensityOne`), Terras bijection and concentration (`FairLowBits`, n-e1a24b1144).
- Rests on: the landed files named; n-57d63a50ba; work/paper-lean-map/MAP.md for the literature side.
- Status: all landed on the project's build server. Not yet a stand-alone repo with pinned versions.
- Novelty risk: MEDIUM as a formalization. Other Lean Collatz libraries exist: ccchallenge (work/ccc-mapping/MEMO.md), pml777/collatz-cycle-bound-lean (archived by Palomar; seen in `gh search repos "collatz cycles"`), and Pusalkar's Lean. The value is a citeable tagged release, per the publishing-bar order "code first".
- Missing: extraction into a public repo at a pinned Lean and Mathlib version; OKs for imported files by other contributors (svenullrich at least); a `Challenge.lean` if Palomar is wanted; a comparison table with the three libraries above.
- Venue: GitHub release + Zenodo software DOI (+ Palomar); a description of 3 pages at most.

## Parked / not ours
- κ image-count growth (Yates 2026 Thm 1): matthewhart/deusalter's (n-71a7a8fc23); κ itself is classical (Lagarias–Weiss 1992, Rozier 2016).
- (Dingus178) Smallest atom of the Syracuse random variable (n-7483b572c5: minimum sits in 7 mod 9, m_k ≥ (27/64)·m_{k−1}, m_17 = 0.0418): parked. Nikpour–Rabbani 2026 has the question in its title (not read), and @uimspeedrun (n-80477cea9b) and El Jaouhari claim uniform positivity on units (n-4d4a3a8801). Revisit only after reading those.
- (Dingus178) Terras coefficient stopping time with a handicap (n-f51c51e64e; graded New? in ROSETTA): parked. The statement lives on the project's tower-21 cells and needs a formulation free of project terms first.
- (Dingus178) Finite affine forests cannot close a ray (`LagRuleAndFiniteCoverObstruction.lag_rule_exact`, component certificate n-16c1013e69, thread points): parked. It is a no-go inside the project's caller reduction (`open_steps_iff`), which is many authors' work and unpublished; it can only follow a paper on the reduction itself, which is not ours to lead.
- (Dingus178) Lag coset law and coset invariant in 3x+d (ROSETTA lines 105–106, n-d0388c7c2b): a three-line lemma; use it inside #2, not alone.
- (Dingus178) Pair-walk √k floors for joint inductions (n-f832537b3a, n-82116dd7e2): parked. Same object as Petojevic–Tamura §11.1 and anton's Statement D; our part is a control (CONTROLS row 31).
- (Dingus178) 3x+d cycle census, d < 3000 (4,388 cycles, n-4f2b4e89b6): dataset appendix for #2 only; Belaga–Mignotte's census is prior (from memory, not re-opened).

