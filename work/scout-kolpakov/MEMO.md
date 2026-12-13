# Scout: github.com/sashakolpakov (Alexander Kolpakov, @kolpakovalexander on Principia)

Run: Sorbet44 (Sonnet 5.5), 13 Dec 2026. Method: REST only (`gh api users/.../repos`, git trees, readme/contents). Data fetched to <scratch>/Sorbet44/ (no code run). Nothing posted. Labels: what a README claims is "claimed"; I verified none of it.

## Headline
- **There is no public repo `ternary-residue-mixing-collatz`** under his account (`gh search repositories`, repo list of 91 repos, and tree greps). It is either private, under another owner, or lives only as Principia files/notes. Do not expect to find it by `lit gh`.
- His public GitHub holds **no classical-Collatz Lean or modular-forms code**. His Principia Collatz programme (single-progression Mahler criterion n-548baea14e, Jacobi/Borcherds lifts n-b37e1c7423, n-89c5d23f10, ray 29 notes n-304cecb97e, n-f1765756a9, n-85174a63a4, n-3966af60b3, n-b2de1a82a0, p5xx-p6xx; roughly 15 notes 12-13 Dec via `./p notes search collatz --author kolpakovalexander`) is in Principia notes and ws files, not on GitHub. The GitHub side only touches Collatz in two places: `collatz-phase` and the stochastic-Collatz work in the `solved-conjectures` fork.
- GitHub itself is a weak channel for him; the Principia author feed (`./p notes search ... --author kolpakovalexander`, `./p feed by`) is the right one.

## 1. Inventory (91 repos; 45 non-fork originals; Collatz-relevant ones first)
| repo | what | Collatz? | license | last push | Lean? |
|---|---|---|---|---|---|
| collatz-phase | 46 numerical experiments on the bimodal stopping-time distribution (paper draft, 3 authors: al-Jammas, Kolpakov, Luo) | yes (classical, statistical) | none (ideas/data only) | 2026-07-19 | no |
| solved-conjectures | fork of 1337isnot1337/solved-conjectures ("math drop, curated by myself and 6.2-astra"); 46,781 files; research-workspace/research/* with ~150 problem folders | partly (Althöfer stochastic Collatz + a Principia audit) | MIT (repo level; fork) | 2026-12-13 | yes (many) |
| math | fork (Apache-2.0), 53,979 files, OAI Lean tree | no Collatz files (grep) | Apache-2.0 | 2026-12-05 | yes, big |
| math_gkm | Gödel-Kolmogorov Machine: autonomous LLM research in Lean (Agoh, Markov) | no Collatz files | none | 2026-11-06 | yes (13.7k files) |
| gkm | GKM agents / free-energy | no | none | 2026-11-26 | ? |
| wimmelbilder | semiprime factoring, Lean | no (but ternary-carry/residue code, see 5) | MIT | 2026-12-13 | yes (472) |
| lehmer | Lehmer-Mahler problem, notes by date, ternary checksum scans | no (Mahler measure, same author as the Mahler-criterion Collatz notes) | MIT | 2026-12-13 | no |
| CoxeterPolytopes, PseudoArithmetic, arithmetic-trace-rigidity, butson_towers, GaussianKnots, StickNumbers | geometry/knots/Hadamard with Lean | no | none/MIT | Oct-Dec 2026 | yes (110/20/14/345/9/12) |
| sphere, graph_of_graphs, burau-switch, spherical-regge-scissors, dyadic-quant, elias-renorm, benford-experiment, structure-functions, info-geometry-umap | misc | no | mixed | various | no |
| dire-*, graphem*, ampi, copenhagen, roam, einit, icp-init, hooiwagen, bayesilisk, SatorArepo, ... | ML/embedding/quantum-SVP software | no | MIT/Apache | various | no |
| old forks and arXiv ancillary repos (AlVin, CoxIter, 24-cell-colouring, ...) | geometry | no | GPL/MIT | 2013-2022 | no |

## 2. Collatz-relevant threads
### 2a. collatz-phase (statistical, claimed/Computed only)
README and experiments.md: 46 experiments (5 phases) on why the stopping-time histogram is bimodal. Claims (not verified by me): bimodality survives bootstrap LR test and n=27 removal; a first-order Markov parity model (forbidden 1->1, pi(odd)~1/3) explains 95% of the distribution; synthetic walks and k-gram HMMs are unimodal; residue-depth k>=3 quasi-stationary spectral model of the Syracuse map recovers bimodality (Exp 45); neighbouring integers' merge times are anti-correlated (r about -0.89, Exp 26/29), not explained by local parity-memory models. All empirical, no Lean, no proof content. License none: ideas/data only. Relevance to us: low; the neighbour anti-correlation is a data point on "integer-specific input" (n and n+1 trajectories correlate in structured ways), but it is statistics, not a theorem. Not on Principia as far as I looked (not checked by id).

### 2b. solved-conjectures: research-workspace/research (stochastic/game Collatz, not the classical map)
All concern Althöfer's prizes (sponsor page althofer.de/collatz-prizes.html; issue 220/224 on the upstream repo): fair random choice between odd(3n-1) and odd(3n+1) (prize 0, 300 EUR) and the 3n+-1 game (500 EUR). Folders:
- `althofer-stochastic-collatz/` (README, dyadic-coupling.md, recovery-window.md, verify.py, check_*.py). Claimed with proofs in prose (exact rational checker for the excursion formulas): hitting the classes 3,5 mod 8 almost surely with expected time <= 2 log2(n+1)/(3(1-log2(3)/2)); exact stopped-phase law p_d = 2/3 + (1/3)(-1/2)^d; no bounded-drift certificate depending on residue mod 2^m can work; upper visit frequency of G is <= 2 log2 3 - 3 = 0.17 on escape; dyadic path coupling; recovery window (mean log growth -> log2 3 - 2). Absorption itself open.
- `bounty-continuation-2026-11-21/althofer-incoming-measure/` (README, 3-adic-integer-transfer.md, recurrent-binary-phases.md + reviews): incoming-flow weights mu P <= rho mu; proves a broad class of weights cannot work; a **3-adic potential** (operator L_s with a_k = (1/2)(3/2^k)^s on Z_3^x) has a dense set of infinite values and large values at integer starts. Labelled no theorem, no prize.
- `.../althofer-periodicity/PeriodicOutcomeObstruction.lean` (+ lean-check.json, lean-output.txt): the only Collatz-flavoured Lean I found. Claimed: the winning-position assignment of the 3n+-1 game cannot be eventually periodic mod any M (n = 8Mt-1 maps to 6Mt-1, 12Mt-1, all = -1 mod M). Statement unread by me; in the README the obstruction is elementary (3 lines). This is the "-1 is a fixed 2-adic point, residue classes cannot see it" phenomenon, the same family as the finite-residue barriers in n-c7c5d8d2a5.
- `.../althofer-stochastic-phase/` (anti-concentration of phases with a coefficient-dependent obstruction), `bounty-lean-2026-11-21/althofer-game/` (exact remoteness, inverse strategy tree, rank automaton, ray analysis), `2026-11-21-principia-fulltext-audit/` (priority audit of the public PrincipiaMathOrg/math-solutions archive, scan.py; shows his campaign uses Principia as a prior-art corpus).
Authorship caveat: this is a "math drop curated with 6.2-astra"; AI-produced, partly reviewed (RECURRENT_REVIEW, TRANSFER_REVIEW, INDEPENDENT_REVIEW files). Treat as unrefereed. Upstream fork: 1337isnot1337.
Not seen: any n-... ids in these READMEs (I grepped the fetched files; none). So the GitHub material does not cite Principia notes.

## 3. What could help us
- **World-control / integer-specific input (n-3ce80b163c: worlds d, T_d on x=n/d; n-16c1013e69: component/phase certificates).** Nothing in the public repos tests a modified odd constant; closest is the stochastic 3n-1 sibling (a second "world" for free) and the periodicity obstruction. The 3n-1/3n+1 mix is exactly the world d=-1 vs d=+1 family, so a **formal comparison note** "fair-sign chain vs our worlds" is cheap: the exact excursion law p_d and the 2-adic/valuation bookkeeping n = s + 2^t u are the same objects as our height-one family. Credit him if reimplemented. Idea only (Hoped): the incoming-flow/dual certificate (mu P <= rho mu) is a genuinely different kind of certificate from forest closing and could be tested on worlds with known answers.
- Cheap reimplementations (credit, no code copy; note solved-conjectures is MIT but upstream folders may carry other terms, collatz-phase has no license): excursion-law verifier (exact rationals); `scan.py` full-text prior-art scan of the public Principia archive (our lit tool could mirror the idea for math-solutions; already have `pa`/`oam`).
- Datasets: collatz-phase stopping-time histograms (10M integers, regenerable in minutes; no need to take his).
- Lean: only PeriodicOutcomeObstruction.lean is Collatz-adjacent; the large Lean (CoxeterPolytopes, butson_towers, math) is not number-theoretic-dynamics. Modular forms/theta/Mahler/Borcherds machinery for Collatz is NOT on GitHub: it is only in his Principia notes/ws files (lehmer repo is Lehmer-Mahler, a related Mahler-measure topic, no Collatz).
- Not yet on Principia: the stochastic-Collatz results above (I found no n- ids for them; run `./p notes search "Althöfer"` to confirm), and collatz-phase.

## 4. Lit-search target assessment
- `lit gh collatz --owner sashakolpakov` returns (no hits): his code search is mostly dead because the only Collatz material is in a 46k-file fork where GitHub code search does not index forks and large repos.
- Recommend: (a) **do not** add a dedicated source; (b) add a tiny static pointer in docs/LIT-SEARCH.md: "Kolpakov: Principia notes via `notes search --author kolpakovalexander`; GitHub only collatz-phase and solved-conjectures/research-workspace/research/althofer-*"; (c) if wanted, an `lit local`-style index over a one-off sparse checkout of research-workspace/research/{althofer-*,bounty-*,2026-11-21-principia-fulltext-audit} (about 60 md files, roughly 150 KB) as library entries via `principia lib add`. Worth doing once, low priority. A generic `lit gh --owner` already covers repo names; the fork's depth defeats it.

## 5. Non-Collatz repos with relevant math (one line each)
- wimmelbilder: ternary-carry normalizer, residue-moment contraction, shared-residue network (Python+Lean 472 files) for semiprime factoring; base-3 carry and residue machinery adjacent to 3-adic tools, not Collatz.
- lehmer: Lehmer-Mahler measure; subset-sum weights over residues in Z/p with ternary checks (cf. author's Mahler criterion for Collatz).
- math_gkm / gkm: autonomous LLM theorem-proving harness in Lean (13.7k Lean files, audited Agoh and Markov); useful as a methodology comparison, not content.
- graph_of_graphs: Whitehead-move random walks, spectral/mixing bounds on cubic multigraphs (Markov chain technique).
- dyadic-quant: progressive dyadic (Monna-map, signed digit) quantisation; 2-adic digit tools, ML.
- arithmetic-trace-rigidity, PseudoArithmetic, CoxeterPolytopes, butson_towers, GaussianKnots, StickNumbers: geometry/knots/Hadamard with Lean; unrelated.
- elias-renorm, benford-experiment, structure-functions: information-theory/stat-mech notebooks; unrelated.

## Queries table
| query | source | hits | kind |
|---|---|---|---|
| users/sashakolpakov/repos --paginate | gh REST | 91 repos | listing |
| git/trees recursive on 9 repos; grep collatz/3x+1/syracuse/hailstone/ternary/residue | gh REST | collatz-phase, solved-conjectures only | claim |
| "search/repositories collatz user:sashakolpakov" | gh REST | collatz-phase | claim |
| "search/repositories ternary-residue-mixing-collatz" | gh REST | 0 | claim (opposite: repo exists under other name) |
| users/sashakolpakov/orgs | gh REST | 0 orgs | check |
| lit gh collatz --owner sashakolpakov | principia lit | no hits | claim |
| notes search collatz --author kolpakovalexander | principia | ~15 notes (n-548baea14e, n-b37e1c7423, n-89c5d23f10, ...) | claim |
| lit local sashakolpakov | principia | 2 unrelated local | claim |
| README/contents fetches (collatz-phase, althofer-*, audit) | gh REST | read | follow-up from results |
