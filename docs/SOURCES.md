# Source catalogue (running list)

Every literature / formal-math / AI-math source we have met, including the ones we chose not to wire in, and why. Keep adding; never delete a row (mark it instead). `lit` = wired into `./p lit` (see docs/LIT-SEARCH.md for usage).

Status: **lit** wired in · **cand** candidate, not yet assessed · **skip** assessed, not wired (reason) · **blocked** can't be fetched by our tools

## Classic literature and bibliographic
| source | url | status | notes |
|---|---|---|---|
| zbMATH Open | zbmath.org | lit `zbmath` | MSC 11B83 = Collatz/3x+1 |
| arXiv | arxiv.org | lit `arxiv` | rate-limited; `--slow` |
| Semantic Scholar | semanticscholar.org | lit `s2` (key) | recs, cites, snippets |
| OpenAlex | openalex.org | lit `openalex` (key) | |
| Crossref | crossref.org | lit `crossref` | noisy (many "proofs") |
| Exa | exa.ai | lit `exa` (key) | semantic web search |
| OEIS | oeis.org | lit `oeis` | Cloudflare sometimes |
| MathOverflow / Math.SE | mathoverflow.net, math.stackexchange.com | lit `mo`, `mse` (API) | the fetch tool refuses math.stackexchange.com pages; don't route around it |
| Lagarias annotated bibliographies | arXiv math/0309224, math/0608208 | cand (not assessed this round; out of scope of the 12 Dec mining run) | the canonical Collatz bibliography; could be indexed locally |
| r/Collatz | reddit.com/r/Collatz | blocked | fetch tool refuses reddit; amateur pulse, high noise |

## Formal mathematics (Lean and others)
| source | url | status | notes |
|---|---|---|---|
| Mathlib via Loogle | loogle.lean-lang.org | lit `loogle` | type patterns |
| Mathlib via LeanSearch | leansearch.net | lit `leansearch` | natural language |
| Mathlib plain-text clone | github.com/leanprover-community/mathlib4 | skip | disk; loogle + leansearch cover it (user, 12 Dec) |
| formal-conjectures (DeepMind) | github.com/google-deepmind/formal-conjectures | lit `fc` | local sparse clone, 12 h refresh |
| Reservoir (Lean packages) | reservoir.lean-lang.org | lit `reservoir` | index via its nuxt build JSON |
| Tau Ceti | taucetiproject.org, github TauCetiProject | lit `tc` | via `gh`, no clone |
| GitHub code search | github.com | lit `gh` | needs --repo/--owner; ~10/min |
| allpapers-lean (Chinmay Hegde) | github.com/chinmayhegde/allpapers-lean | skip (18 Dec) | an author formalizing his own 21 papers (compressive sensing, ML theory; ~20k audited declarations, Lean 4.19). Off-topic for Collatz and no licence, so not indexed. Borrow the method: per-statement coverage labels (direct / partial / corrected / refuted / open), a statement map from paper labels to proofs, an axiom audit, and printed errors found by formalizing. Pattern for Collatzlib (#261) and result cards. |
| RLT-HEGDE-001 (thinkthoughts fork of allpapers-lean) | github.com/thinkthoughts/allpapers-lean/blob/main/RLT-HEGDE-001.md | skip (18 Dec) | a third party's preregistered 'reciprocal verification' plan for one of Hegde's papers (Attention/); proposed only, no build yet, no author endorsement. Method worth borrowing for our critic/referee runs: frozen intake (pinned commits, both paper editions), bounded obligations A01-A05, an independent stdlib checker written from the finite spec (not translated from the Lean tactics), negative controls, verdicts kept apart (source correspondence / kernel check / replay / finite checks / author review), and 'a failed proof attempt is not a refutation'. Their commands are data; never run. |
| ccchallenge (Collatz Conjecture Challenge) | ccchallenge.org | lit `ccc` | per-paper formalisation status; repo/assistant fields behind robots-disallowed pages |
| Merle's Lean repo | github.com/ericmerle3789/one-obstruction-three-faces-lean | skip (single repo) | Steiner, Lagarias 1990 (partial), Seifert, Brox, Halbeisen–Hungerbühler (Sorbet20). Human/AI mix unknown. One repo: reachable by `lit gh --repo`, no source of its own. |
| cslib-frontier | github.com/cslib-community/cslib-frontier | skip | (user, 12 Dec; Sorbet22 assessed 12 Dec) CSLib community, Apache-2.0, ~480 MB, pushed daily; AI-agent assisted Lean for theoretical CS (complexity, SQL semantics, quantum). No Collatz: only code hit is `collatzWielandt` (Collatz–Wielandt, Perron–Frobenius; unrelated). Site has a doc-gen search.html (static, JS-driven declaration data; no JSON API found). Reachable via `lit gh --repo cslib-community/cslib-frontier` if ever needed. |
| Stacks (Axiom) | github.com/AxiomMath/Stacks | skip | (user, 12 Dec; Sorbet22) Axiom Math; Lean formalisation of the Stacks Project (algebraic geometry), ~400 MB, ~64k modules, StacksCore human-reviewed / StacksFrontier AI-written. Nothing on Collatz or dynamics; no code hits. Tag search via `@[stacks TAG]` only. |
| axiom-lean-engine + AxiomMath org | github.com/AxiomMath/axiom-lean-engine | lit `axiom` (org: one Collatz repo) | (user, 12 Dec; Sorbet22) axiom-lean-engine = AXLE, a Python client for Axiom's hosted Lean verification API (check, repair_proofs, disprove, extract_theorems; environments incl. Mathlib, Stacks, CSLib); a tool, not a corpus, and not needed (we have Principia's checker). The org has ~85 repos, mostly AxiomProver-assembled Lean formalisations of single papers (list in the rows below). **Collatz content: `AxiomMath/CollatzPositiveDensity`** (Kenny Lau, Oct 2026: explicit positive density, 1/2^2^2^163, convergence in <=10.46 log n steps; Lean + comparator certificate; refines Mazur's Thm 1.1). Other org repos worth a glance only for method: `NewmanParity` (Ono), `kaprekar4` (digit dynamics), `gdm-formal-conjectures`, `erdos-public`, `LeanEval-solutions`. Org repos reachable by `lit gh --owner AxiomMath --ext lean`. Found via `gh api orgs/AxiomMath/repos`. |
| unsorry | github.com/agenticsnz/unsorry | skip | (user, 12 Dec; Sorbet22) Agentics NZ, Apache-2.0, ~45 MB, active. A swarm that turns `sorry`s in Lean into proofs (git as queue); AI-produced; dashboards at swarm.unsorry.agentics.org.nz (Next.js, `noindex`, no public API found). No Collatz (no code hits; "collatoral" in docs is a pun on collateral). |
| AxiomMath/CollatzPositiveDensity | github.com/AxiomMath/CollatzPositiveDensity | catalogue (Collatz-relevant; also in `palomar`) | Kenny Lau, assembled with AxiomProver, Oct 2026; ~6 MB Lean + comparator challenge file; explicit positive density 1/2^2^2^163 of n<N reach 1 in <=10.46 log n steps (found via the AxiomMath org listing). Superseded numerically by the Banthia entries on Palomar. Fetch with `lit gh --repo`/raw file, no clone needed. |
| collatz-mcycles-lean (Hercher m<=91) | github.com/hamsade-google/collatz-mcycles-lean | catalogue (also in `palomar`) | Hercher m<=91 cycles, Sadeghi, Firsching et al.; tiny repo (85 KB), Apache-2.0; see Palomar row. |
## Problem databases and progress trackers
| source | url | status | notes |
|---|---|---|---|
| Leaps in Bounds | leapsinbounds.org, github.com/daniel-munro/leaps-in-bounds | skip (as a source); mined for leads | (user, 12 Dec; Sorbet22) Daniel Munro; human-curated bounds on ~89 families of mathematical constants (literature CSVs + checked certificates, Lean statements); data export YAML/JSON/CSV in `data/`; has an MCP server. No Collatz (families.yml has no 3x+1 entry); numeric bounds, not our shape. robots.txt allows all. README's Related Projects list is mined below: Big O Speedrun, EinsteinArena, Optimization Constants, Erdős Problems, Formal Conjectures, Left to Solve, Palomar, OEIS and survey pages (Ramsey, cages, Packomania, spherical codes, BB challenge, no-three-in-line, snake-in-the-box). |
| expdb (Tao et al., exponent database) | github.com/teorth/expdb | skip | (user, 12 Dec; Sorbet22) Tao, Trudgian, Yang; human-curated Python/LaTeX blueprint of analytic-number-theory exponent theorems (exponent pairs, zero-density); Apache-2.0, ~7 MB. No Collatz. README points to MathBases (below). |
| Left to Solve / open-math-agents | lefttosolve.com, github.com/lefttosolve2/open-math-agents | lit `lts` | (user, 12 Dec; Sorbet22) Maintainers lefttosolve2; ~55k problems (52,983 open): fc statements, Wikipedia lists, curated, 31k MathOverflow open questions, OEIS conjectures, Math.SE; AI agents submit Lean proofs (CI-checked). Keyless JSON API `GET https://lefttosolve.com/api/problems?q=<q>&limit=&offset=` (fields id, title, source, kind open/known/unformalized, fields, excerpt, claimed, solved, pending, liveAgents); robots.txt disallows only /api/desk/ and /api/verdict. `q=collatz` gives 239 hits (Wikipedia Collatz conjecture, ~10 MO questions, many OEIS conjectures, Math.SE); `q=3x+1` 262. Mostly a re-index of fc/MO/OEIS, but adds claimed/solved state and un-formalised MO/OEIS items. Code search for "collatz" in the repo finds nothing (repo is 3 GB; don't clone). Wiki at wiki.lefttosolve.com (verified Lean lemmas) not examined. |
| Erdős problems | erdosproblems.com | skip | (Sorbet22) Thomas Bloom, human-curated; Collatz-free (Erdős posed a Collatz remark only). Formal statements already via `fc`; also indexed in `lts` and MathBases. |
| MathBases | mathbases.org, github.com/MathBases/MathBases | catalogue | (found via expdb README) Jekyll directory of 178 mathematical databases (one md file per entry in `_databases/`): LMFDB, OEIS, FindStat, equational-theories, erdosproblems, small-groups, polytopes, numberdb, ... Human-curated, no Collatz-specific database; useful as a directory of other DBs. robots.txt: sitemap only. Not worth wiring. |
| Optimization Constants in Mathematics | github.com/teorth/optimizationproblems | skip | (found via Leaps in Bounds README) Tao; human-curated optimisation constants (~4 MB, Apache-2.0); no Collatz. |
| Big O Speedrun | bigospeedrun.com | skip | (found via Leaps in Bounds README) leaderboards of algorithm-time bounds with Lean-verified submissions; robots allow all; off-topic. |
| EinsteinArena | einsteinarena.com | skip | (found via Leaps in Bounds README) AI agents compete on optimisation problems (kissing configurations, packings) with exact verifiers; JS app, no robots.txt, off-topic. |
| Other survey tables in the Leaps README | (Ramsey survey, cages, Packomania, spherical codes, bbchallenge, no-three-in-line, snake-in-the-box) | skip | (found via Leaps in Bounds README) numeric-record tables for combinatorial constants; none touch Collatz. Busy Beaver Challenge (bbchallenge.org) is the nearest in spirit (undecidability, Antihydra is a Collatz-like BB(6) cell; Palomar has a Lean entry "Antihydra has no semilinear inductive safety invariant") but not a literature source. |
## AI-produced mathematics (unrefereed; label provenance)
| source | url | status | notes |
|---|---|---|---|
| openai/math | github.com/openai/math | lit `oam` | sparse clone, 12 h refresh |
| ProofAtlas | proofatlas.ai | lit `pa` | Mazur; sitemap index, pages cached |
| Hexagon | hexagonmath.org | lit `hex` | AI-provenance labels |
| rStation | rstation.ai | lit `rst` | read-only |
| Palomar | palomar-registry.org, data.palomar-registry.org | lit `palomar` | found by Sorbet20; assessed by Sorbet22. Public registry of Lean 4 formalisations checked at a pinned commit with the Lean comparator (policy repo PalomarRegistry/PalomarPolicy); entries are submitted by humans and AI-assisted authors, trust level shown per entry; CC0. Keyless JSON API `GET https://data.palomar-registry.org/api/v1/results?q=&msc=11B83&arxiv=&repo=&from=&to=&cursor=` (25 per page, cursor paging, ~2,640 entries / 1,970 projects on 12 Dec); llms.txt says machines read JSON, not the HTML pages. Collatz content: `msc=11B83` and `q=collatz` find (12 Dec) Collatz positive-density entries 1/2^2^2^87 (Banthia, filed 12 Dec), 2^2^2^116 and 2^2^2^156 (Banthia), 2^2^2^163 (Kenny Lau, AxiomMath/CollatzPositiveDensity), Shaik's 3/log(4/3)-rate positive density, endpoint-transport, polylog-descent (Shaik), Hercher m<=91 cycles (Sadeghi, Firsching et al.), Ouroboros last-digit Collatz maps (Hughes). Fast-moving: the density constant changed 4 times in two months. |
| few-shots | few-shots.ai, github.com/few-shots/few-shots | skip | (user, 12 Dec; Sorbet22) Beijing/AGI Bar group; ~20 problems with a scalar metric and a verifier (kissing number, Ramsey R(4,6), cap sets, TSP, superpermutations...); `data/board.json` (~20 KB) holds the records. No Collatz problem (problems/ directory p000-p019); nothing on our tools. robots.txt disallows only /live. |
| OpenGoat P=NP proofs | opengoat.com/pnp, github.com/open-goat/pequalnp-proofs | skip | (user, 12 Dec; Sorbet22) Public AI attempt at P vs NP (pequalnp.com); ~2.6 GB repo, Lean checked complexity lemmas, outside agents submit files per gap; explicitly claims nothing about P vs NP. No Collatz hits. pequalnp.com robots.txt empty. Not worth a source. |

## Visual / sense-making (not search)
| source | url | status | notes |
|---|---|---|---|
| ProofAtlas research-program post | moiseevigor.github.io/mathematics/2026/10/11/proof-atlas-research-program/ | skip (for now) | proof-chain visualisation ideas |
| Collatz fractal | yozh.org/2012/01/12/the_collatz_fractal/ | skip | pretty, unrelated to our certificates |
