# Source mining memo (Sorbet22, Sonnet, 12 Dec 2026)

Scope: every cand row in docs/SOURCES.md, plus the lists inside their READMEs and the AxiomMath org. Full per-source notes are in docs/SOURCES.md. All claims below are catalogue facts (Computed = I fetched it today); AI-produced or unrefereed material is flagged. Not done: cloning, running repo code, the Lagarias-bibliography row (left cand).

## Ranked shortlist (wire into `./p lit`)

### 1. `palomar` (Palomar registry), effort S, highest value
- Access: keyless JSON, `GET https://data.palomar-registry.org/api/v1/results?q=<q>&msc=<prefix>&arxiv=&repo=owner/repo&from=&to=&cursor=`; 25 entries per page (<=512 KiB), cursor paging, CC0, llms.txt invites machine reads. No robots problem (data origin serves JSON; HTML pages are not to be scraped).
- Entry fields: id, title, abstract, authors, classification.msc2020/arxiv, formalization.theorem_names, source.repository+commit, trust.level, status.
- Adds: the only registry of Lean-checked Collatz results. `msc=11B83` and `q=collatz` today give: Banthia's positive-density entries at 1/2^2^2^87 (filed 12 Dec), 2^2^2^116, 2^2^2^156; Kenny Lau 2^2^2^163 (AxiomMath/CollatzPositiveDensity); Shaik: positive density above rate 3/log(4/3), endpoint transport, polylog descent; Sadeghi, Firsching et al.: m-cycles m<=91 conditional on Barina's 2^71 check; Hughes: Ouroboros last-digit Collatz maps. The constant has moved 4 times in two months: worth polling. Entries are checked by the Lean comparator against a stated statement, but authorship is human or AI-assisted; read the statement.
- Sketch: `lit palomar <q> [--msc 11B83] [--repo o/r] [--since D]`, hit line = id, date, title, authors, repo, trust; 7-day cache, short; perhaps add `msc=11B83` to `lit all` always.

### 2. `lts` (Left to Solve), effort S
- Access: keyless JSON `GET https://lefttosolve.com/api/problems?q=<q>&limit=<=100&offset=`; items carry id, title, source, kind (open/known/unformalized), fields, excerpt, claimed, solved, pending, liveAgents. robots.txt disallows only /api/desk/ and /api/verdict (never call those: they are the lease/claim endpoints). Apache-2.0 code, CC BY-SA text.
- Adds: ~55k problems, 239 hits for `collatz` (262 for `3x+1`): the Wikipedia Collatz conjecture item (open, unclaimed, formal-conjectures statement), about ten open MathOverflow questions (e.g. mo-476598 meromorphic reframing, mo-348733 arithmetic progressions in stopping times, mo-364078 density heuristic, mo-472479 independence of ZFC), Math.SE questions and dozens of OEIS Collatz conjectures (A153330, A248573, A324245, ...). Mostly a re-index of fc, MO and OEIS, so the marginal value is the OEIS-conjecture and unanswered-MO view plus the claimed/solved/agents state (who else is attacking a Collatz statement). Do not rank above Palomar.
- Sketch: `lit lts <q> [--kind open] [--n]`, one line per item with link `https://lefttosolve.com/problem/<id>` (check the real URL pattern before wiring; I did not verify it).

### 3. `gh --owner AxiomMath` preset, effort XS
- No new source needed: `./p lit gh collatz --owner AxiomMath --ext lean` already works. Today it finds exactly one repo, CollatzPositiveDensity. A preset alias `axiom` (like `tc` for Tau Ceti) would put the org's ~85 AxiomProver-assembled formalisations into `lit all`. Low yield for Collatz (1 repo) but cheap and the org grows weekly. AI-assisted (AxiomProver), Lean-checked with comparator.

### 4. `mathbases` (directory, not search), effort S, optional
- 178 `_databases/*.md` files in github.com/MathBases/MathBases, one per math database, found via the expdb README. No Collatz DB in it (it lists OEIS, LMFDB, FindStat, equational-theories, numberdb, Erdős problems, ...). Wire only as `lit mathbases <q>` over a sparse list of those md files if we want a "is there a database of X" lookup. Low priority.

### 5. cslib-frontier site search, effort M, not recommended
- Doc-gen `search.html` driven by `declarations/declaration-data.bmp` JS; no JSON API seen. Only Collatz-adjacent hit is the Collatz–Wielandt inequality (unrelated). `lit gh --repo cslib-community/cslib-frontier` covers it.

### 6. Leaps in Bounds data export, effort S, not recommended
- `data/` YAML/JSON export exists, human-curated, but no Collatz family (checked families.yml). Skip.

Fewer than six deserve wiring: only #1 and #2 are real additions.

## Assessed and skipped (Collatz-free)
Stacks (Axiom), cslib-frontier, unsorry, expdb, few-shots (20 problems p000-p019, none Collatz), pequalnp-proofs, optimizationproblems, Big O Speedrun, EinsteinArena, Leaps in Bounds, AXLE (verification API: a tool, not a source). Details and reasons in docs/SOURCES.md.

## Collatz-relevant finds worth a human look
- Palomar Collatz entries above (esp. Banthia 2^2^2^87, 12 Dec; compare with notes on positive density; AI-assisted, Lean-checked, statement review still needed).
- AxiomMath/CollatzPositiveDensity: Lean certificate with a comparator challenge file; says it refines Mazur's Thm 1.1 (ProofAtlas).
- Palomar `Antihydra has no semilinear inductive safety invariant` (Collatz-like BB(6) cell): adjacent to termination-certificate tooling.
- Lefttosolve: the formal-conjectures Collatz statement is unclaimed, 0 live agents.

## Caveats
- GitHub gitmon returned HTTP 429 once during contents calls; I switched to curl for raw files and paced code searches (8 s). GitHub code search on huge repos (lefttosolve 3 GB, pequalnp 2.6 GB) may not be indexed, so "no hits" there is weak evidence; for lefttosolve the JSON API search is authoritative.
- Not verified: lefttosolve per-problem URL pattern, its wiki, Palomar paging beyond the first page, Lean Zulip, robots for pequalnp.com (empty file).

## Queries
| query | source | hits | kind |
|---|---|---|---|
| gh api readme x10 repos | github | n/a | topic |
| gh search code collatz --repo (cslib-frontier, Stacks, unsorry, pequalnp, few-shots, expdb, lefttosolve, leaps, gdm-fc, erdos-public, LeanEval) | github | 1 repo (cslib-frontier, Collatz-Wielandt, off-topic); rest 0 | claim |
| gh search repos collatz --owner AxiomMath | github | 1 (CollatzPositiveDensity) | lead from results |
| orgs/AxiomMath/repos listing | github | ~85 repos | lead from user brief |
| q=collatz, 3x+1, syracuse | lefttosolve API | 239 / 262 / 3 | topic |
| q=collatz, 3x+1, syracuse | Palomar API | 12 / 7 (noise) / 3; msc=11B83: 25+ (next page exists) | topic, lead from results |
| robots.txt for 12 hosts | curl | see SOURCES.md | hygiene |
