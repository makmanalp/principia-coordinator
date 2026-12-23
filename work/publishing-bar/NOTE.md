# Publishing bar for our first Collatz preprint (backlog #262, Sorbet319, 23 Dec 2026)

Scope: packaging and conventions only. No mathematics in the examples was checked. Nothing posted, no accounts made.
"Good" below means clear scope, stated limits, checkable artifacts and honest provenance, not verified correct.

## Checklist (one page)

**Choose the unit**
- [ ] One theorem-sized result (or a tight no-go with its control). Typical Hexagon Collatz paper: median 17 pages (quartiles 7 and 35; 28 works). 5 to 20 pages is fine.
- [ ] Prior-art pass immediately before upload; cite everyone who got there or got close, including rStation papers, notebooks and our project's other contributors (Gashi's reference list is the model).
- [ ] Credit and consent: ask contributors whose notes we use. Hexagon needs their permission if we submit for them.

**Write it**
- [ ] Plain title naming the object and result. No "resolution", "complete", "breakthrough".
- [ ] Abstract: definitions, the theorem with its constants, what is computed or assumed. One sentence on what it does not prove.
- [ ] Section 1 "Statement and scope": exact theorem, hypotheses, external inputs (e.g. verification floor 2^71), what stays open.
- [ ] Comparison with prior work, with theorem numbers.
- [ ] Separate Proved / Computed / Conditional. Computations: script, its output, hashes, rerun instructions.
- [ ] Lean section: what exactly is formalised (which numbered statements), Lean and Mathlib versions, commit/release hash, axioms, whether `native_decide` is used, how to replay. Say that Lean checks the formal statement, not its match to the English.
- [ ] "Use of AI" section: tools and versions, what each did, what the human did, "the author takes responsibility", "not peer reviewed".
- [ ] Every reference opened and checked by hand (arXiv bans for hallucinated references since May 2026).

**Deposit**
- [ ] Human author(s) with ORCID. AI is never an author (Hexagon and Zenodo both).
- [ ] Licence: text CC BY 4.0 (24 of 28 Hexagon works); code Apache-2.0 or MIT, stated separately.
- [ ] Code first: public GitHub repo, tagged release, Zenodo DOI for it. Then the paper, linking the DOI and tag.
- [ ] Zenodo: resource type Preprint; files = PDF + .tex + scripts + script output; keywords; `related identifiers` (isSupplementedBy the code, references the cited DOIs); AI disclosure in the description.
- [ ] Hexagon: pdfLaTeX sources only; code and Lean are **not accepted** in the upload, link them (mathlib, Palomar, prove2.me, TauCeti are named; authors also link GitHub releases in comments). Set authorship mode and human-understanding label honestly; optionally upload prompts/transcripts. MSC 11B83.
- [ ] Records cannot be taken back cleanly: Zenodo publish is permanent (test on the sandbox); Hexagon withdrawals keep the record.

## Venues in brief

**Hexagon** (hexagonmath.org/about). No peer review; automated checks plus human moderator, about 48 h on weekdays. Rejects obvious defects such as incorrect proofs of famous conjectures; novelty and significance are not grounds. ORCID sign-in. One deposit per day for new accounts. No DOIs yet (planned). Labels: authorship mode (`human`, `mixed`, `no-human-author-claimed`) and human understanding (`all`, `some`, `none`). In our 28 Collatz works: mixed 15, no-human 11, human 2; understanding all 13, some 10, none 5; Lean mentioned in abstract or comments 13. I found no written definitions of the labels.

**Zenodo.** DOI at once, no moderation gate but spam/AI filtering. Excludes largely AI-generated content without a verifiable human research basis, including unsubstantiated claims presented as findings. Asks for disclosure of substantive AI use (tools, purpose, parts). OpenAlex: all 7 records I checked have a work record, including one dated 22 Dec (topic mostly "Analytic Number Theory Research"; type preprint or software, as deposited). Communities do not matter here: the examples below that I checked list none, and the Collatz records in communities that I sampled were mostly authors' own series. Findability comes from title and keywords: "Collatz conjecture", "3x+1 problem", plus the technical object ("nontrivial cycles", "parity vectors", "coefficient stopping time", "Syracuse random variables", "Lean 4"). About 2200 Zenodo records have Collatz or 3x+1 in the title, so the technical keywords carry the weight.

**Palomar** (palomar-registry.org/about), optional for the Lean statement: public GitHub repo at a pinned 40-character SHA, a short `Challenge.lean` (module system, at most 1000 lines), Comparator config, root licence, `formalization.yaml` (authorship, sources, limitations, review status, automation). Replayed in Lean's kernel and con-ron; a model checks statement fidelity and a research-interest floor. Gives Hexagon something it names as a link target.

**arXiv** (not the first step): authors fully responsible, significant AI use reported, AI not an author, at most 2 new papers a month. Endorsement rules not checked here.

## Five Hexagon examples

| Link | Size | Labels | Why it is a model |
|---|---|---|---|
| [2612.05621](https://hexagonmath.org/2612.05621) Gashi, cycles with 5 or 6 rotation mismatches | 18 pp | no-human-author-claimed / all | Closest to our case. "Statement and scope" first; says what stays open; AI-use and responsibility paragraph; "no independent human peer review"; Lean + Nanoda scope section; GitHub release zip with SHA-256; credits rStation papers, a research notebook and a pull request |
| [2612.06536](https://hexagonmath.org/2612.06536) Wang, first descent from shifted powers | 39 pp | no-human / some | Lean 4 covers all 66 numbered results, pinned versions, repo, and says what Lean does not check |
| [2612.01860](https://hexagonmath.org/2612.01860) Younso, first landings and passage times | 12 pp | no-human / none | Short; abstract ends "conjecture remains open"; names the external preprint it relies on; immutable GitHub release; states no human review |
| [2612.04976](https://hexagonmath.org/2612.04976) Hong, cancellation census for 3x+b | 22 pp | mixed / all | A section on what the bounds leave open; finite checks; Zenodo copy with source and ancillaries |
| [2612.02463](https://hexagonmath.org/2612.02463) Millner, small-value counts | 23 pp | no-human / some | Modest, quantitative improvement stated with ranges; no tools listed (judged from abstract only) |

## Five Zenodo examples

| Link | Files | Why |
|---|---|---|
| [Gu, at least 170 local minima](https://doi.org/10.5281/zenodo.25225225) | PDF + 21 KB check zip | One sharp number in the title; proof route and external computations in the description |
| [Said Duran, Gao balance criterion](https://doi.org/10.5281/zenodo.25058808) | PDF, tex, script, output | Short note; says the answer is Leen's and offers a second route; dated commit; code cross-linked (isSupplementedBy). Sister record [25071969](https://doi.org/10.5281/zenodo.25071969) separates "proved and formally verified" and says it does not claim divergent orbits exist |
| [El Jaouhari, Syracuse atoms](https://doi.org/10.5281/zenodo.23377671) | PDF, tex | Lean repo linked at a fixed tag; 9 citations in OpenAlex in two months |
| [Hong, least periods of cycles](https://doi.org/10.5281/zenodo.25438707) | PDF, tex, ancillary zip | 5 pages, one bound, "the results permit infinitely many cycles" |
| [Levchenko, cycle length bound (software record)](https://doi.org/10.5281/zenodo.25551479) | release zip | Code DOI separate from paper DOI; lists what Lean checks and what stays external; MIT code, CC BY paper |

Also useful: Cerdá's [runs of ones and twos](https://doi.org/10.5281/zenodo.25414143) (certificate script with its output; "continues" link to the earlier paper).

## Red flags to avoid

From `principia/litkit/credibility.py` and `unified.red_flags` (these mark a hit in our own search):
- Title or "we prove..." sentence claiming proof, solution or disproof of the conjecture without a hedge.
- Retraction; low-bar publisher; other sense of "Collatz"; cited only by its own authors; no citation links at all.

Seen in Zenodo results (patterns, not judgements of particular people):
- Famous-problem bundles (Collatz with Riemann, Goldbach, physics) and private theory names.
- "Zero axiom" or "formally verified" slogans without a precise statement (check our own headline matches the Lean theorem).
- "Definitive proof" language; long self-numbered series ("Aux 4.3.7").
- Abstracts that are a wall of constants (hard to read even when checked); no references or no related-work comparison; no scope limit.
- Ours specifically: project jargon (route names, note ids) as if standard; a large claim with "human understanding: none"; bulk same-day uploads (Zenodo names bulk AI submissions).

## Suggested first move (Hoped, user decides)
Pick one Lean-backed lemma or no-go from #262's shortlist step (not done here). Order: GitHub release, Zenodo code DOI, Zenodo preprint, then Hexagon with the DOIs. The Zenodo DOI is the fastest timestamp (Yates-type overlap); Hexagon adds moderation and provenance labels. Say "human understanding: some/all" only for what @mali has really read.

## Limits
Corpus miss is not novelty; example selection is from metadata, abstracts and a skim of 5 PDFs. Gu's and Millner's disclosure sections were not read. Zenodo support pages were read through a summarising fetch: re-read the originals before upload.

## Queries

| Query | Source | Hits | Kind |
|---|---|---|---|
| collatz | `./p lit hex` | top list read | topic |
| Collatz; 3x+1 | hexagonmath.org/api/v1/works | 28 unique | topic |
| Collatz preprint Lean formalization 2026 | `./p lit local` | many (corpus 1485) | topic |
| title:(Collatz OR 3x+1), most recent | Zenodo API | 2199 | topic |
| title:Collatz AND Lean | Zenodo API | 230 | lead-from-results |
| Collatz, most viewed | Zenodo API | 3531 | opposite (red-flag sample) |
| title:Collatz with a community | Zenodo API | 107 | claim check (do communities help) |
| OpenAlex by DOI, 7 records | api.openalex.org | 7 of 7 | lead-from-results |
| arXiv AI moderation policy math | WebSearch | 10 | topic |
| Zenodo GitHub release DOI | WebSearch | 17 | topic |
| Zenodo AI-generated content policy | WebSearch | 10 | lead-from-results |
| Pages: hexagon about/submit, Zenodo help 2/141 and 13/227, arXiv moderation, Palomar about | WebFetch | read | lead-from-results |
