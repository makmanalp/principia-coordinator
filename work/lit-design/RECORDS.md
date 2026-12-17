# Unified index records: draft schema (17 Dec)

This is a draft for #279 (the lit refactor, `Source.records()`) and #276 (the unified typed index). The refactor worker should survey the real data in each source and then finalize it. Change it where the data disagrees.

## Principle: orthogonal axes, not one big enum

A record is classified along four independent axes, each with its own filter. One enum such as "lean-paper-card" would mix them together.

| axis | values (initial) | filter |
|---|---|---|
| **kind**: what the thing is | `work` (a document), `statement` (one theorem, lemma, definition, conjecture or problem), `formal` (Lean declaration, file, package or repo), `internal` (our notes, parts, ledger) | `--kind` |
| **subkind** | work: `paper`, `preprint`, `manuscript`, `thesis`, `book`, `webpage` · statement: `theorem`, `lemma`, `proposition`, `definition`, `conjecture`, `problem`, `remark`, `section` · formal: `decl`, `file`, `package`, `repo` · internal: `note`, `part`, `ledger-decl` | `--type` |
| **trust**: who vouches | `refereed`, `preprint`, `ai-written`, `lean-checked` (built with standard axioms), `lean-claimed` (claimed, not built by us), `reviewed` (human review, e.g. Stacks Core), `unreviewed` (e.g. Stacks Frontier), `curated` | `--trust` |
| **status** (statements) | `open`, `proved`, `disproved`, `claimed`, `conditional`, `n/a` | `--status` |

A separate flag, **local_only** (licence or full text), is never exported or pushed. It replaces ad-hoc exclusions such as the GFDL Stacks statements, paper bodies and extracted statements.

## Core fields (every record)

`id` (`<source>:<native id>`, stable) · `source` · `kind` · `subkind` · `trust` · `status` · `title` · `text` (the searchable body, which may be shallow at first) · `url` · `alt_urls` (blob, blame, PDF, explorer) · `date` (published or first added) · `updated` · `authors` · `tags` (field, topic and project tags) · `links` (see below) · `local_only` · `provenance` (sync time, upstream commit or version) · `extra` (JSON, per subkind).

## Links: one shape, typed relations

`links: [{rel, target}]`, where `target` is another record id or an external id (`doi:`, `arxiv:`, `openalex:`, `stacks:`).

| rel | example |
|---|---|
| `part_of` | statement → its paper, Stacks tag → chapter, aac further → proof project |
| `formalized_by` / `formalizes` | Stacks tag ↔ AxiomMath declaration; fc conjecture ↔ its Lean file; paper statement ↔ our ledger theorem (work/paper-lean-map) |
| `cites` / `cited_by` | corpus citation graph |
| `same_as` | the same paper from arXiv, Zenodo and OpenAlex; the same theorem stated in two sources (Rosetta rows) |
| `bridges` | aac bridge cards (further theorem ↔ formal-conjectures declaration) |
| `uses` | aac proof → framework structure |
| `solves` / `claims` | sc and pa entries → conjecture |

Links turn the index into a graph. Questions like "show the Lean for this paper's lemma" or "which of these is formalized" become link lookups.

## `extra` per subkind (initial)

- **paper/preprint**: doi, arxiv, openalex, zenodo, venue, tier (A–D), pagerank, has_fulltext, n_statements
- **manuscript** (openai-math, anonymath, hexagon): model or lab, review verdict if any
- **statement**: number/label, statement_type, parent, formal_status (none, Core, Frontier, ledger)
- **decl/file**: lean_name, module, repo, commit, toolchain, axioms_clean, has_sorry, core_or_frontier
- **package/repo**: stars, license (NO LICENSE flagged), updated, topics
- **problem**: origin (fc, MO, OEIS, Erdős), status, prize

## Sources → (kind, subkind, trust): first pass

| source | kind / subkind | trust | depth at first |
|---|---|---|---|
| corpus | work/paper·preprint (+ statement/* for extracted statements, local_only) | refereed / preprint | full text where we have it |
| aac | statement/theorem (statements, further), formal/decl (structures), links (bridges) | lean-claimed (Sutherland-verified), fidelity unsettled | cards |
| stacks | statement/* per tag + formal/decl per AxiomMath declaration, linked `formalized_by` | Stacks text: reviewed; Lean: reviewed (Core) or unreviewed (Frontier) | cards; statements local_only |
| fc | statement/conjecture + formal/file | curated; status from the file | docstrings plus names |
| oam | work/manuscript (+ section records later) | ai-written | title plus abstract or first section |
| sc, pa | statement/conjecture with `claims` links | ai-written / curated | entry summaries |
| palomar | statement/theorem + formal/decl | lean-checked (comparator), statement unreviewed | metadata |
| lts | statement/problem | curated | title, origin, status |
| reservoir, ghrepo | formal/package·repo | — | description, topics |
| Principia notes, ledger | internal/note·ledger-decl | internal / lean-checked | already searchable via notes and lean grep; index later |

Live-only sources (arXiv, zbMATH, Crossref, S2, OpenAlex, Exa, MO) produce records only when fetched. Those records are logged as `seen` (#257) and enter the corpus at the next refresh.
