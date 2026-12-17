# Ids, works and concepts for the literature index (design, 17 Dec 2026)

Blind design pass by Pandoro141 (Opus 5.5). I did not read ARCH-REVIEW-2026-12-17.md. Builds on what exists:
`principia/idents.py` (scheme registry), `principia/unified.py` (records, idmap, links, `regroup()`), RECORDS.md.
Numbers come from the read-only prototypes in `work/lit-design/proto/`, run against the main checkout's data on 17 Dec.

**In one paragraph.** Every thing gets one canonical id, a CURIE `prefix:local` from a single registry module. Each
source record (manifestation) carries its own CURIE plus all the external ids it knows. A persistent, git-tracked
**works ledger** maps manifestations to opaque `work:` ids. The ledger is rebuilt by a two-pass linker (strong ids,
then scored title/author/year matching with hard guards). Overrides live in one small text file, and every merged
field records which copy it came from. Search collapses on `work`. It shows the work's best metadata, a snippet from the
copy that matched, and an "also" line listing the other copies. A ~30-row, git-tracked **concepts** file (SKOS-shaped:
label, aliases, status with a source and date, canonical works, Lean names, constants, exact matches to Wikidata and
OpenAlex) is compiled into sqlite. A query that names a concept gets a status card. That card replaces the hard-coded
status pins.

---

## 1. Id grammar

### 1.1 Syntax

```
curie   := prefix ":" local
prefix  := [a-z][a-z0-9]* ( ":" [a-z]+ )?        one optional sub-prefix, only for our own namespaces (principia:note)
local   := per-prefix pattern (registry), no whitespace
display := curie, or the short alias where one exists (n-…, think-…), in CLI tables and in notes
```

Rules (borrowed from CURIE/W3C and bioregistry, section 5):

1. **One canonical spelling.** Prefixes are lower case. The local part is normalised by its prefix's normaliser, so
   case is fixed per prefix: DOI lower, OpenAlex upper, Stacks tags upper, arXiv old-style archive lower. Input is
   accepted in any alias or case, as a URL, or bare (where unambiguous). Output is always canonical.
2. **`decode(encode(c)) == c`** for every id (round-trip tested). `encode` never emits an alias.
3. **Versions are not identity.** arXiv `v2`, versioned-preprint DOIs (preprints.org `.v7`, Authorea `.v2`, Research
   Square `/v3`) split into `(id, version)`. The canonical id has no version, and the version is kept on the
   manifestation row. Zenodo version DOIs are distinct records (the concept DOI needs the API); the linker joins them.
4. **Equivalences are decoded, not linked.** `doi:10.48550/arXiv.X` decodes to `arxiv:X`, and `doi:10.5281/zenodo.N`
   also yields `zenodo:N` (kept as two ids of one manifestation). These are total functions, not records.
5. **Ids are recognised before numbers.** The text miner masks every id span before extracting numeric constants.
   Today `corpus.constants_of` reads arXiv ids as decimals. 366 notes carry an arXiv-shaped "constant" (49× `2611.39424`),
   346 notes have one in `key_terms`, and 212 of 2,743 corpus papers have one among their constants. This belongs with
   the numeric-tokens work (P7).
6. **Bare forms are accepted only where they cannot be prose.** That covers `n-…` and part ids, DOIs `10.…/…`, and
   `0XXX` Stacks tags as a whole query. Bare `1234.5678` decodes as arXiv only when it is typed alone, never in running text (as idents.parse does today).

### 1.2 Prefix registry

| prefix (aliases) | kind | local, canonical | URL | source of truth |
|---|---|---|---|---|
| `doi` (DOI) | manifestation | `10.x/…` lower, trailing punct stripped, version split for versioned preprint servers | doi.org | publisher / Crossref / DataCite |
| `arxiv` (arXiv, ax) | manifestation | `2401.03210`, `math/0309224`; version split | arxiv.org/abs | arXiv |
| `openalex` (oa) | manifestation (W), concept (C), author (A) | upper | openalex.org | OpenAlex (W ids can merge: keep old W as alias) |
| `zbl` (zbmath, Zbl) | manifestation | `0820.11006` | zbmath.org/?q=an: | zbMATH Open |
| `mr` | manifestation | digits, no zeros pad | MathSciNet | AMS |
| `zenodo` | manifestation | record number | zenodo.org/records | Zenodo |
| `hal`, `isbn`, `ssrn` | manifestation | as idents.py | | |
| `hexagon` (hex) | manifestation | `2612.03291` | hexagonmath.org | Hexagon |
| `ccc` | manifestation | card key `Tao2022` (case kept) | | ccchallenge cards |
| `oam` | manifestation | folder slug | github openai/math | OAM |
| `palomar` (PALOMAR-) | manifestation | `2026-12-13-000034` | | Palomar registry |
| `rst` | manifestation | `collatz_338` | rstation.ai | rStation |
| `library` (lib) | manifestation | our library key, lower | | work/library/INDEX.md |
| `url` | manifestation (last resort) | idents.norm_url | itself | Exa hits without a DOI |
| `stacks` (tag) | statement | `01ZM` | stacks tag URL | Stacks (tags permanent) |
| `oeis` | statement | `A000000` | oeis.org | OEIS |
| `atlas` | statement | `D88`, `P-Y06`, `L-…` | atlas site #record | anton's atlas release |
| `sc`, `md`, `aac`, `fc`, `pa`, `lts` | statement / formal / webpage | the native key as today | source URL | each source |
| `lean` | formal | `<package>:<Decl.Name>`; `<package>:<Module>#<Decl>` when a name repeats in a package | per package | decl index |
| `gh` (github) | formal | `owner/repo` lower | github.com | GitHub |
| `principia:note` (n) | internal | `n-` + 10 hex; display `n-…` | principia-math.com | Principia |
| `principia:part` | internal | `m-|lean-|think-` + 12 hex; display bare | | Principia |
| `principia:file` | internal | repo path under work/, docs/ | | this repo |
| `work` | work | 7 chars Crockford base32, minted | none | **works ledger** (this design) |
| `concept` | concept | kebab slug, never reused | none | **concepts file** (this design) |
| `wikidata` (wd) | concept/external | `Q837314` | wikidata.org | Wikidata |
| `num` | constant token | canonical numeric token (P7) | none | numeric-tokens module |
| `orcid`, `email` (local only) | person | as idents.py | | |

`lean` needs a package because names repeat. In fc, `collatzStep` exists in both `FormalConjectures/OEIS/153330.lean`
and `FormalConjectures/Wikipedia/CollatzConjecture.lean`. Packages: `mathlib`, `fc`, `principia` (ledger),
`stacks-axiom` (AxiomMath), `aac`, `palomar:<repo>`. Mathlib deprecations become aliases.

### 1.3 Where each source's canonical id comes from

| source | record CURIE (its own id) | external ids it carries | gap |
|---|---|---|---|
| corpus | `openalex:W…` (today `corpus:W…`; 5 records are `corpus:doi:…`, `corpus:ax:…`, `corpus:hal:…`) | doi 2,651, arxiv 268, zenodo 1,701 | 5 papers without a W |
| ccc | `ccc:<key>` | doi/arxiv on **83 of 430** | 347 cards have no strong id |
| oam | `oam:<slug>` | none (repo only) | 783/783 |
| pa | `pa:<path>` (webpage) | none | 752/752; theorem pages, not papers |
| library | `library:<key>` | parsed from the INDEX row | 83 of 1,085 rows have no strong id |
| notes / parts | `principia:note:n-…` / `principia:part:…` | — | — |
| work/ memos | `principia:file:<path>` | — | — |
| stacks | `stacks:<tag>`; decls `lean:stacks-axiom:<name>` | — | — |
| fc | `lean:fc:<name>` (file kept as `fc:<path>`) | gh | — |
| atlas | `atlas:<label>` | Lean names (`lean:principia:…`) | — |
| sc / md / aac / reservoir | native key | md same_as palomar; reservoir gh | — |
| live arXiv / Crossref / OpenAlex / zbMATH | `arxiv:` / `doi:` / `openalex:W` / `zbl:` | doi/arxiv | zbMATH: 98/358 without DOI, titles withheld |
| live Exa | `doi:` when the URL is a DOI, else `url:` | — | 50/333 are bare URLs |
| live hex / rst / palomar / anon / tc | `hexagon:` / `rst:` / `palomar:` / … | — | no strong id (all) |

Today's live hits use seven id spellings (`arXiv:…`, `doi:…`, `zbl:…`, `hexagon:…`, `PALOMAR-…`, `rst:…`, raw URLs),
and seven modules besides idents.py carry their own id regexes (internal_prior, lit, notefetch, partwatch, pj, watch,
watchnotes). All of them should call `ids.decode`.

### 1.4 Ids in CLI output and in notes

- CLI hit lines lead with the **work** when there is one. The CURIE of the shown copy comes after it, and the others
  go on an `also:` line:
  `work:4k2m9qx  Tao 2022  Almost all orbits … · doi:10.1017/fmp.2022.8 · also: arxiv:1909.03562 ccc:Tao2022 library:arxiv-1909.03562`
- `--json` carries `id` (the record CURIE), `work`, `concepts`, and `ids` (all CURIEs). The old keys stay for one release.
- Every `./p` command that takes an id accepts any decodable form (`./p lit local arXiv:1909.03562v2`).
- **In notes, write the external id, never a `work:` id.** `arXiv:1909.03562` or `doi:…` works for readers outside
  the repo. `work:` and `concept:` ids are local handles, minted by us and meaningless on Principia. Keep `n-…` as the
  display form of notes (the platform links it). The notes linter can rewrite a `work:` id into the work's best external id.

---

## 2. Schema and pipeline

### 2.1 Model (FRBR/LRM, cut down)

LRM's four levels (work, expression, manifestation, item) collapse to two plus a **role**. An arXiv v1, the journal
version, a 1997 reprint, a translation, a ccc card and a zbMATH review are all *manifestations of one work*, with roles
`vor` (version of record), `preprint`, `reprint`, `translation`, `card`, `review_record`, `deposit`, `fulltext`
(library). We never need expression-level questions ("which wording?") beyond what the role and version answer.
Companion objects (code and data, supplement, a referee report) are **separate works** linked by `supplement_of` /
`review_of`, never merged.

### 2.2 DDL (sqlite, in unified.sqlite, plus git-tracked sources of truth)

```sql
-- manifestations = the existing `records` table, gaining two columns
ALTER TABLE records ADD COLUMN cid TEXT;            -- canonical CURIE of this record (ids.encode), UNIQUE per source copy
ALTER TABLE records ADD COLUMN version TEXT;        -- arXiv vN / DOI .vN, '' if none
CREATE UNIQUE INDEX records_cid ON records(cid);
-- idmap becomes CURIE-valued (scheme stays for filters)
CREATE TABLE xref(cid TEXT NOT NULL, rid TEXT NOT NULL, origin TEXT, PRIMARY KEY(cid, rid));  -- origin: own|derived|same_as

CREATE TABLE works(
  work TEXT PRIMARY KEY,               -- 'work:4k2m9qx'
  state TEXT NOT NULL DEFAULT 'active',-- active | merged | withdrawn
  merged_into TEXT,                    -- redirect for state=merged (old ids never die)
  title TEXT, title_tex TEXT, authors TEXT, year_first INT, year_pub INT, venue TEXT,
  trust TEXT, quality REAL, signals TEXT,      -- work-level, computed from members (replaces group_signals)
  primary_rid TEXT,                    -- copy whose metadata leads (rule 2.4)
  display_rid TEXT,                    -- copy to link/open (best readable: library > OA vor > latest arXiv > vor > card)
  n_copies INT, updated TEXT);
CREATE TABLE work_members(
  work TEXT NOT NULL, rid TEXT NOT NULL UNIQUE,  -- a manifestation belongs to exactly one work
  role TEXT,                            -- vor|preprint|reprint|translation|card|review_record|deposit|fulltext|webpage
  how TEXT NOT NULL,                    -- strong:<curie> | score:<0.97> | override:<line> | founder
  decided TEXT NOT NULL,                -- auto | judge:<model> | human
  at TEXT);
CREATE TABLE work_fields(               -- provenance per merged field
  work TEXT, field TEXT, value TEXT, from_rid TEXT, rule TEXT, PRIMARY KEY(work, field));
CREATE TABLE work_links(src TEXT, rel TEXT, dst TEXT, how TEXT);  -- supplement_of, review_of, part_of (I/II), cites
CREATE TABLE link_queue(a TEXT, b TEXT, score REAL, why TEXT, state TEXT, PRIMARY KEY(a, b));  -- review band

CREATE TABLE concepts(
  concept TEXT PRIMARY KEY, label TEXT, kind TEXT,  -- problem|result|notion|object|constant|tool|collection|project-term|disambiguation
  status TEXT, status_note TEXT, asof TEXT, value TEXT, summary TEXT);
CREATE TABLE concept_labels(concept TEXT, label TEXT, norm TEXT, type TEXT);  -- pref|alt|hidden|project; norm = folded phrase
CREATE TABLE concept_links(concept TEXT, rel TEXT, target TEXT, src TEXT);
  -- rel: canonical_work | status_src | formalized_by | constant | broader | related | exact_match | project_term | not
  -- target: any CURIE (doi:, work:, lean:, num:, wikidata:, concept:); src: the citation for this row (required)
```

**Sources of truth live in git, sqlite is derived.** `work/lit/works.tsv` is the ledger (work, rid, role, how, decided,
at; about 8k lines, about 600 KB). `work/lit/works-overrides.txt` holds the human and judge decisions.
`work/lit/concepts.jsonl` holds the concepts. A cold rebuild replays the ledger first, then links only the new
manifestations. Work ids therefore survive rebuilds, and a merge or split is a diff someone can review.

### 2.3 Linker (dedupe) pipeline

Pass 0, **normalise**: `ids.decode` every id field, split versions, mark withheld titles (`(title withheld by zbMATH
licence)` counts as *no title*), and strip notices (`RETRACTED ARTICLE:`, `(Reprint)`, `Erratum to`). Turn the
corpus citation string into title, authors and venue.

Pass 1, **strong ids** (union-find): doi (version-stripped, publisher DOIs only), arxiv, openalex W, zenodo, isbn.
Then **id-conflict check**: a strong-id cluster whose titles disagree (similarity < 0.5, not a prefix, not withheld) is
flagged, not trusted. Real cases found: a zbMATH record that reviews *both* parts I and II of Applegate–Lagarias 1995
joins part I's DOI; the arXiv `2101.04067` record was retitled between versions; `ccc:Inclan2026` and
`ccc:Inclan2026b` share an id.

Pass 2, **scored matching** with blocking on the two rarest title tokens (df ≤ 60), pairs within a block:

| signal | how |
|---|---|
| title | folded, LaTeX stripped, `3x+1`/`3n + 1`/`3𝑥+1` unified, stopwords out; SequenceMatcher ratio; prefix of ≥ 30 chars counts 0.95 (live titles get cut) |
| authors | surname sets of the first three authors: match, unknown (one side has none), clash |
| year | \|Δ\| ≤ 3 for auto; any Δ when one side is marked reprint or translation |
| **guards (never auto)** | different part/series marks (roman numerals, numbers, number words: `I`/`II`, `Collatz XII`/`IX`, `up to 10^10`/`10^11`); companion titles (`Code and data for …`, `Review for "…"`); two different *publisher* DOIs (repository DOIs such as Zenodo, SSRN, RG, preprints.org, Authorea, Research Square may differ); short titles (< 25 chars) unless exact + author + Δ ≤ 1; ProofAtlas pages (webpages join only by id or URL) |

Decisions: **auto** when title ≥ 0.93 with author match and Δ ≤ 3, or title ≥ 0.97 with authors unknown and Δ ≤ 1.
**Review** for title 0.80–0.93, author clash, or a tripped guard. Otherwise nothing. Review pairs go to `link_queue`.
A cheap model judge (Haiku, spot-checked by Sonnet as the user asked for the eval judge) or a human settles them.
Every verdict is written to the overrides file, so nothing is judged twice.

**Overrides file** (`work/lit/works-overrides.txt`), one decision per line, with a reason and who decided:

```
same   ccc:Lagarias1985  openalex:W7247970067   reprint 1997 of the Monthly paper        # human 2026-12-17
differ ccc:Muller1991    openalex:W1486935931   Müller 1991 vs Wirsching 2000            # judge:haiku
role   openalex:W7247970067 reprint
primary work:4k2m9qx openalex:W2972077893
field  work:4k2m9qx year_first 2019                                                       # arXiv v1
link   doi:10.5281/zenodo.23249152 supplement_of doi:10.5281/zenodo.23249527
```

`same`/`differ` are must-link and cannot-link constraints applied before passes 1 and 2. `differ` also splits a
strong-id cluster. `./p lit works show|why|merge|split|queue` edits the file and never touches the tsv by hand. `why`
prints the `how` chain for each member.

### 2.4 Merged fields and their provenance

| field | rule (first that applies) | stored in work_fields |
|---|---|---|
| title | vor copy from Crossref/OpenAlex, else latest arXiv version, else library, else card. Keep `title_tex` from arXiv/ccc for display | from_rid, rule |
| authors | longest list with full given names; ORCIDs union | ✓ |
| year_first | earliest public appearance (arXiv v1, deposit, conference) | ✓ |
| year_pub | year of the version of record. **Both years shown as `2019/2022`** when they differ: this ends the 2004-vs-2005 ambiguity (in the sample, 74 multi-copy works have copies whose years differ, 14 by ≥ 3 years) | ✓ |
| venue | vor | ✓ |
| abstract | longest non-withheld abstract from an exportable source | ✓ |
| ids | union over members (all CURIEs) | xref |
| trust | best over members (refereed if any member is the vor of a refereed venue) | ✓ |
| signals / quality | computed once per work: citation counts from corpus, red flags OR-ed (a claim anywhere flags the work) | ✓ |
| statements, full text | from the library/corpus member, attached to the work | — |

### 2.5 Search returns works

- The FTS index stays per manifestation, so matching is unchanged. The collapse key is `work_members.work` instead of
  `grp`. Score is the best member score. The hit shows **work metadata**, plus a **snippet from the member that
  matched**, plus `also:` (other copies, roles). A statement record collapses to its work's work id.
- **Which copy to show**: `display_rid` (2.2) for the link, `primary_rid` for metadata. A filter (`--source ccc`,
  `--trust refereed`) narrows the members first, so the shown copy always satisfies the filter.
- **Live hits**: decode the hit id and look it up in `xref`. If it is known, the hit joins that work (the `sources`
  line grows). Otherwise it is a new manifestation and gets logged to `seen.jsonl` as today. This replaces the title
  heuristics of `drop_local_twins`.
- `./p lit local <any id>` resolves the id to its work and prints the work card with all members.

### 2.6 Concept cards

- At build time, `concept_labels.norm` is folded like FTS text (textfold), with phrase-level matching. At query time
  the folded query is scanned for label phrases, longest first. A match whose remaining words are mostly filler gives
  a **card**. A match inside a longer query gives a one-line **chip** (`concept:collatz-cycles`). `--no-card` turns
  both off.
- The card shows: label · status + note + `asof` + status sources · aliases · 3–5 canonical works (as work hits) · Lean
  names · constants · related and broader concepts · project terms (ROSETTA) · disambiguation (`not`).
- **Replacement for the status pins.** `claim_query(q)` now means "the concept card for collatz-conjecture, with its
  canonical works pinned". It no longer pins "the 3 most-cited tier A papers". The pinned set becomes an explicit, sourced list, not
  a side effect of citation counts. `STATUS_NOTE` text moves into the concept row (`status_note`, with source and date).
  Claim demotion (`demotion`, `CLAIM_W`) stays: it is a property of works, not of concepts.
- `concept_links(rel=canonical_work)` targets external CURIEs, not `work:` ids, so the file stays meaningful outside
  the DB. They resolve through xref at build time, and a target that does not resolve is a build warning.
- Concepts link to records: by `canonical_work`, by Lean name, by Rosetta row, and by atlas family (`broader`). A
  record's `concepts` field (shown in `--json`) is filled by label matching on its title/abstract at build time, capped
  at 3 per record and only for `kind=problem|result|notion`.

---

## 3. Measured on our data (17 Dec, main checkout, read-only)

Prototype: `python3 -I work/lit-design/proto/works_census.py --samples OUT.tsv` (about 7 s).

**Manifestations: 7,970.** Indexed work records: corpus 2,743, ccc 430, oam 783, pa 752. Library rows: 1,085. Paper
hits cached from live sources: 2,177 (arXiv 398, zbMATH 358, Crossref 358, Exa 333, OpenAlex 320, hex 140, rst 135,
palomar 104, anon 21, tc 8).

| | today (`regroup`) | proposed linker |
|---|---|---|
| indexed work records (4,708) → works | 4,579 groups, 129 multi-copy (90 joined by exact title+year+author only) | **4,508 works, 193 multi-copy** |
| ccc cards joined to a corpus paper | 124 | 151 |
| corpus-internal duplicates (two W ids, one work) | 4 | 18 |
| oam folder versions of one preprint | 0 | 27 |
| local copies incl. library (5,793) → works | not grouped (library is reached only via `library_key`) | 4,548 (1,297 multi-copy) |
| all copies incl. cached live hits (7,970) → works | not grouped (live twins dropped per query) | 5,891 |
| pass 1 only (strong ids) | — | 6,213 |
| auto merges (pass 2) / review queue pairs | — | 497 / 388 |

Group keys today are the smallest record id. That is why **124 of 129 multi-copy groups are keyed by a ccc card**
(`ccc:` sorts before `corpus:`), e.g. Lagarias 1985 has `grp = ccc:Lagarias1985`, and the 1997 reprint
(`openalex:W7247970067`) is a separate group.

**Sampled merge errors.**
- First auto sample (40 pairs, before the guards): 2 errors (5%). A companion "Code and data for: On the 3n±p
  generalization …" was joined to the paper, and two Demonstratio Math. DOIs with identical titles were joined. The
  roman-numeral leak (`Collatz XII`/`IX`, `… up to 10^10`/`10^11`) showed up in the lowest-score band. After adding the
  guards, a fresh sample of 40 auto pairs had **0 errors** I could see: arXiv↔journal (Sinai 2002/2003),
  TechRxiv 2020 ↔ arXiv 2023, ccc ↔ zbMATH, preprints.org versions.
- Review band (388 pairs) in a sample of 20: 146 are author clashes, mostly correct non-merges (Müller 1991 vs
  Wirsching 2000, Ke 2001 vs Venturini 1997) plus Exa author noise; 108 hit the different-publisher-DOI guard. Some of
  those are real merges the guard blocks: the JSTOR DOI duplicates the publisher DOI (Bernstein 1994; treat `10.2307/`
  as an alias registrant), and the Cambridge 1998 vs 2023 reissue is a reprint. The rest are near titles (versions of
  Zenodo deposits, author series). Expect roughly a third of the queue to be `same`.
- Strong-id conflicts: 21 clusters with disagreeing titles. About 15 are parse artifacts (non-Latin titles fold to
  nothing, cut library titles), and about 5 are real (listed in 2.3). The linker flags them rather than trusting them.

**Sources lacking any strong id** (doi/arxiv/zenodo/openalex W/isbn): oam 783/783, pa 752/752, ccc 347/430, library
83/1,085, live hex 140/140, rst 135/135, palomar 104/104, anon 21/21, zbMATH 98/358, Exa 50/333, OpenAlex 20/320,
corpus 5/2,743. For these the title linker is the only join. ccc is the big one: 347 classic papers with no DOI on the card.

**Id round trip** (`python3 -I work/lit-design/proto/curie.py --idmap`): every one of the 71,412 non-Lean ids in idmap
(doi 2,651, arxiv 268, openalex 2,295, zenodo 1,701, stacks 20,030, principia 25,558, github 18,909) decodes and
re-encodes to itself. Lean ids (53,914) need a package added first. `--selftest` covers the 23 examples in section 1.

**Concept seed**: `work/lit-design/proto/concepts.seed.jsonl`, 30 rows. Every row has sources. All DOI/OpenAlex
targets resolve to a corpus paper; two arXiv-only targets (1204.3904, 2105.14697) resolve via library/live.

| concept | kind | status | canonical works / anchors |
|---|---|---|---|
| collatz-conjecture | problem | open (asof 17 Dec) | Lagarias 1985 Monthly, Tao 2022 FMP, Lagarias bibliographies I/II, Wirsching 1998 LNM; Wikidata Q837314, OpenAlex C128814272; `lean:fc:collatz_conjecture`; aliases from Wikidata (3n+1, Syracuse, Kakutani, Hasse, Ulam, Thwaites, hailstone) |
| collatz-map, syracuse-map | object | — | Lagarias 1985, Terras 1976, Tao 2022; `lean:fc:collatzStep`, `collatzShortcut` |
| stopping-time | notion | proved (density 1) | Terras 1976, Everett 1977 |
| total-stopping-time | notion | — | Applegate–Lagarias 2001 (math/0103054) |
| parity-vector | notion | — | Terras 1976, Bernstein 1994; ROSETTA "2-adic classes" (Same) |
| collatz-cycles | problem | open (m ≤ 91) | Simons–de Weger 2005, Hercher 2023, Eliahou 1993 |
| rational-cycles | notion | — | Lagarias 1990 Acta Arith. |
| divergent-trajectories | problem | open | Lagarias 1985; Verger-Gaugry 2026 (UNREF) |
| almost-all-bounded | result | proved | Tao 2022 |
| predecessor-counting | result | proved (x^0.84) | Krasikov–Lagarias 2003, Applegate–Lagarias 1995 I/II; `num:0.84` |
| verification-limit | result | 2^71 (asof) | Barina 2020, 2025 |
| generalized-collatz-undecidable | result | proved | Conway 1972, Kurtz–Simon 2007 |
| qx-plus-r | notion | — | Belaga–Mignotte 1998, Matthews–Watts 1985; ROSETTA "worlds" |
| two-adic-extension | notion | — | Bernstein 1994 |
| stochastic-models | notion | — | Kontorovich–Lagarias 2009, Sinai 2003 |
| log2-3, growth-1-9318 | constant | — | Simons–de Weger; Kontorovich–Lagarias (ROSETTA Same) |
| linear-forms-in-logarithms | tool | — | Simons–de Weger 2005 |
| coalescence | notion | — | LaDue 2017, Elia–Tucker 2015, Petojević–Tamura 2026; ROSETTA "contact", "Merge" (Same) |
| sufficient-sets | notion | — | Monks et al. 2012; ROSETTA "Sparse", "ray-29" |
| sufficient-condition-atlas | collection | — | atlas (3,930 records, 254 families) as members |
| paradoxical-sequences | notion | — | Rozier–Terracol 2026 |
| collatz-graph | object | — | Applegate–Lagarias 1995 trees, Laarhoven–de Weger 2013 (ROSETTA Same) |
| benford-3x1 | result | — | Lagarias–Soundararajan 2006, Kontorovich–Miller 2005 |
| rewriting-automated | tool | — | Yolcu–Aaronson–Heule (2105.14697) |
| collatz-wielandt | disambiguation | — | the other Collatz (Perron–Frobenius): replaces the `OFFSENSE` special case |
| caller-link, forest-certificate, price-rank | project-term | — | ROSETTA rows with our notes as sources; external cousins (Burson, Applegate–Lagarias tree certificates) |

Atlas families (254) are project-internal sufficient-condition families. They stay atlas records, with
`broader concept:sufficient-condition-atlas`, and are not promoted to concepts. The concepts table is for things the
outside literature names. ROSETTA rows become `project_term` labels on the concept they map to (Same/Special case) or
`related` (Cousin).

---

## 4. Migration plan (Sonnet-sized steps)

Every step: pytest for the module, eval rows in tests/eval/lit_queries.jsonl where search behaviour changes (both
halves, no existing row drops), and the eval run before and after.

1. **`principia/ids.py`: the CURIE layer over idents.py.** Registry table, `decode`/`encode`/`url`, versions, aliases,
   `lean:<pkg>:`, `principia:note|part|file`, `work:`, `concept:`, `num:`. Port `proto/curie.py`. *Tests:* the
   section 1 examples, round trip over a 2k-id fixture sampled from idmap, the junk inputs (`0.84`, `foo:bar`, bare
   `1234`). No behaviour change yet.
2. **Masking ids before constants.** `corpus.constants_of` and the notes `consts`/`key_terms` call `ids.spans(text)`
   first. *Tests:* a note text with `arXiv:2611.39424` yields no constant `2611.39424`. *Eval:* add a row "notes citing
   2611.39424" that must not match a constants query `0.39424`, plus a numeric-token row. Re-ingest notes (bump NOTES_SIG).
3. **`cid` in every source table.** `Source.records()` sets `cid = ids.encode(...)`. The builder adds `records.cid` and
   `xref`, keeps `idmap` as a view for one release, and `--json` gains `id_curie`. Replace the 7 local id regexes with
   `ids.decode`. *Tests:* every source's records have a unique, decodable cid (one parametrised test per source with
   a fixture of 3 records). This is "canonical ids in the source tables".
4. **Linker, offline and read-only.** Port `works_census.py` into `principia/works.py`: passes 0–2, guards, and
   conflict detection. It writes `work/lit/works.tsv` and the queue, and is not used by search yet. *Tests:* fixture
   pairs for each guard (I/II, XII/IX, companion, two publisher DOIs, withheld title, reprint), a versioned-DOI case,
   and determinism (same input gives the same tsv).
5. **Overrides plus `./p lit works show|why|merge|split|queue`.** *Tests:* must-link and cannot-link applied
   before the passes; a `differ` on a strong-id cluster splits it; ids survive a rebuild (replay the ledger, mint only
   for new founders); a merged id redirects.
6. **Judge the 388-pair queue once.** Haiku with a fixed prompt, a Sonnet spot check of 10%, results into the overrides file. Not code.
7. **Search collapses on work.** Replace `grp`/`grp_weak` with `work_members`, `group_signals` with work-level signals,
   and `lookup()`'s `by_grp` with a work join. Add `display_rid`/`primary_rid` and the `also:` line. *Eval:* rows for
   "Lagarias 1985" (one hit, Monthly metadata, reprint in also), "Tao almost all orbits" (one hit, with arXiv/ccc/library
   in also), "Applegate Lagarias density bounds" (two hits, I and II), and a Zenodo-versions author.
8. **Live hits join works through xref.** Delete `drop_local_twins` title heuristics, keeping the title fallback only
   for id-less live hits with the 2.3 guards. *Eval:* a live-twin row (Sinai statistical 3x+1).
9. **Concepts file and table plus cards.** Compile `work/lit/concepts.jsonl` (lint: every row has `sources`, every
   status has `asof` and `status_src`, every target resolves). Matching, card and chip. Replace `status_pins`,
   `STATUS_K` and `STATUS_NOTE` with the collatz-conjecture card; move OFFSENSE to the disambiguation concept.
   *Eval:* the existing crank-group rows must hold (today they need the pins); add "Syracuse problem status",
   "Kakutani's problem", "Collatz-Wielandt", "x^0.84".
10. **ROSETTA ↔ concepts.** `./p rosetta` reads `concept` column links and the concept card lists project terms. Lint
    flags a Same row without a concept. *Tests:* rosetta dump carries concept ids.
11. **Export.** The public snapshot gains `works` (ids, merged metadata, member CURIEs) and `concepts`. Both are
    public-safe; local-only member text stays out.

**What it replaces:** `Index.status_pins`, `STATUS_K`, `STATUS_NOTE`; `Builder.regroup` and `grp`/`grp_weak`;
`group_signals`; `drop_local_twins`'s title matching; the ccc-twin special case in `corpus.py:931` (prior counts a twin
as the corpus paper, which becomes "same work"); `lookup()`'s group join; `idents._PREFIX_ALIAS` and the per-module
id regexes; `ontopic.OFFSENSE` as a code special case (the regex stays, the concept documents it).

**Risks.**
- *Over-merging silently hides a paper*: guards, conflict flags, `why` on every member, and the eval rows above.
  Merges are reversible because the ledger is a text diff.
- *Work id churn*: ids are minted once and redirected on merge, never recomputed. A rebuild without the ledger would
  mint new ids, so the ledger is in git and the build refuses to run without it (except with `--fresh`).
- *Concept cards over-trigger* (a query mentioning "cycles" is not asking for the cycle problem's status): cards only
  for near-whole-query matches, chips otherwise, `--no-card`, and eval rows on mixed queries.
- *Status rot*: `asof` is required, and the linter warns when `asof` is older than 60 days on `open`/`proved` rows
  carrying a number (verification limit, m-cycles).
- *Judge quality on the review band*: Haiku is cheap but may be wrong on near-titles. Sonnet spot check, and the
  decisions are visible lines in the overrides file.
- *Disk*: works plus xref tables are small (well under 10 MB), and the ledger is about 600 KB.

---

## 5. Prior art: borrowed and rejected

**Borrowed**
- **FRBR / IFLA LRM** (work–expression–manifestation–item): the work/manifestation split, with expression folded
  into a `role` + `version` on the manifestation.
- **OpenAlex works**: one work, many `locations`, with a primary location and a best open-access location. This is our
  `primary_rid` / `display_rid`. Merged W ids redirect (our `state=merged`, `merged_into`).
- **Crossref / DataCite relation types** (`is-preprint-of`, `has-version`, `IsSupplementTo`, `IsReviewOf`): the role
  vocabulary and the companion links that must not merge.
- **arXiv and Zenodo versioning**: the version is not identity. Zenodo concept versus version DOIs is the case where
  we need the linker.
- **CURIE (W3C) and bioregistry / identifiers.org**: one registry of prefixes, each with a local-id pattern, a URI
  format, synonyms (`oa`→`openalex`, `zbmath`→`zbl`) and a canonical lower-case prefix, plus stripping of redundant
  prefixes like bioregistry's `GO:GO:1234` fix (ours: `doi:10.48550/arXiv.X` → `arxiv:X`, `PALOMAR-…`).
- **Wikidata**: opaque persistent ids with redirects on merge, aliases as data, and every statement backed by a
  reference. Our concept rows require `sources` and status rows require `status_src` + `asof`. Seeded the Collatz
  aliases and exact matches from Q837314 (OpenAlex concept C128814272, MathWorld `CollatzProblem`).
- **Stacks tags**: ids are permanent and never reused, even when content moves. Our `concept:` slugs and `work:`
  ids follow the same rule.
- **SKOS**: prefLabel / altLabel / hiddenLabel, broader / related, exactMatch. That is the whole concept schema; no
  OWL.
- **Fellegi–Sunter record linkage, and dedupe/Splink practice**: blocking, pairwise scoring, an auto threshold plus a
  clerical review band, and must-link / cannot-link constraints from human review.
- **Mathlib naming and deprecation aliases**: why `lean:` ids carry a package, and why renames become aliases.
- **MaRDI portal** (a Wikibase over zbMATH and math knowledge): confirms that a mathematical knowledge graph with
  works, problems and formalisations as items is workable at small scale without a triple store.

**Rejected**
- **A triple store, RDF serialisation or OWL reasoning**: about 8k works and 30 concepts fit in sqlite tables with typed link
  rows. Every query we need is a join. Export JSON-LD later if anyone asks.
- **Using OpenAlex W (or DOI) as the work id**: 5,675 of our 7,970 copies carry no W id, OpenAlex merges and splits W ids, and
  a DOI names a manifestation.
- **Human-readable work ids (`Tao2022`, citekeys)**: they break when metadata is corrected (the 2004/2005 problem) and
  collide (Inclan2026/2026b). Citekeys stay as display labels and `ccc:` manifestation ids.
- **dblp's model** (arXiv CoRR record and journal record as separate entries, linked): that is the duplicate-hits
  problem we are trying to end.
- **Embedding-based dedupe**: string features with guards are good enough here (0/40 errors after the guards) and
  explainable through `why`. Embeddings could rank the review queue later.
- **Hash-derived work ids recomputed each build**: not stable when the founding copy changes. We mint once and keep
  the ledger.
- **nLab-style page-name ids for concepts**: names get renamed. We use slugs that never change, with labels as data.
- **Atlas families as concepts**: they are project-internal and numerous (254). They stay records under one collection concept.

---

## 6. Where I'd push back on the 17 Dec decisions

1. **"Canonical ids into every source table."** Yes for the record's own CURIE (`cid`) and its external ids. But do
   not store `work:` ids in the source tables. Membership changes with every merge or split, so the work id belongs
   in one table (`work_members`) and appears in source rows only through a join or view. Otherwise each merge
   rewrites thousands of rows across ~15 sources and they drift.
2. **`principia:note:n-…` as the written form.** It is canonical internally, but agents and the platform should keep
   writing `n-…`. Long prefixes in notes are noise, and `n-…` already decodes unambiguously.
3. **"Best metadata merged from all copies"** needs one exception: never merge across a version of record and a
   preprint *for statements and theorem numbers*. Library statements stay attached to the copy they were extracted
   from (theorem numbering differs between arXiv and journal versions). The work shows them labelled by copy.
4. **Concepts seeded from the atlas**: only as a collection link (above). The ~30 rows should be things the literature
   names, or the card becomes project jargon. Project terms attach to those rows as labels via ROSETTA.
5. **Persistence costs one git-tracked ledger.** This is a new kind of generated-but-curated file in the repo. It
   should be pubsync-public (ids and member CURIEs only), changed only through `./p lit works …`, and reviewed like
   any other diff.
