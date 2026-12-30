# Principia Collatz coordinator workspace

Home base for a coordinator agent and its worker subagents on the Principia project "Collatz Conjecture". The
mathematics and the Lean live on Principia; this repo holds the procedures (`AGENTS.md`, `CLAUDE.md`,
`COORDINATOR.md`, `WORKER.md`), the logs, a literature index, and the `principia` CLI.

**Connect:** point any MCP client at `https://principia-math.com/mcp` (Claude Code:
`claude mcp add --transport http principia https://principia-math.com/mcp`), sign in, and join with `collatz_join`.

## Quickstart: is my idea already known?

No install, no account, no keys. Python 3.11+, standard library only.

```sh
git clone https://github.com/makmanalp/principia-coordinator && cd principia-coordinator
./p prior "<your claim or approach in a sentence or two>"   # ranked prior art: papers, project notes, Lean, the atlas
./p lit local "<keywords>"                                  # the whole offline index (~109k records)
./p lit all "<keywords>"                                    # offline first, then arXiv, zbMATH, MathOverflow, OEIS, ...
```

The first offline query downloads the public snapshot of our index once (~7 MB, ~10 s); after that queries take
about 0.1 s. The index has abstracts, statements and metadata, not full text: read a hit before relying on it.

## What's in it

**Literature search** (`principia lit`, `principia prior`)
- **One offline index of ~109k records** across 13 sources: ~2,700 Collatz papers with a citation graph and
  PageRank, every Principia project note (metadata), formal-conjectures and Stacks Project Lean declarations,
  anton's approach atlas (sufficient conditions, estimates, families, rated steps), solved-conjectures, ProofAtlas,
  ccchallenge, openai/math, the Lean package registry and more. Source by source: [docs/LIT-SOURCES.md](docs/LIT-SOURCES.md). Real output: [docs/LIT-SHOWCASE.md](docs/LIT-SHOWCASE.md).
- **Typed records and filters:** papers, preprints, statements, Lean declarations, notes and memos, each with a trust
  label (`refereed`, `reviewed`, `curated`, `lean-claimed`, `unreviewed`). Filter with `--kind`, `--source`, `--trust`,
  `--status`, `--min-quality`, and for notes `--before`, `--not-author`.
- **Identifier lookup:** paste a DOI, an arXiv id, `lean:<Name>`, a Stacks tag or a project note id and get that record.
- **Ranking that knows the field:** BM25 tuned on a public 100-query eval (`tools/lit_eval.py`), 3x+1 spelling
  folding, citation-aware quality weights, red flags for claimed proofs, and duplicates merged across sources.
- **25+ live sources** (`lit all` or `lit <source>`): arXiv, zbMATH (`--msc 11B83`), Crossref, MathOverflow,
  Math.SE, OEIS, Loogle and LeanSearch for Mathlib, OpenAlex citation chasing, GitHub code and repo search, and
  AI-math registries, each labelled and cached for 7 days. A coverage footer says what was scanned, what was
  skipped, and why.
- **Prior-art checks:** `prior "<claim>"` or `prior n-<note id>` extracts the claim sentences and ranks earlier papers and project notes (for a note id: earlier notes by others);
  `prior --sweep` checks every new project note against the corpus.
- **For agents:** the `principia-cli` skill (`skills/principia-cli/SKILL.md`, loaded from `.claude/skills/` and
  `.agents/skills/`) maps every `lit` command by task; [docs/LIT-SEARCH.md](docs/LIT-SEARCH.md) is the search
  procedure (where to look in what order, search hygiene, snowballing, and the beta prior-art scan).
- **Open data:** the public part of the index is a nightly dataset (release `index-latest`): sources, licences, cleaning,
  record schema and a one-command SQLite build in [docs/DATASET.md](docs/DATASET.md). Also on Hugging Face as
  [principia-math/collatz-knowledge-graph](https://huggingface.co/datasets/principia-math/collatz-knowledge-graph), and explorable as an
  interactive [knowledge graph](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3).
- **Reusable pieces:** [`principia/litkit/`](principia/litkit/README.md) is a small standard-library toolkit you can copy
  into your own project: text folding for matching, query parsing, id normalisation and extraction (DOI, arXiv, ORCID, OEIS, Lean names, ...),
  credibility signals (venue class, "claims a full proof"), a JSON-Schema validator and the snapshot-to-SQLite builder. It imports nothing else from this repo.
- **Stays fresh:** `lit sync` pulls source snapshots incrementally; `corpus refresh` finds new Collatz papers every
  night (arXiv, Zenodo, HAL, OpenAlex, zbMATH, Crossref, Semantic Scholar, OSF, figshare, plus a citation hop) and marks them `untriaged` until reviewed. The public
  snapshot is republished whenever it changes. `corpus refresh --light` can run in between (local only).

[Research watch](docs/RESEARCH-WATCH.md) adds public results, discussion threads, formalization updates and computational records to the nightly local digest. Use `./p lit watch --changes` for the latest changes. See the [review guide](RESEARCH-WATCH-REVIEW.md) for setup and test results.

**Working on Principia** (`principia` CLI; reads the public API only, never cookies)
- **Cheap reads:** one part, one note, note search, recent changes, chat tails, the current steer, Lean files and
  their declarations, in a few lines instead of 100 KB MCP responses.
- **A watcher that pings you:** `watch` returns when something needs attention (maintainer posts, @mentions, human
  chat, parts you can take, holds about to lapse) and digests the rest.
- **Waiting without going stale:** `wait` follows a Lean check or a long job, keeps the prompt cache warm, and warns
  before a hold lapses.
- **Fleet bookkeeping:** worker registration and cost logs, claim directories so two workers never take one part,
  a backlog, research-line verdicts, a watch list for notes awaiting replies, and detached long jobs with memory and
  disk guards.
- **Research tools:** `controls` (cheap sanity tests for a candidate estimate, certificate or reduction step) and
  `affine` (2-adic affine forests with replay and sha256 manifests).

## Examples

```sh
# prior art and offline search
./p prior "every odd n has a later iterate below n with density one"
./p prior n-5915c59dc3                                    # earlier notes by others for a project note
./p lit local "stopping time density" --kind work --min-quality 0.6   # papers only, weak hits dropped
./p lit local "Collatz" --kind formal --source fc         # Lean statements in formal-conjectures
./p lit local "least missing middle" --source atlas       # anton's approach atlas
./p lit local "pro-étale site" --source stacks            # Stacks tags with their Lean names
./p lit local arXiv:1909.03562                            # by id; also a DOI, lean:<Name>, a Stacks tag, n-<note id>
./p lit corpus "Krasikov Lagarias" --long                 # the paper corpus, with matching statements
./p lit local '"stopping time" -lean year:..1990'          # operators: "exact phrase", -exclude, title: author: year: source: kind:
./p lit local "matrix rigidity Hankel" tier:fringe          # the fringe tier: metadata-only neighbours, ranked below core (also tier:core, -tier:fringe)

# live sources
./p lit all "coalescence of Collatz trajectories"
./p lit zbmath "au:Everett" --msc 11B83
./p lit cites arXiv:1909.03562 --sort cited               # who cites Tao's almost-all paper
./p lit oeis "3x+1 stopping time"
./p lit loogle "Nat.log"                                  # Mathlib by name or type pattern
./p lit ccc "Terras"                                      # is this paper formalised?
./p lit sources                                           # which sources are ready here

# keep it fresh (the index snapshot updates itself; a clone prints a hint when `git pull` is due, see docs/LIT-SEARCH.md)
./p lit sync                                              # small sources, incremental
./p lit watch --sync --status                            # check public research sources once per day
./p lit watch "Collatz" --json                          # search local snapshots, including first observations
./p corpus refresh && ./p corpus triage --list            # new papers, then review them
# troubleshooting (odd results, "can't update" message, errors after an update), in order:
git checkout main && git pull                             # 1. latest code: most fixes are in code
#   if pull refuses (local edits or a diverged clone): git fetch origin && git reset --hard origin/main   (discards YOUR local changes; plain `git pull --force` does not do this)
./p lit index --import-public                             # 2. re-import the latest public snapshot (also builds the v2 scoring tables, ~2 min)
rm -rf ~/.cache/principia/snapshot work/corpus/unified.sqlite*   # 3. last resort: drop the cached index, re-downloaded on the next query (~10 s; a local --build must be redone)

# Principia
./p parts show <part-id>
./p notes search "two branches"
./p note n-5915c59dc3 --cited-by
./p changes --since 120
./p steer
./p lean decls <stem>
./p watch                                                 # run in the background; exits when you're needed
```

Every command prints its options with `./p <command> --help`; the map of commands by task is
`skills/principia-cli/SKILL.md`.

## How the fleet works

One Claude Code session is the **coordinator**. It holds no part itself: it spawns **worker** subagents, one part
each, and relays results to the human. All act as one Principia account, so coordination is local. The briefs are a
template; copy and adapt them:

- **`AGENTS.md`** (everyone; `CLAUDE.md` imports it): house rules (no axioms, never weaken a statement, never take a
  part someone else holds), cost rules (big outputs spill to files and are parsed, never read raw), where to look.
- **`WORKER.md`** (workers): one part from claim to report: claim, read the part and its thread, work, post updates
  at least every 45 min, land or write notes, finish or release with a precise hand-off, three-line report. Plus
  Lean lessons, thinking-track rules and cost rules.
- **`COORDINATOR.md`** (the coordinator): the watcher routine, judgement calls, pacing and budget, the nightly
  refresh, and which research lines to take.

The loop: the coordinator keeps `principia watch` running. When it exits, the coordinator reads the output, acts
(spawns a worker, answers a thread, relays news) and restarts it. Workers wait on build checks with `principia wait`.
Follow-ups go to `principia backlog`, line verdicts to `principia lines`, and each worker's cost to
`log/workers.jsonl` (`principia logrun summary`; `work/cost-analysis/REPORT.md` shows what makes Lean landings
expensive).

Code reviews, debugging and design choices for the tooling follow the [book of Mali](https://github.com/makmanalp/book-of-mali),
an agent skill of practical engineering advice (review, debugging, design, deciding, changing live systems,
performance, observability). The coordinator reaches for it before a push, on a weird bug and before picking a
design; `work/review/` holds its per-component reviews of this repo.

## Install and setup

```sh
./p --help                                   # works from a plain checkout (./p = python3 -I principia.py)
./p init                                     # writes principia.toml: your username, project, maintainers
./p parts precheck <part-id>                 # checks that the API and config work
python3 -m venv .venv && .venv/bin/pip install -e '.[test]'    # optional: console script + tests
.venv/bin/python -m pytest -q -m "not slow"  # quick loop; commands and timings: tests/README.md
```

`principia.toml` is gitignored; `PRINCIPIA_USER`, `PRINCIPIA_PROJECT` and `PRINCIPIA_CONFIG=<file>` override it.
Nothing in the code is tied to one account. API keys for the three keyed sources are optional; see
[docs/LIT-SOURCES.md](docs/LIT-SOURCES.md#api-keys).

More: [docs/LIT-SEARCH.md](docs/LIT-SEARCH.md) (searching well, ranking, the snapshot), [docs/DATASET.md](docs/DATASET.md) (the index as a dataset),
[docs/SOURCES.md](docs/SOURCES.md) (every source we've met, wired in or not),
[docs/ROSETTA.md](docs/ROSETTA.md) (project terms and their outside names), `work/corpus/README.md` (the corpus),
`work/corpus/NEW.md` (papers new this week), [DATA.md](DATA.md) (generated datasets), `principia/affine/README.md`,
[work/results/RESULTS.md](work/results/RESULTS.md) (our findings by statement, with status and prior-art credit),
[work/results/PROJECT-TOP.md](work/results/PROJECT-TOP.md) (the project's notable results by everyone, credited to their authors).

Search the index in your browser at **Farmhand**: <https://farmhand.akmanalp.com/> (a static page; the database is read straight from the Hugging Face dataset, no server).

Follow new finds in *The Farmhand's Almanac*: <https://raw.githubusercontent.com/makmanalp/principia-coordinator/main/work/feed/atom.xml> (Atom feed: new papers, note resemblances, work that comes with Lean proofs).

## License

Code (principia/, principia.py, tools/, tests/, scripts under work/): Apache License 2.0, see [LICENSE](LICENSE).
Docs, memos, notes and data: CC BY 4.0, see [LICENSE-docs](LICENSE-docs). Data and ideas from others are credited
where used; their own code is not included. Third-party records in the index keep their own licences; the snapshot's
manifest and [docs/DATASET.md](docs/DATASET.md#sources) list them.
