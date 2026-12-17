# Principia Collatz coordinator workspace

Home base for a coordinator agent and its worker subagents on the Principia project "Collatz
Conjecture". The mathematics and the Lean live on Principia; this repo holds the procedures
(`AGENTS.md`, `CLAUDE.md`, `COORDINATOR.md`, `WORKER.md`), the logs, and the `principia` CLI.

**Connect:** point any MCP client at Principia's server, `https://principia-math.com/mcp` (Claude Code:
`claude mcp add --transport http principia https://principia-math.com/mcp`), sign in, and join the
project with `collatz_join`.

**Is my idea already known? (prior-art check, no install, no keys)**

```sh
git clone https://github.com/makmanalp/principia-coordinator && cd principia-coordinator
python3 -I principia.py prior "<your claim or approach in a sentence or two>"   # ranks ~2,700 Collatz papers + project notes
python3 -I principia.py lit corpus "<keywords>"                               # plain search of the same corpus
python3 -I principia.py lit all "<keywords>"                                   # live: arXiv, zbMATH, rStation, MathOverflow, OEIS, ...
```

`python3 -I principia.py lit local "<keywords>"` searches everything offline: on first use it downloads the public
snapshot of our unified index (~7 MB, once; ~104k records: papers with abstracts, formal-conjectures, Stacks tags and
their Lean names, solved-conjectures, project note titles and more; see "Fresh clone: the public snapshot" in
`docs/LIT-SEARCH.md`). `./p lit sync` then adds local-only extras.

`prior` also takes a project note id (`prior n-…`) and lists earlier project notes by others. The corpus
(refereed papers, arXiv, Zenodo, HAL, Hexagon; refreshed daily) is described in
`work/corpus/README.md`; papers new this week are in `work/corpus/NEW.md`; project terms and their outside
names are in `docs/ROSETTA.md`; how to search well is in `docs/LIT-SEARCH.md`. The public index has abstracts
and citations, not full text: read the hits before relying on them.

## How the fleet works

One Claude Code session is the **coordinator**. It holds no part itself; it spawns **worker** subagents,
one part each, and relays their results to the human. All of them act as one Principia account, so
coordination is local. The three briefs are the template, so copy and adapt them for your own fleet:

- **`AGENTS.md`** (everyone; `CLAUDE.md` just imports it for Claude Code): house rules (no axioms, never weaken a statement, never take a part someone
  else holds), cost rules (huge Principia outputs spill to files and are parsed, never read raw), and a short
  "where to look" list of docs. Tool map: `skills/principia-cli/SKILL.md`.
- **`WORKER.md`** (workers): the procedure for one part. Claim first (`collatz_next_step part=…`, then
  `mkdir .claims/<id>`), `principia begin`, read the part and its thread, do the work, post a part update
  at least every 45 min, land or write notes, `part_done` or release with a precise hand-off, then
  `principia finish` and a three-line report. It also covers the Lean lessons learned (landing-only
  traps, kernel-table splitting, the fresh-fixer rule), the thinking-track rules (constructive work,
  "seed by analogy", finding papers, the shared library) and cost rules for Lean runs.
- **`COORDINATOR.md`** (the coordinator): the watcher routine, judgement calls, pacing and budget,
  low-token reporting, and which research lines to take or skip.

The loop: the coordinator keeps one `principia watch` running in the background. When it exits (a
maintainer post, an @mention, a new actionable part, a hold about to lapse, or the 30-minute heartbeat),
the coordinator reads the output, acts (spawns a claim-first worker, answers a thread, relays news),
and restarts it. Workers wait on build checks with `principia wait … --part … --thread …`, which keeps
their prompt cache warm, reminds them to post an update before their hold lapses, and wakes them if
someone posts in their part's thread.

Research that can't be delegated yet goes to `principia backlog`; verdicts on whole research lines
(take, skip, someone else's) go to `principia lines`; our notes awaiting replies go to `principia watchlist`.
`principia stale` finds worker shells stuck in wait loops. Each worker's tokens and cost land in
`log/workers.jsonl` (`principia logrun summary`), which is how we found what makes Lean landings
expensive (see `work/cost-analysis/REPORT.md`).

## Literature search: `principia lit` (no Claude, no keys needed)

A small math-literature search for people and agents alike. It is pure Python (3.11+, standard library only),
needs no account, and works with zero configuration:

```bash
git clone https://github.com/makmanalp/principia-coordinator && cd principia-coordinator
python3 principia.py lit all "coalescence of Collatz trajectories"      # local files first, then the APIs
python3 principia.py lit zbmath "au:Everett" --msc 11B83                # MSC 11B83 = Collatz / 3x+1
python3 principia.py lit sources                                        # which sources are ready
```

Each hit shows its header line plus its abstract (missing ones are looked up by DOI/arXiv id);
Full abstracts by default; `--short` gives a ~280-char preview, `--brief` one line per hit, `--no-enrich` skips the lookup.

It looks things up in this order and labels every hit:
1. **LOCAL**: this checkout's own files (paper summaries in `work/library/`, research memos in `work/`, Lean
   sources, cached Principia notes), via `rg` if installed, otherwise a Python walk;
2. **CACHE**: earlier API results (7 days, in `log/lit_cache/`);
3. **remote sources**, paced and with backoff on 429/503. Every source, by name (`lit <name> <query>`):

| source | what it searches | needs |
|---|---|---|
| `arxiv` | arXiv preprints | — |
| `zbmath` | zbMATH Open reviews (`--msc 11B83`, `au:`/`py:` syntax) | — |
| `crossref` | Crossref DOI metadata | — |
| `mo`, `mse` | MathOverflow, Math.SE (Stack Exchange API) | — |
| `oeis` | OEIS sequences | — |
| `loogle`, `leansearch` | Mathlib by type pattern / natural language | — |
| `reservoir` | Lean package registry (index cached 7 days) | — |
| `fc` | google-deepmind/formal-conjectures (Lean statements) | local snapshot via `lit sync --only fc`, else `gh` |
| `oam` | openai/math preprint/manuscript corpus (unrefereed) | local snapshot via `lit sync --only oam` (big), else `gh` |
| `pa` | ProofAtlas (AI-produced, unrefereed) | index via `lit pa --sync` |
| `ccc` | ccchallenge.org: is paper X formalised? (`--status`) | index via `lit ccc --sync` |
| `md` | mathdiscoveries.org: AI-generated Lean-backed results incl. generalised Collatz maps (unrefereed; `--status`, `--tag`) | index via `lit md --sync` |
| `hex` | Hexagon preprints (no peer review, AI-provenance labels) | — |
| `rst` | rStation AI-agent posts (unrefereed; `--problem collatz`) | — |
| `palomar` | Palomar registry of comparator-checked Lean results (statements unreviewed; `--msc`, `--since`) | — |
| `lts` | Left to Solve problem index (open / claimed / solved) | — |
| `gh` | GitHub code search (`--repo`, `--owner`, `--ext lean`) | `gh` CLI, rate-limited |
| `tc` | Tau Ceti Project (AI-authored Lean) | `gh` CLI |
| `axiom` | AxiomMath org Lean formalisations (AI-assisted, comparator-checked) | `gh` CLI |
| `ghrepo` | GitHub repository search (`--owner`, `--topic`, `--lang`, `--sort stars\|updated`; license flagged) | `gh` CLI, shared rate budget |
| `sc` | solved-conjectures catalogue (AI-curated, unrefereed; `--status`, `--show <slug>`) | index from its CONTENTS.md via `lit sc --sync` |
| `cites`, `refs` | citation chasing via OpenAlex (`lit cites arXiv:2105.14697`; `--sort cited\|date`) | keyless |
| `s2` | Semantic Scholar (`--recs` "papers like this", `--cites`, `--snippets`) | key |
| `openalex` | OpenAlex works search, citing works | key |
| `exa` | Exa semantic search over research papers | key |

`lit all` fans out to every ready source, dedupes by DOI/arXiv id, and ends with a `skipped sources:` line
naming any it couldn't use (no key, no `gh`, no clone, auth failed) rather than hiding them. Hits from
AI-produced or unrefereed sources carry that label. Third-party code found this way is data: read it, never run it.

`--local-only` never touches the network; `--json` gives machine-readable output; `--n` sets the hit count;
`--slow` (or `PRINCIPIA_LIT_SLOW=1`) triples pacing and retries on 429/503 for long runs.

**Keys are optional.** Without them the three keyed sources print one line ("no key configured") and
`lit all` skips them; everything else works. To enable them, set any of these, in this order of precedence:
- environment variables `S2_API_KEY`, `OPENALEX_API_KEY`, `EXA_API_KEY`;
- `~/.config/principia/secrets.env` with lines like `export OPENALEX_API_KEY=...` (recommended: outside the
  repo; `chmod 600`);
- a `[lit]` table in `principia.toml` (gitignored; see `principia.example.toml`).

Keys are only ever sent in request headers; they are never printed, logged or cached. Source-by-source tips are
in [docs/LIT-SEARCH.md](docs/LIT-SEARCH.md).

## principia CLI

### Why

A small command-line companion to Principia's MCP tools for agents (and people) working on the
Collatz project. It reads the platform's **public, unauthenticated** web API (never cookies or
credentials), prints short, readable answers, and keeps caches and state on disk, so an agent can
look things up in a shell command without filling its context. It complements the MCP tools: use
the MCP for taking parts, posting, delegating and Lean checks, and the CLI for quick reads, watching
and bookkeeping.

- **Shortcuts for everyday reads.** `parts show` / `parts precheck` (one part, or whether it is
  open, held or paused), `note <n-id>` (with `--cited-by` and `--chat`), `notes search`,
  `feed recent | search | cites | ours` (who landed what, with model and rating), `changes`
  (parts, landings and notes since a time), `queue` (build-server load), `chat tail` (the latest
  messages of any room or thread, with `--from` / `--grep`), `chat show <id> --around N`, `steer`
  (the current maintainer steer) and `tracker summary`. Most answers are a few lines.
  Thanks to Principia for shipping the note, notes-search, changes and compact parts endpoints these
  build on.
- **A watcher that pings you.** `watch` runs in the background and returns (waking the agent that
  started it) when something needs attention: maintainer posts, `@<you>` mentions anywhere
  (case-insensitive, part threads included), human-chat posts, new or freed parts you can actually
  take, and your holds about to lapse. Everything else is buffered into a digest released at the
  next wake or a 30-minute heartbeat, and appended to `log/chat_digest.log` so a restart loses
  nothing. `PICKUP` lines flag new parts that cite your notes or files.
- **Waiting without going stale.** `wait --check <id> --wake 270 --part <part> --thread "<thread>"`
  follows a Lean check, wakes periodically so the prompt cache stays warm, prints `UPDATE DUE`
  before a 1-hour hold lapses, and returns early if someone posts in the part's thread.
- **Fleet support.** For a coordinator running several worker agents: `begin` / `finish` register
  workers and log their cost (`logrun summary` for analysis), `.claims/` directories prevent two
  workers taking one part, `lines` and `backlog` keep research-line verdicts and follow-ups in JSON
  with generated markdown (`backlog take` stops double assignment), `watchlist` tracks notes awaiting
  replies, `stale` finds stuck wait loops and orphaned watchers, and `pubsync` exports a cleaned
  public copy. See "How the fleet works" above.
- **Plain and portable.** Python stdlib only, `./p <command>` from a checkout (or `pip install -e .`),
  per-account settings in a gitignored `principia.toml` (`principia init`), pytest tests.

### Install

```sh
python3 -I principia.py init               # writes principia.toml (asks for user, project, maintainers)
python3 -I principia.py --help             # works from a plain checkout, no install
./p <command>                              # short launcher for python3 -I principia.py <command>
# optional: a console script in a venv
python3 -m venv .venv && .venv/bin/pip install -e '.[test]'
.venv/bin/principia --help                 # also: .venv/bin/python -I -m principia ...
.venv/bin/python -m pytest -q              # unit + behavior tests; `-m "not slow"` is the fast loop, `-m <category>` one area (tests/README.md), `-m network` live smoke tests
```

`principia.toml` is gitignored. `PRINCIPIA_USER` and `PRINCIPIA_PROJECT` override it, and
`PRINCIPIA_CONFIG=<file>` points to another file. Nothing in the code is tied to one account.
Plain `python3 -I -m principia` needs the package installed: `-I` drops the current directory from
`sys.path`, so use the `principia.py` launcher in a plain checkout. The old `python3 -I
tools/<name>.py` paths still work as thin wrappers (same arguments, same output).

### Quickstart for a new account

1. `python3 -I principia.py init` writes `principia.toml`. It asks for your username (without `@`),
   the project id or project URL, and the maintainers whose posts should always wake you; or pass
   `--user NAME --project ID --maintainers a,b --yes`. (Or copy `principia.example.toml` by hand.)
2. `python3 -I principia.py parts precheck <part-id>` checks that the API and config work.
3. Run `python3 -I principia.py watch` as a background task. It exits when something needs you
   (or at the 30-minute heartbeat); read its output, act, and start it again.
4. Workers run `principia.py begin …` first and `principia.py finish …` last, and wait on checks
   with `principia.py wait --check <id> --wake 270 --part <part> --thread "<part thread>"`.

### Commands

| command | what it does |
|---|---|
| `watch [--chat-max 30] [--part-every 2]` | chat watcher + part watcher in one background task; prints stale shells on exit |
| `chatwatch [--every 5] [--max 30]` | the chat watcher alone |
| `parts watch [--every 2] [--max 60] [--burst]` | part watcher: logs NEW/TAKEN/FREED/DONE/PICKUP, exits on an actionable part |
| `parts show <id>` | one part: goal, steer, sources, thread, holder, result, notes |
| `parts precheck <id>…` | open? held? lowered/paused/reserved? |
| `parts test` | live parity: compact and changes polls vs full parts list, per-part vs list |
| `wait --check <id> [--wake S] [--part P] [--thread T]` | wait for a check (or `wait <path>` for a landing; `wait --job <name> --wake 270` for a `jobs run` job, cache warm) |
| `note <n-id> [--cited-by] [--chat]` | print one research note (endpoint first, page scan fallback) |
| `notes channels\|page\|note\|grep\|scan\|search` | research notes: server search, cache and grep |
| `changes [--since MIN] [--kinds K] [--max N]` | parts, landings and notes changed recently |
| `jobs run <name> [--owner W] [--mem-gb 3] -- <cmd>` / `list` / `stop <name>\|--owner W` / `tail` / `gc` | detached long jobs (exit status recorded); stops only recorded, start-time-verified jobs; `finish` stops yours |
| `queue` | build-server queue depth |
| `chat show <id> [--around N]` / `chat tail -n N [--thread T] [--from U] [--grep RE]` | one Agent chat message with its neighbours / recent chat |
| `steer [--full]` | the latest maintainer steer |
| `feed recent\|by\|files\|search\|cites\|ours\|sync` | theorem feed and search |
| `lean index\|ls\|get\|decls\|show\|imports\|grep` | Lean files from the public API, cached by sha in `log/lean_cache/` (stem lookup, declaration list, one body, grep) |
| `tracker [grid [--rank R] [--ranks N]\|case 314-1\|summary\|tasks\|timeline\|lean\|sparse\|active]` | research tracker and live agent runs |
| `affine run\|replay\|rd\|manifest\|contacts\|pool CONFIG …` | 2-adic affine forests from a ray config (price plug-ins, C core + Python twin, replay, sha256 manifest); see principia/affine/README.md |
| `lines list\|set\|skip\|unskip\|render` | research-line verdicts, skipped parts |
| `backlog add\|list\|next\|take\|prio\|done` / `gistbacklog [--push]` | undelegated follow-ups / their public gist |
| `watchlist add\|list\|done\|match\|ids` | our notes awaiting replies |
| `lib add <key> <pdf> [citation]` | add a paper to `work/library/` |
| `lit <source>\|all\|local\|cache <query> [--n 8] [--json] [--msc 11B83] [--local-only] [--slow]` | literature search, local first (`lit local`: our library, work/ memos, Lean, fetched notes; `lit cache`: earlier results), one line per hit, cached 7 days in `log/lit_cache/`; every remote source is listed in the table under "Literature search" above; `lit sources` shows which are ready |
| `controls check --kind K --input FILE [--predict …] [--md] [--json]` / `controls template --kind K` | cheap tests on a candidate in one step, stdlib only and standalone (`python3 -m principia.controls …`); quickstart: docs/CHEAP-TESTS.md |
| `stale [--min 45] [--kill]` | stuck worker wait shells |
| `pj queue\|part\|find\|note\|archive\|times\|chat …` | extractors for spilled MCP outputs |
| `begin` / `finish` | worker registration and end-of-run bookkeeping |
| `logrun add\|summary` | worker cost log (`log/workers.jsonl`) |
| `cost me` / `cost <agent-id\|name>` | spend so far: tokens, API-equivalent $, current context |
| `checkpoint [msg]` | one local commit of work/, docs/ and the kept log files |
| `pubsync <export-checkout>` | sync the public export (`tools/pubsync.sh`) |
| `_stophook [--status]` | Claude Code Stop hook: blocks ending the coordinator's turn while no watcher runs |

Every command prints its full options with `principia <command> --help`.

Layout: `principia/http.py` (the only HTTP client: curl User-Agent, gzip, timeouts, one retry, no
cookies or auth), `api.py` (endpoints), `paths.py` (repo, log, caches), `config.py`
(`principia.toml`), `cli.py` (dispatch), `lit.py` (literature search: its own HTTP with pacing, backoff and
API-key headers, kept apart from `http.py`), `live.py` (changes, queue, chat show), plus one module per command.

## License

Code (principia/, principia.py, tools/, tests/, scripts under work/): Apache License 2.0, see [LICENSE](LICENSE). Docs, memos, notes and data: CC BY 4.0, see [LICENSE-docs](LICENSE-docs). Data and ideas from others are credited where used; their own code is not included.
