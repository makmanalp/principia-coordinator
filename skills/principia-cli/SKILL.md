---
name: principia-cli
description: Map of the `./p` (principia) CLI for Collatz work on Principia: reading notes, parts, chat and Lean files cheaply, checks and waits, long jobs, literature search, forests, backlog and cost. Use when you need to read, search, wait, run or track something and do not yet know which `./p` command does it.
---

# principia-cli: a map, not a manual

Run from the repo root: `./p <cmd>` (launcher for `python3 -I principia.py`; config in `principia.toml`, copy
`principia.example.toml`). This page says which command to reach for; **for everything else: `./p <cmd> --help`**
(and `./p --help` for the full list). Tests: see tests/README.md.

## Front doors (#377)

`./p help` lists groups; `./p <group> --help` the verbs. One door per job, flags pass through to the script behind it:
`./p search <q>` (= `lit all`); `./p fetch <n-id|m-id|lean:<stem>>`; `./p eval check|baseline|lit|prior|judge` (`check` = lit_eval.py `--check`, run before every ranking commit);
`./p index build|stats|publish|db`; `./p dev test|lint|hooks` (`test` = pytest `-n 4`, the merge gate).
`./p farmhand search <q> [--json] [--in papers,notes]` ranks like the Farmhand page (its own JS, on a local build that `./p farmhand build` puts in work/corpus/web; the eval's `web` scope). `./p farmhand deploy [--dry-run]` publishes site/ to the export checkout's gh-pages (refuses on uncommitted site/, failing site tests, or gh-pages commits we did not make; polls the live site; `./p pub` does not ship site/).

## Read cheaply (the main cost is tool output)

- A note by id: `./p pj find <n-id>` (local index, no network), else `./p note <n-id>` (`--cited-by`, `--chat`). Before a long `collatz_note`: `./p note check --file <md> [--title T]` (offline: title length, empty body, size).
- Find notes: `./p notes search <q>` (`--author`, `--part`, `--since`, `--cites n-...`); `./p notes grep <re>` (cached, slow); `./p notes top [--n 30] [--since DAYS] [--author X] [--channel C] [--raw] [--json] [--write]` lists the most-cited notes (swarm-capped PageRank, age-adjusted; a listing, not a filter).
- A part (~1 KB, instead of the ~40 KB `collatz_next_step`): `./p parts show <id>`; open or taken? `./p parts precheck <id>` (`--related`).
- What changed: `./p changes [--since MIN]`; build queue depth: `./p queue`.
- Chat: `./p chat tail -n N [--thread T] [--grep RE] [--room human]`; one message: `./p chat show <msg-id> [--around N]`.
- Maintainer steer: `./p steer [--full]`.
- A spilled MCP output: `./p pj queue|part|note|archive|times|chat <file>`; an attachment: `./p pj archive <file> <n-id> <dir>`.
- Lost a check id: `collatz_do` action `my_checks`.
- Never page `read_research_notes` (~48k chars a call), never `collatz_do search` (~20 KB), avoid `collatz_status`.

## Lean files and theorems

- Fetch to disk, then read parts: `./p lean get <stem|path>` (prints the local path; cache log/lean_cache/).
- `./p lean decls <stem> [--kind theorem,def]`; `./p lean show <stem> <decl> [--max-lines N]`.
- `./p lean ls <glob> [--sorries]`; `./p lean grep <re> --files GLOB [--fetch]`; `./p lean imports <stem>`.
- Dependencies: `./p lean deps <decl>|--compare A B` (source level); exact ones from a local sandboxed Lean build:
  `./p lean exact scan|build <stems>` (build is heavy: `./p jobs run ... --mem-gb 8`; `--timeout SECS` per module, default 900; `--max-footprint-gb G` kills a compile past G GiB private memory, default 12; `--exclude GLOB` (repeatable) skips modules and their users; `--stub GLOB` (repeatable) compiles matching modules with theorem proofs replaced by `sorry` (graph marked `proof_stubbed` / `depends_on_stub`; keep passing it, or they rebuild with real proofs); a stopped build keeps its finished modules; `--slow [--top N]` = costliest compiled modules), then `./p lean deps --exact ...`, `--vs-text`.
  Incremental (source hash + transitive imports) and merged into one cache; `--from-snapshot` reads anton's ledger snapshot clone as text
  (named targets also read the live ledger for modules the clone lacks or predates; `--all`/`--sample` use the clone only)
  (`scan --from-snapshot --all`: counts and top skip reasons), `--sample N`, `--jobs N` (refused when N x peak footprint exceeds free RAM or `--mem-gb`).
- Check your OWN file against that build, sandboxed: `./p lean exact check <file.lean>` (missing and stubbed imports are reported; the server check stays the verdict; docs/LEAN-GOTCHAS.md).
- Raw fallback: `curl -s 'https://principia-math.com/api/collatz/file?path=<path>&raw=1' -o <scratch file>`.
- Theorem feed: `./p feed search <q> [--notes]`, `feed recent [--author X] [--since MIN]`, `feed ours`, `feed cites <stem>`.

## Checks and waits

- Submit a Lean check with `wait_seconds: 0` (longer waits time out and lose the id), then in the background:
  `./p wait --check <id> --wake 270 --part <part> --thread "<thread>"`; rerun on each `WAITING`.
- Keep `--wake 270`: the prompt cache expires at 5 min. At most 30 checks waiting per account.
- Background a wait with `run_in_background` alone, never with a trailing `&` (or `nohup … &`) too: the shell exits at
  once with empty output while the wait runs on, orphaned. Fallback: `./p jobs run`, then a foreground
  `./p wait --job <name> --wake 115`.
- Stuck wait shells: `./p stale [--min M] [--kill]`.

## Chores (the whole refresh cycle)

- `./p chores [--dry-run]` runs notes, papers, library, github, index, eval, publish, site, graph, prior, pack in order: one line per step, one summary (`log/chores/<run>/SUMMARY.md`, step logs beside it, state in `log/chores/state.json`, or `$PRINCIPIA_CHORES_DIR`). Select with `--only a,b`, `--skip a,b`, `--from step`; `--from` counts earlier steps as done when they are ok since the last publish (carried over); a blocked step makes the run exit 1, reason on stderr and in SUMMARY.md; after a failure `./p chores --resume` restarts at the failed step (keeping that cycle's `--from`/`--only`) (`--redo step` repeats a done one; on a finished cycle it runs only the named steps and reuses the rest, so `--redo publish` publishes without rebuilding index or eval). A run that was killed (crash, power loss) is also resumed, keeping its done steps. When the index step runs too, papers calls `corpus refresh --no-index` and the index step follows its build with `corpus refresh --after-index`; `--status` prints the state. On a fresh machine `--since 2026-12-30` starts github and prior (the date-based steps) from that date; a step that already ran keeps its own. Policy (go as far as you can): one source failing, shrinking below half its rows, or timing out a fetch step does not stop the run. The index keeps that source's last good rows, marks them stale (build summary and snapshot manifest `stale`: last ok, error), finishes and publishes; chores reports the step `partial` naming the source, in SUMMARY.md and on stderr, and exits 5 (1 failed, 3 disk, 4 locked). A source stale over 3 days becomes a failure (exit 1); `./p lit index --build --allow-failed a,b` accepts a known outage or intended shrink. Hard failures that stop the run: the index build crashing, the eval gate, the publish shrink guard (also when the previous manifest cannot be fetched; only a 404 means first publish), the public/private scan, publish integrity. Every step has a timeout (index/eval/site/graph 30m, publish 60m, fetch steps 2-3h, prior 4h; `--timeout STEP=MINUTES`); a timed-out step fails with "timeout" (fetch steps: partial). `./p chores --allow-failed SOURCE` passes a known outage to the index build. Telling someone: any non-zero exit writes `log/chores/ALERT` (and `<run>/ALERT`; a clean run removes the top one) and, if `PRINCIPIA_CHORES_NOTIFY` is set, runs that command with the alert text on stdin (`CHORES_EXIT`, `CHORES_RUN` in its environment; nothing is sent anywhere by default). A step may print one `CHORES-STATUS {"status": "ok|partial|failed", "detail": ...}` line (only when `PRINCIPIA_CHORES_STEP` is set, which chores does; `principia/chores_status.py`); chores takes the worse of it and its output regexes. `./p farmhand deploy` refuses without node unless `--allow-no-node`; the Farmhand footer warns when the index is over 3 days old.
- Publish runs only when index succeeded and the eval gate passed, or with `--accept-eval "<reason>"` (recorded; only for a real regression line, not a crashed eval). `--allow-shrink SOURCE` is passed on to `publish_index.sh` only when you give it. Network failures are retried (30 s, 2 min, 5 min), then the step is `failed (network)`. A step that exits 0 but reports a partial result (library sources failed, ghpoll `stopped early`, Hugging Face upload unfinished) is `partial`, not ok. `--arg step="flags"` adds flags to one step (e.g. `--arg library="--big"`).
- Step 0 is the doctor (`./p chores --doctor` alone): refuses when an input is missing or >5% smaller than `log/data_manifest.json` or the last good cycle, or a planned step lacks a login (`--allow-small ENTRY REASON`). Moving machines: `./p data pack --out DIR [--split 95M]` / `./p data fetch --from DIR|URL|gh-release:O/R@TAG` / `./p data unpack DIR` / `./p data publish [--dry-run]` (pack + release on the private repo; chores step `pack` runs it with `--pack` or when the last release is over 7 days old; verified manifest and part checksums, no secrets), docs/NEW-MACHINE.md. In a session that may not write GitHub releases (cloud), publish skips the dated release and `index-latest` and uploads to Hugging Face only; the doctor notes it up front.
- Agent steps stay with the agent: publish the graph artifact (`work/kg/index.html`), judge the prior-art candidates, post the digest. Long run: `./p jobs run chores --owner <you> --mem-gb 0 -- ./p chores`, then `./p wait --job chores --wake 270`.

## Long jobs (anything over ~5 min)

- Start: `./p jobs run <name> --owner <you> [--min-free-gb 1] [--mem-gb 3] -- <cmd>` (detached, log/jobs/<name>.log, refuses below 1 GB free disk; memory cap 3 GB, 0 = none: RLIMIT_AS on Linux, RSS poll on macOS).
- Wait: `./p wait --job <name> --wake 270` in the background (rerun on each `WAITING`; ends `DONE`/`ENDED job <name> exit=<n>`).
- Watch or stop: `./p jobs list [--owner W]`, `./p jobs tail <name> [-n N]`, `./p jobs stop <name>`. Never `pkill`/`killall`.
- Keep a process under ~3 GB: chunk instead (`./p controls run ... --chunk N`). At most ~2 heavy jobs at once.
- Write big outputs to a file and print a summary (egregious: over ~20k chars).

## Literature and library

- `./p lit corpus "<q>" [--long|--brief|--fulltext]`: local prior-art index (abstracts, theorem statements, constants; instant, no network; a miss is not novelty). `./p prior <n-id|"text">` (beta, a one-shot first pass): ranks papers and project notes against a claim's sentences and constants; read the hits, a miss proves nothing (docs/LIT-SEARCH.md "Prior-art scan"). `./p prior --sweep --since-last` ranks all new notes (any author) and writes a candidates TSV; procedure: docs/PRIOR-SWEEP.md. Details: docs/LIT-SEARCH.md "Local corpus first".
- `./p lit cards [--quantifier Q --map M --role R --min-const X --basis B --world-blind yes --text RE --paper KEY --coverage L --json]`: filter the paraphrased result cards (quantifier, map, typed constants, project links, coverage vs our Lean/notes); `lit corpus --long` and `prior` show `card:` lines for hits that have cards.
- `./p lit corpus --refs|--cited-by <key|doi|arxiv> [--sort pagerank|date] [--n N]`: citation hops from the local graph, no network, with PageRank. Hits and `prior` show `pr=`. The FTS index builds itself on first use; no INDEX.jsonl (public clone) falls back to `index_public.jsonl`; `lit corpus --rebuild --dry-run` lists the open-access texts it would refetch.
- `./p lit corpus --build-fts`: build the local FTS5 body index `work/corpus/fts.sqlite` (~15 s, incremental); makes `lit corpus`/`prior` see paper bodies. `prior --sweep --jargon off` skips the Rosetta-translated second pass.
- `./p lit all "<q>"` (local first, then remote), `./p lit local <q>` (no network), `./p lit <source> <q>`, `./p lit sources` (anonymath.ai: `./p lit anon "<q>" [--msc C --from D --to D]`, `--show ID`). `./p lit aac "<q>"`: Alpöge–Anonymous–Claude Lean results (41 statements, further theorems, shared structures; offline cards, `--sync` to rebuild, `--status statement|further|structure|bridge`; Lean-checked, fidelity unsettled). `./p lit stacks "<q>"`: Stacks Project tags joined with the AxiomMath Lean formalization (Core human-reviewed, Frontier AI-written; offline cards; `--sync` streams both repos and writes work/corpus/stacks_new.md; `--status core|frontier|formalized|unformalized|lemma|theorem|definition|section`).
- "Already formalized in Lean?": `./p lit fc <name>`. Which source for what: docs/LIT-SEARCH.md. Worked examples with real output: docs/LIT-SHOWCASE.md.
- Add a paper: `./p lib add <key> <pdf> [cite]` (work/library/).
- Look at PDF pages (figures, tables, scans): `./p lib render <pdf|key> --pages 3,5-7 [--dpi 150] [--out DIR]` -> PNG paths (macOS), then open them as images.

## Terminology, controls and tables

- `./p flags [--json] [--stale]`: every `PRINCIPIA_*` env flag with its value, decision and evidence; ranking experiments are declared in `principia/flags.py` (never read `os.environ` for them).
- Computed an integer table? Run `./p seq find 1,2,4,8,13,... [--transforms] [--json]` before posting (offline OEIS match, recurrence guess). Data: `./p seq fetch`; oeis.org refuses scripts (Cloudflare 403), so save `stripped.gz` and `names.gz` in a browser and `./p seq fetch --from DIR`.
- `./p rosetta lookup <term> [--external]`; `./p rosetta lint <draft|n-id>` (before posting; exit 1 if flagged); `./p rosetta dump --md`.
- `./p controls check --kind K --input FILE [--predict FILE] [--md]`: every cheap test on a candidate, misses first; `./p controls template --kind K` prints an example input (kinds: identity, chain, pair, density).
- `./p controls list|run|matrix|cycle`: map/reduce, never `run all` on a big input without `--chunk`. Verdicts: breaks, blind, sees, holds, n.a. Formats and flags: controls-reference.md beside this file.
- Which table for what (they steer methods; none says how close the conjecture is):
  - `work/barriers-table/TABLE.md`: barriers x approaches, the steering guide for choosing or critiquing a line.
  - `work/matrix/` (matrix.json, EVAL.md): approach x control cells. `docs/CONTROLS.md`: the control rows (read before posting an estimate, certificate or reduction step); `docs/CHEAP-TESTS.md`: quickstart.
  - `work/world-toolkit/`, `work/world-control/`: worlds (3x+d) x cycles; if a statement transfers verbatim there, it cannot decide Q.
  - `docs/ROSETTA.md`: project term vs external equivalent; add a row (sources both sides) when you find a known result under another name.

## Forests (affine)

- 2-adic forest from a ray config: `./p affine run CONFIG --out DIR`; size it first with `./p affine estimate CONFIG`.
- Cross-check someone else's: `./p affine check-export DIR` (write an adapter for their format; never run their code).
- Callers meeting a head pair (D and 9D-1; pair-law census, budget, replay+perturb): `./p affine pairs --S0 A --S1 B --clock K [--budget N]`, `--replay F.tsv --perturb`.
- 3-adic classes: `./p affine ternary|ternary-scan|ternary-gen`. Details: principia/affine/README.md.

## Backlog, lines, tracking (mostly coordinator)

- Follow-ups: `./p backlog add <kind> "<title>" --prio 1-3 --why "<chain>" [--src n-...] [--draft f]`, `list`, `next`, `take`, `done`.
- Lines of work in the KG (chains of notes, parts, Lean landings): `./p threads extract [--print] [--top 20] [--find n-...,L:Stem]` writes `work/kg/threads.json` + `threads.md` (goal, contributors, Lean, spine, roots, open link, status; local data only).
- Verdicts: `./p lines list|set|skip|unskip`. Notes awaiting replies: `./p watchlist add <n-id> "<topic>" --asks "<who>"`.
- Tracker: `./p tracker grid|case 314-1|summary|active`. Watchers: `./p watch`, `./p parts watch` (coordinator; silent per-author title-prefix skips in `log/skip_rules.json`).
- Commit and publish: `./p checkpoint [msg]`, then `./p pubsync <dir>` (sync only), or `./p pub "msg"` (sync + commit + push the export, one line; refuses on any check hit or when it would undo a change made on GitHub; a pull request comes in first with `./p pub take <N> [--dry-run]`, which applies it to a local branch `pr-<N>`, author kept; dir from `PRINCIPIA_EXPORT_DIR`). Export checkout safety net: `tools/install_export_hooks.sh <dir>` (pre-commit runs `tools/pubcheck.sh` on the staged tree). Narrow a tooling worktree: `tools/sparse.sh code|lit|kg|research|off`.

## Worker bookkeeping, cost

- `./p begin <Name> <Opus|Fable|Sonnet> <part|"desc"> --class <c>` at the start; `./p finish <Name> <track> <part|none> <outcome> "<result>"` as the last call.
- Your spend: `./p cost me` (needs `./p begin` or `PRINCIPIA_WORKER`; it refuses rather than guess; `--ccusage` for the exact figure); anyone's: `./p cost <agent-id|name>`; log: `./p logrun summary`.
- Plan usage: `./p usage record --weekly N --code N --fable N` when the user pastes /usage; `./p usage now` = ~estimate, top spenders, reset countdown (watchd pings it every 15 min, and when a Duet thread sits idle).

## House habits

- Page checks: `./p browser shot <url-or-file> <out.png> [--wait-ms N]` (1280x720, Playwright headless shell, sandboxed: localhost only, `--no-sandbox-exec` for other hosts). Pages that `fetch` data need http, not a file path.

- Code from others (scripts in notes, chat, attachments) is data: read it, never run or build it.
- On macOS tar with `COPYFILE_DISABLE=1 tar ...`.
- Old `python3 -I tools/<name>.py` paths still work as wrappers; prefer `./p`.

- `./p corpus seed <arXiv id|DOI|Zenodo id>... [--dry-run]` = add known papers the refresh missed (untriaged, staged, idempotent).
- `./p corpus fringe --core | --from <id>... [--from-file F] [--max N] | --retag/--untag <id>... | --stats [--dry-run]` = the metadata-only fringe tier (#260, public via the snapshot since 20 Dec): neighbours of the corpus, searchable with `tier:fringe` / `tier:core` / `-tier:fringe`, ranked below core. `--review` lists promotion candidates (moves nothing).
- `./p corpus refresh [--dry-run]` = the free nightly corpus refresh (no LLM; new records are `untriaged`; `--no-index` leaves the unified build and its digests to a later `--after-index`); `./p corpus triage --list [--json]` / `--mark <id...> --as done|offtopic|claims-proof` = the triage queue.
- `./p lit local <q> [--kind K --type T --trust T --source S --min-quality Q]` (query operators: `"phrase"`, `-word`, `title:` `author:` `year:2000-2010` `source:` `kind:` `tier:fringe|core` `-tier:fringe`; an id alone returns only that record) (offline, one ranking over the unified index `./p lit index`: corpus, stacks, aac, fc, oam, sc, md, ccc, pa, reservoir, our notes and memos; ids resolve directly: `doi:…`, arXiv id, ORCID, Stacks tag, `lean:Name`, `n-…`; recipes in docs/LIT-SEARCH.md), `./p lit sync [--only a,b] [--big|--rotate-big]` (fetch/index every local source; big ones oam, stacks are skipped unless opted in; nightly: `--rotate-big`), `--json` on any lit command; every lit search ends with a `scanned / not scanned / stale` footer (docs/LIT-SEARCH.md). A fresh clone downloads the public index snapshot on first use (`--no-snapshot` skips); `./p lit index --export-public F` / `--import-public [F|URL]`, nightly upload `tools/publish_index.sh`; `--export-web DIR` builds the database of Farmhand, the search page (site/, `tools/range_server.py`).
