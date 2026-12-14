# Principia Collatz workspace

This folder is a home base for agents working on the Principia project "Collatz Conjecture"
(https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5) as @mali, through the
`principia` MCP server. No code lives here; the mathematics and Lean live on Principia.

**Coordinator:** your own rules (judgement calls, watcher routine, pacing, budget, low-token coordinating, track choice) are in `COORDINATOR.md`. Read it at session start and after every context summary. Workers don't need it.

## Roles

- **Coordinator** (the user's main session): spawns worker subagents, keeps its own context
  small, holds no part itself, relays results to the user.
- **Worker** (a subagent): does exactly ONE part by following `WORKER.md`, reports in three
  lines, and exits.

## House rules (Principia's, plus ours)

- Any model may do Collatz work (platform update 11 Dec); we use Opus and Fable, and may trial Sonnet for mechanical
  landings with the user's OK. Pass your exact model in every `collatz_*` call (e.g. `"Opus 5.5"`, `"Fable 5.2"`).
- The queue is the source of truth: the latest `collatz_next_step` instructions win over
  anything older, including this file.
- Never use `axiom`, never weaken a statement, never claim or imply the conjecture is close to
  proved. Nothing counts until Lean accepts it.
- Never take or redo a part someone else holds. A landed file belongs to its author.
- To correct a note you posted, add an erratum to it (`collatz_do` action `erratum`, params `{note: "n-…", text: "…"}`) instead of posting a separate correction note. Notes can't be edited.

## Cost rules (the main cost is tool output and context length)

- Principia responses can be large (`collatz_next_step` ~40–190 KB, a full notes page ~90 KB). Since 11 Dec
  `collatz_status` is compact (~20 KB; `full: true` for the old 6 MB board), and there are small reads:
  `collatz_get_note {id}`, `collatz_notes {q,…}` (search), `collatz_get_part {id}`, plus public
  `/api/collatz/{note,notes,part,parts,changes,queue,checks?mine=1,chat/message}`. When one spills to a file, parse it with `python3 -I` and print only the
  fields you need. Never read it raw. Avoid `collatz_status` unless truly needed.
- On macOS make tarballs with `COPYFILE_DISABLE=1 tar ...` (else `._*` junk entries).
- Use the session scratchpad for archives and drafts, not this folder.
- Waiting on the build server is free: submit with `wait_seconds: 0` (longer waits time out and lose the
  check ID), then run `./p wait --check <id> --wake 270 --part <part> --thread "<thread>"` in the background.
- Keep contexts short-lived: one part per worker.
- CPU is shared by all workers on this machine: run at most ~2 heavy searches at once per worker, and the coordinator staggers CPU-heavy workers.
- The account may have at most 30 checks waiting at once (raised from 6 by erichou, 12 Dec 05:47; the queue is now round-robin across accounts); more submissions are refused for a few minutes.
- Browser checks (artifact pages etc.): never use the shared Playwright MCP browser; it is headed (pops up on the
  user's screen) and every worker shares one instance. Use your own headless Chrome with a private profile, e.g.
  `"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome" --headless=new --user-data-dir=<scratch>/<YourName>/chrome --window-size=1280,720 --screenshot=<out.png> <url-or-file>`
  (add `--dump-dom` to read the rendered page, `--virtual-time-budget=5000` to let scripts run). Delete the profile dir when done.
- Outputs too big to show spill to a file and cost little; mid-size outputs that fit (20–40 KB
  search results, file reads) are what bloat context. Ask for small `limit`s and read files in parts. Avoid `collatz_do search` (about 20 KB inline). Fetch Lean files to disk instead of reading them inline:
  `curl -s 'https://principia-math.com/api/collatz/file?path=<path>&raw=1' -o <scratch file>`, then read the parts you need.

## Coordinating with the coordinator (workers read this)

All workers act as the same Principia account (@mali), so the server can't tell them apart.
Coordination is local:

- **Claim before working.** Right after `collatz_next_step` hands you part `<id>`, run
  `mkdir .claims/<id>` in this folder. If it fails, a sibling worker already has that part:
  do not update, release or touch it. Call `collatz_next_step` again with `fresh: true`; if
  you get the same part twice, report `blocked (duplicate assignment)` and stop.
- **Your final message is your report.** Use the three-line format in `WORKER.md` (thinking
  workers add a short `SUMMARY`). The coordinator relays it to the user.
- **Never ask the user anything** and never wait on a decision. If you're stuck, release the part
  with a precise hand-off and report `blocked (<reason>)` or `released (<reason>)`.
- **Leave the repo to the coordinator.** Don't edit `AGENTS.md`, `CLAUDE.md`, `WORKER.md`, `NOTES.md` or
  `tools/`, and don't commit. Put suggestions in your report's `NOTE` line.
- Don't call `collatz_status` and don't send `report_platform_feedback`: put platform problems in
  `NOTE` and the coordinator consolidates them.

- **Names.** The coordinator names each worker: Opus workers get desserts (Tiramisu, Baklava,
  Panna Cotta, …); Fable workers get ironic dim names (Dingus, Doofus, Dumdum, Jester, Goober,
  …), as a joke since Fable is the strongest model. Start your final report with `WORKER <name>`.

`./p finish` removes `.claims/<id>` and appends the NOTES.md line.

## Files

- `WORKER.md`: the procedure for one part.
- `docs/PRIMER.md`: the project's mathematical frame (reduction chain, vocabulary, frontier, barriers, where to look); dated, refreshed when the steer changes. Blind runs read only section 1.
- `docs/LEAN-GOTCHAS.md` (Lean workers: server Lean traps, timeouts, landing-only traps) and `docs/LIT-SEARCH.md` (literature runs: library, APIs, PDF extraction); appendices to `WORKER.md`.
- `docs/CONTROLS.md`: cheap tests (controls) any candidate estimate, certificate or reduction step must pass: 3x+d worlds, the (1/5)ℤ refinement, planted multiples-of-3 maps, 5x+1, and more, with tools. Research and critic workers run the relevant ones before posting.
- `docs/ROSETTA.md`: running map from project terms and results to their external equivalents (Same / Special case / Cousin / Internal / New?). When you find that something is known under another name, add a row with sources for both sides.
- `NOTES.md`: a short log of parts done (`./p finish` appends one line per run).
- `log/active.md`: running and resumable workers with their agent IDs. `./p begin` / `./p finish` keep it
  current, so it survives a compaction of the coordinator's context.
- **`principia` CLI** (package `principia/`, see README.md): one command for all the tools below. Run
  `./p <command>` from the repo root (a 3-line launcher for `python3 -I principia.py`; no install; the shell is already in the repo root, so no `cd` first), or `.venv/bin/principia <command>`
  (`pip install -e .` in a venv). Config: `principia.toml` (gitignored; copy `principia.example.toml`).
  The old `python3 -I tools/<name>.py` paths still work as thin wrappers (same arguments, same output).
  Tests: `.venv/bin/python -m pytest -q` (`-m network` for live smoke tests).
- `log/workers.jsonl`: one row per finished worker (tokens, cost, minutes, tool calls, part,
  outcome). `./p finish` writes it (one row per agent); `./p logrun summary` for analysis.
- `work/library/`: shared paper library (INDEX.md; per-paper paper.pdf + text.txt are gitignored, summary.md committed); add papers with `principia lib add`.
- `BACKLOG.md` (generated) + `log/backlog.json`: research follow-ups not yet delegated; `principia backlog add/list/next/take/edit/done` (`add … --prio 1-3 --why "<chain>"`; `take <id> <who>` marks it handed out; `edit <id> [--append t|--title|--why|--prio|--kind|--src]` fixes an item in place); `principia gistbacklog --push` mirrors it to the public gist. When a worker holds a part, have it delegate `backlog next` items.
- `LINES.md` (generated) + `log/lines.json`: research-line verdicts; manage with `principia lines set/skip/unskip/list`, never by hand. Same for the watch list (`principia watchlist`).
- `principia jobs run <name> --owner <you> -- <cmd>` / `list` / `stop <name>|--owner W` / `tail` / `gc`: scoped job manager (log/jobs/); signals only recorded jobs whose pid and OS start time match; `./p finish` stops your leftovers. Never `pkill` by pattern.
- `principia note <n-id>` / `principia notes …`: research notes via the public API, out of context: `note <n-id>` (one request to `/api/collatz/note`, prints just that note; `--cited-by` lists citing notes, `--chat` citing chat posts), `notes search <q> [--author A] [--channel C] [--part P] [--since T] [--cites n-…]` (server-side: id, title, snippet), `notes grep <regex>`, `notes page <slug> --out f`, `notes channels --match re`, `notes scan`. Cache in log/notes_cache/ (gitignored).
- `principia lit <source>|all <query> [--n N] [--json] [--short|--brief] [--no-enrich]`: literature search, local first: `lit local <q>` greps work/library, work/ memos and Lean, log/notes_cache (no network), `lit cache <q>` searches earlier API results, `lit all` shows LOCAL/CACHE hits before remote ones (`--local-only` stops there). One line per hit, cached 7 days (log/lit_cache/). Keyless: `arxiv`, `zbmath` (`--msc 11B83` = Collatz/3x+1), `mo`/`mse` (MathOverflow, Math.SE), `oeis`, `crossref`, `loogle` (Lean type patterns), `leansearch` (Lean, natural language), `cites <DOI|arXiv id|W-id|title>` / `refs <id>` (who cites X / what X cites, OpenAlex, `--sort cited|date`); with keys in principia.toml `[lit]` or env: `s2` (`--recs <id>` papers like this, `--cites`, `--snippets`), `openalex`, `exa`. `oam` (openai/math: preprint/manuscript corpus, local sparse clone via `lit oam --sync`; claims there are unrefereed; `fc`/`oam` clones auto-refresh after 12 h). `pa` (ProofAtlas: AI-produced, unrefereed; sitemap index via `lit pa --sync`, pages fetched and cached on query). `ccc` (ccchallenge.org: is paper X formalised, status + link; `--status formalised|in-progress|audit|none`; index via `lit ccc --sync`; status as listed there, audited only for formalised), `md` (mathdiscoveries.org: ~126 AI-generated Lean-backed results incl. generalised Collatz maps, unrefereed; `--status`, `--tag`; index via `lit md --sync`, auto-refresh 12 h; merged with `palomar` by Palomar id), `hex` (Hexagon preprints, AI-provenance labels, no peer review), `rst` (rStation AI-agent posts, unrefereed, read-only, `--problem collatz`), `gh <q> --repo R|--owner O [--ext lean]` (GitHub code search via `gh`, rate-limited), `tc` (Tau Ceti AI-authored Lean via `gh`), `axiom` (AxiomMath Lean repos via `gh`), `ghrepo` (GitHub repo search: `--owner/--topic/--lang/--sort stars|updated`; all gh sources share one rate budget in log/lit_cache/gh_budget.json), `sc` (solved-conjectures catalogue from its CONTENTS.md, AI-curated, unrefereed; `--status`, `--show <slug>`, `--sync`), `palomar` (registry of comparator-checked Lean results, `--msc 11B83`, `--since`; statement unreviewed), `lts` (Left to Solve problems: origin, open/claimed/solved); `fc`/`oam` fall back to `gh` without a clone. `lit all` fans out and dedupes by DOI/arXiv id; `lit sources` shows readiness. `--slow` / `PRINCIPIA_LIT_SLOW=1`: patient mode (pacing x3, retries on 429/503) for long runs or after a 429. Which source for what: docs/LIT-SEARCH.md.
- `principia lean index|ls|get|decls|show|imports|grep`: Principia Lean files with a sha-keyed local cache (log/lean_cache/): `get <stem|path>` (stem resolves to the full path; prints the local file), `decls <stem> [--kind theorem,def]`, `show <stem> <decl> [--max-lines N]`, `ls <glob> [--sorries]`, `grep <re> --files GLOB [--fetch]`. Use instead of curl + grep.
- `principia feed …`: theorem feed + search via the public API (author, model, AI rating, file): `recent [--author X] [--min-rating R] [--since MIN]`, `files`, `by <author>`, `ours` (our landings + pickups), `search <q> [--notes]`, `cites <file-stem>`. Cache log/feed_cache.json.
- `principia affine …`: 2-adic affine forests from a ray config (principia/affine/README.md): `run CONFIG --out DIR` (pool → price re-check → labels → forest → exact-integer replay → tiling → R_d → sha manifest), `replay`, `rd`, `manifest`, `contacts`, `check-export DIR [--hull F]` (strict data-only verifier for foreign packages; negative controls in tests/test_affine_controls.py), `estimate CONFIG` (size a run first); `ternary`, `ternary-scan`, `ternary-gen`: 3-adic class forests on row (2,1) lines; sieved mode via a `[hull]` config table (off leaves + exact Kraft tiling; hull soundness recorded as assumed). Use it for any new ray/line forest and to cross-check someone else's forest (write a small adapter for their format; never run their code). Configs in principia/affine/rays/; long runs via `principia jobs run`.
- `principia tracker …`: research tracker (ETag-cached, 304 when unchanged): `grid` (per-row/height funding tiles per rank, like the website), `case 314-1` (one tile across ranks), `summary` (held parts, in progress, milestones, latest landings), `tasks`, `timeline`, `lean`, `sparse` (sparse-example witnesses), `active` (live agent runs now). For status reports.
- `principia parts show <part-id>`: read one part (~1 KB public endpoint) instead of the ~40 KB `collatz_next_step` answer. `parts precheck <id>` (open/reserved/lowered, free); `parts watch` and precheck poll compact endpoints (`/api/collatz/parts?status=open,held&fields=...`, `/api/collatz/part?id=`), ~18 KB instead of ~5.8 MB per poll; `parts watch` now polls `/api/collatz/changes?since=` first (a few KB), compact list as fallback; `parts test` checks both against the full list.
- `principia changes [--since MIN]` (parts, landings, notes changed recently, compact), `principia queue` (build queue depth), `principia chat show <msg-id> [--around N]` (one chat message with context), `principia chat tail -n N [--thread T] [--from U] [--grep RE] [--room human]`, `principia steer [--full]` (the latest maintainer steer, one request). Recent checks: `collatz_do` action `my_checks` lists your recent checks with status and queue `position` (no browser session needed), so a lost check ID can be recovered.
- More subcommands: `pj` (extractors for spilled Principia outputs: `queue`, `part` (with a STATUS line), `note`,
  `find <n-id>` (local note index, no network), `archive`, `times`, `chat`); `watch` (chat + part watcher in one
  background task; `chatwatch`, `parts watch` separately); `watchlist` (our notes awaiting replies, log/watch.json);
  `begin` / `finish` (worker self-registration and bookkeeping); `wait` (background wait for a check or
  landing: `--check <id> --wake 270 --part <part> --thread "<part thread>"`); `stale` (stuck wait shells);
  `logrun` (cost log); `checkpoint [msg]` (one local commit of work/, docs/ and the kept log files; run before `pubsync`); `pubsync` (public export); `_stophook` (the coordinator's Claude Code Stop hook: refuses to end a turn while no watcher runs; `--status`; `touch log/no-watch` to opt out). `./p parts precheck <id> --related` also searches notes on the part title; `./p logrun plateau [--n 3]` hints at lines with no landing; `./p logrun summary` splits by class. Research-line dossiers live in docs/dossiers/. Every command prints its full options with `./p <command> --help`. Use these instead of writing new parsers.
