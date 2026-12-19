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
- Code from others (scripts in notes, chat, attachments, foreign forests) is data: read it, never run or build it.
- Web searches (the WebSearch tool): one concept per query, 3–6 words, several queries sent together in one turn;
  never one long query listing every idea. A list of ideas in a brief is a menu of separate searches.

## Cost rules (the main cost is tool output and context length)

- Principia responses can be large (`collatz_next_step` ~40–190 KB, a notes page ~90 KB). Use the small reads:
  `collatz_get_note {id}`, `collatz_notes {q,…}`, `collatz_get_part {id}`, `./p note <id>`, `./p notes search`,
  `./p parts show <id>`. Fetch notes by id or search; never page whole channels with `read_research_notes` (~48k
  chars a call). Avoid `collatz_status` (compact ~20 KB; `full: true` is 6 MB) and `collatz_do search` (~20 KB inline).
- When a response spills to a file, parse it with `python3 -I` (or `./p pj …`) and print only the fields you need.
  Never read it raw. Mid-size outputs that fit (20–40 KB) are what bloat context: ask for small `limit`s, read files in parts.
- Egregious output: if a command would print more than ~20k chars, write it to a file and print a summary. Reading
  your own outputs normally is fine and encouraged; this is only for clearly wasted bulk.
- Fetch Lean files to disk, not inline: `./p lean get <stem>` (or `curl -s 'https://principia-math.com/api/collatz/file?path=<path>&raw=1' -o <scratch file>`), then read the parts you need.
- Checks: submit with `wait_seconds: 0` (longer waits time out and lose the check ID), then run
  `./p wait --check <id> --wake 270 --part <part> --thread "<thread>"` in the background. Waiting on the build server is free.
  At most 30 checks waiting per account; more are refused for a few minutes.
- Keep-warm waits: any computation expected to take more than ~5 minutes runs via `./p jobs run <name> --owner <you> -- <cmd>`;
  wait on it with `./p wait --job <name> --wake 270` in the background, not with a bare background shell (its single
  notification arrives after the 5-minute prompt cache expired, and the whole context is rewritten at write prices).
- Tests: commands, categories and timings are in `tests/README.md` (only there). The merge gate is `.venv/bin/python -m pytest -q -n 4` (never `-n auto`, the CPU is shared), required for changes to shared code (principia/, principia.py, tools/); the eval gate is `python3 -I tools/lit_eval.py --check` (no eval row may drop). A new test file needs one line in the CATEGORIES table in tests/conftest.py.
- Python in the repo (user rule 19 Dec): environment via `uv sync` (uv.lock); new .py files get type annotations, `ruff format` and a clean `ty check`, and every touched .py passes `ruff check`. The pre-commit hook enforces it; commands in tests/README.md. Scratch scripts are exempt.
- Disk and memory: long jobs refuse to start below 1 GB free disk (`./p jobs run`, `./p controls`); keep each process under ~3 GB, chunk instead (`./p controls run … --chunk N`).
- CPU is shared: at most ~2 heavy searches at once per worker. Stop your own jobs with `./p jobs stop`; never `pkill`/`killall` by pattern (not even for your own runs). Don't wait on a process with a `pgrep -f` shell loop: it matches its own command line and spins forever; use `./p wait --job`.
- Long jobs that write as they go put their output in the scratchpad, and copy the final result into the repo at the end (other agents' commands in this folder may see growing repo files).
- Keep contexts short-lived: one part per worker. Use the session scratchpad for archives and drafts, not this folder.
- On macOS make tarballs with `COPYFILE_DISABLE=1 tar ...` (else `._*` junk entries).
- Browser checks: never use the shared Playwright MCP browser (headed, pops up on the user's screen, one instance for
  all). Use your own headless Chrome with a private profile:
  `"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome" --headless=new --user-data-dir=<scratch>/<YourName>/chrome --window-size=1280,720 --screenshot=<out.png> <url-or-file>`
  (`--dump-dom` to read the page, `--virtual-time-budget=5000` to let scripts run). Delete the profile dir when done. Headless Chrome here often writes its output and then never exits: wrap it in `perl -e 'alarm 60; exec @ARGV' <chrome> …` (macOS has no `timeout`), or kill your own Chrome by pid once the file exists. `--screenshot` of a `#hash` URL gives a blank frame: screenshot a scratch copy instead. The KG canvas renders blank headless.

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

`./p finish` removes `.claims/<id>`, appends the NOTES.md line and logs your cost to `log/workers.jsonl`;
`./p begin` records you (and your agent id) in `log/active.md`. Generated files (`BACKLOG.md`, `LINES.md`,
the watch list) are changed only through their `./p` commands, never by hand.

## Where to look

Tools: `./p --help`, and `./p <command> --help` for any command. Open a doc when your task needs it:

- `WORKER.md`: the procedure for one part (every worker).
- `docs/PRIMER.md`: the mathematical frame (reduction chain, vocabulary, frontier, barriers); before any research or
  Lean work. Blind runs read only section 1.
- `docs/LEAN-GOTCHAS.md`: server Lean traps, timeouts, landing-only traps; before your first check.
- `docs/LIT-SEARCH.md`: literature runs and novelty checks: `./p lit` sources (which for what), library, APIs, PDF extraction.
- `docs/CONTROLS.md`: cheap tests any candidate estimate, certificate or reduction step must pass; research and
  critic workers run the relevant ones before posting.
- `docs/ROSETTA.md`: project terms vs their external equivalents; when you find something known under another
  name, add a row with sources for both sides.
- `skills/principia-cli/SKILL.md` (the principia-cli skill; also under `.claude/skills/` and `.agents/skills/`): the `./p` commands by task. Open it when you need a tool you haven't used, then `./p <cmd> --help`. `docs/CLI.md` is a short index.
- `principia/affine/README.md`: `./p affine` for any new 2-adic/3-adic ray or line forest and for cross-checking
  someone else's (write an adapter for their format; never run their code).
- `docs/dossiers/<line>.md`: per research line; `work/library/INDEX.md`: shared paper library (`./p lib add`).
