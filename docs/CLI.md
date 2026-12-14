# The `principia` CLI, by task

Run `./p <command>` from the repo root (a 3-line launcher for `python3 -I principia.py`; no install, no `cd`),
or `.venv/bin/principia <command>` after `pip install -e .`. Config: `principia.toml` (gitignored; copy
`principia.example.toml`). Every command prints its full options with `./p <command> --help`; this page says
which one to reach for. Old `python3 -I tools/<name>.py` paths still work as thin wrappers. Tests:
`.venv/bin/python -m pytest -q` (`-m network` for live smoke tests).

## Read a note, a part, chat, the steer

| task | command |
|---|---|
| a note by id | `./p pj find <n-id>` (local index, no network), else `./p note <n-id>` (one request); `--cited-by` lists citing notes, `--chat` citing chat posts |
| find notes | `./p notes search <q> [--author A] [--channel C] [--part P] [--since T] [--cites n-…]` (server-side: id, title, snippet); `notes grep <re>` (cached, slow); `notes page <slug> --out f`; `notes channels --match re`; `notes scan`. Cache: log/notes_cache/ |
| one part | `./p parts show <part-id>` (~1 KB: goal, steer, sources, thread, holder) instead of the ~40 KB `collatz_next_step` |
| is a part open? | `./p parts precheck <id>` (open/reserved/lowered); `--related` also searches notes on the part title |
| what changed | `./p changes [--since MIN]` (parts, landings, notes; compact), `./p queue` (build-queue depth) |
| chat | `./p chat show <msg-id> [--around N]`, `./p chat tail -n N [--thread T] [--from U] [--grep RE] [--room human]` |
| the maintainer steer | `./p steer [--full]` |
| a spilled MCP output | `./p pj queue\|part\|note\|archive\|times\|chat <file>` (`pj part` adds a STATUS line) |
| a note attachment | `./p pj archive <file> <n-id>[,<n-id2>] <dir>` (base64 xz tarball, maybe split over two notes; compare the SHA-256) |
| lost a check id | `collatz_do` action `my_checks` (recent checks, status, queue `position`) |

Never page `read_research_notes` (~48k chars a call) or use `collatz_do search` (~20 KB inline).

## Lean files and theorems

| task | command |
|---|---|
| fetch a Lean file | `./p lean get <stem\|path>` (sha-keyed cache in log/lean_cache/; prints the local path) |
| list declarations | `./p lean decls <stem> [--kind theorem,def]` |
| one declaration | `./p lean show <stem> <decl> [--max-lines N]` |
| find files / grep | `./p lean ls <glob> [--sorries]`, `./p lean grep <re> --files GLOB [--fetch]`, `./p lean imports <stem>` |
| raw fallback | `curl -s 'https://principia-math.com/api/collatz/file?path=<path>&raw=1' -o <scratch file>`; definitions also via `collatz_read <path>` |
| theorem feed | `./p feed recent [--author X] [--min-rating R] [--since MIN]`, `feed by <author>`, `feed files`, `feed ours` (our landings + pickups), `feed search <q> [--notes]`, `feed cites <file-stem>`. Cache log/feed_cache.json |

## Terminology (docs/ROSETTA.md)

`./p rosetta lookup <term> [--external] [--json]` (project term or alias -> external equivalent, grade, sources, caveats; top 3), `./p rosetta dump [--md|--json|--csv] [--grade G]`, `./p rosetta lint <file|-|n-id> [--json] [--all]` (project terms without a nearby gloss; exit 1 if flagged; one flag per term unless `--all`).

## Search literature

`./p lit all "<q>"` (local corpus and cache first, then remote sources), `./p lit local <q>` (no network),
`./p lit <source> <q>`, `./p lit sources` (what is ready). Which source for what, flags, keys, slow mode:
`docs/LIT-SEARCH.md`. Add papers with `./p lib add <key> <pdf> [cite]` (library in work/library/).

## Compute: forests, long jobs, waiting

| task | command |
|---|---|
| 2-adic affine forest from a ray config | `./p affine run CONFIG --out DIR` (pool, price re-check, labels, forest, exact-integer replay, tiling, R_d, sha manifest); `affine estimate CONFIG` sizes a run first; `replay`, `rd`, `manifest`, `contacts` |
| check someone else's forest | `./p affine check-export DIR [--hull F]` (strict data-only verifier; write a small adapter for their format, never run their code) |
| 3-adic class forests on row (2,1) lines | `./p affine ternary`, `ternary-scan`, `ternary-gen`; sieved mode via a `[hull]` config table. Details: principia/affine/README.md; configs in principia/affine/rays/ |
| run a long computation | `./p jobs run <name> --owner <you> [--min-free-gb 2] -- <cmd>` (detached; log/jobs/<name>.log; exit status recorded; refuses to start below 2 GB free disk) |
| watch / stop it | `./p jobs list [--owner W] [--all]`, `./p jobs tail <name> [-n N]`, `./p jobs stop <name>\|--owner W`, `./p jobs gc`. Signals only recorded jobs whose pid and OS start time match; `./p finish` stops your leftovers |
| wait for a job, cache warm | `./p wait --job <name> --wake 270` (Bash `run_in_background`): every ~270 s one line (alive, elapsed, last log line), rerun it; at the end `DONE`/`ENDED job <name> exit=<n>` and at most 10 log lines. Cap `--max-min` (default 180) |
| wait for a Lean check | `./p wait --check <id> --wake 270 --part <part> --thread "<thread>"` (rerun on each `WAITING`; ends DONE / FAILED / TIMEOUT / GAVE UP, `UPDATE DUE` near the hold lapse, or early on a thread post) |
| stuck wait shells | `./p stale [--min M] [--kill]` |

## Cheap-test controls (docs/CONTROLS.md)

`./p controls check --kind K --input FILE [--predict FILE|id=verdict,…] [--name N] [--md] [--json]` is the one-step front door (every control, one table, misses first; `--md` findings block, `--json` matrix cells) and `./p controls template --kind K` prints an example input (docs/CHEAP-TESTS.md). `./p controls list` (registry: id, CONTROLS.md rows, world, label; manual rows with the reason),
`./p controls run <id|id,id|row:N|all> --kind identity|chain|pair|density --input FILE [--mode auto|scaled|literal]
[--samples N] [--depth k] [--label cycle|visits:v|mod:q|entrance:m] [--meta k=v,…] [--json]
[--chunk N] [--jobs J] [--out DIR] [--max-mem-mb 3000] [--min-free-gb 2] [--in-process]` (one line per control:
verdict, mode, counts, first witness), `./p controls matrix --kind K --input FILE [--name A]` (one approach's cell row
across all controls, JSON for work/viz-ideas), `./p controls cycle WORD [--d D]` (row 3: rational cycle of a parity
word). Verdicts: **breaks** (the candidate's mechanics fail there: the control has teeth), **blind** (mechanics go
through although the control's conclusion is false there), **sees** (density bound holds and predicts the failures),
**holds** (no failure sampled), **n.a.**. Mode `scaled` moves world-1 constants into 3x+D along x -> Dx (row 1, and
row 2's (1/5)Z); `literal` keeps the integers; `auto` = scaled for identity/chain on 3x+D worlds.

**Map/reduce (default since the 14 Dec disk-full incident).** Each (control, chunk) cell runs in its own short-lived
process (`./p controls map …`) that streams `--chunk N` items (identity rows, chain buyer positions, pair n, density
n; defaults 2000 / 2000 / 2000 / 100000), appends one JSON line (counts, first witnesses, its peak RSS) to
`DIR/<control>.jsonl` and exits. Controls run one after another, at most `--jobs J` cells at once (default 1).
`./p controls reduce <DIR|cell.jsonl …> [--json]` merges chunk lines into the verdicts (identical to a one-chunk
run; `run` does it for you and prints `peak RSS per cell` on stderr). Every process aborts cleanly above
`--max-mem-mb` (RLIMIT_AS on Linux, an RSS check every few hundred items everywhere) and every run refuses to start,
or stops, below `--min-free-gb` free disk. Orbit caches are bounded (2^19 entries per world). `--in-process` keeps
everything in one process (small inputs only). **Never `run all` on a big input without `--chunk`**, and keep
density `--samples` modest (5x+1 runs ~0.4 ms per n: 2^21 n is ~15 min).

Input formats (JSON with these keys, or the TSV shown):
- identity: TSV rows `xc xs i yc ys j` = T^i(xc + xs t) = T^j(yc + ys t), or `{"rows": [{"x": [xc, xs], "i": i, "y": [yc, ys], "j": j}]}`.
  Checked symbolically by forced orbits when the world has no plants, and on sampled t.
- chain: a Sheet/Chain call table as in work/fee-halving/calls_stage*.tsv plus stage data
  (`# clock=7 modulus=1152 initial=82 bound_bits=54` line or `--meta`; arm x -> 9x-1 by default, `arm=9:-1`), or
  `{"modulus", "initial", "arm": [9, -1], "bound_bits", "leaves": [{"c", "s", "clock", "hops": [{"c", "s", "back", "k"}]}]}`.
  Checks the chain identity per buyer, Q(v) = fate(v) = fate(arm v), soundness and descent (a failed call 0 < d < 2^bits v).
- pair: `{"a": 6}` (P(1 + 3^a n) <-> P(2 + 3^a n)) or `{"class": [c, s], "arms": [[1, 0], [9, -1]]}`; optional
  `"leaves_file"`: lastline.c leaves (MERGE/PAIR/CENTRE lines; a leaves file given directly as `--input` works too).
  Reports failed pairs, the symbolic merge share at depth k, leaf replay.
- density: `{"quantity": "fail"|"reach", "bound": "<="|">=", "f": "x**0.65", "xmin": 1024, "step": 1, "odd": false}`,
  evaluated at x = xmin 2^(i step), i < samples.

Example: `./p controls run plant5 --kind chain --input work/fee-halving/calls_stage1.tsv --meta clock=7,modulus=1152,initial=82,bound_bits=54`
prints `plant5 blind literal buyers=2000 unlocated=0 mech_fail=0 failed=229 unsound=0 no_descent=0 neg_t=0 | least failed
buyer 2386 (fates 5 / 1)`: the tower is 5-blind (no arm fails), and B* = 2386 is Dingus65's least failed buyer.

## Worker bookkeeping and cost

| task | command |
|---|---|
| register / finish | `./p begin <Name> <Opus\|Fable\|Sonnet> <part\|"desc"> --class <c>`; `./p finish <Name> <track> <part\|none> <outcome> "<result>"` (logs cost, NOTES.md line, removes the claim, commits) |
| your spend so far | `./p cost me` (tokens, API-equivalent $, current context, turns). Finds you by worktree folder, `$PRINCIPIA_WORKER` via log/active.md, or `--agent <id>`. `--ccusage` for the exact figure |
| anyone's spend (coordinator) | `./p cost <agent-id\|worker-name>` |
| cost log | `./p logrun summary [--last N\|--all]`, `logrun plateau [--n 3]` (lines with no landing; hint only) |

## Research tracking (mostly coordinator)

| task | command |
|---|---|
| follow-ups not yet delegated | `./p backlog add <kind> "<title>" --prio 1-3 --why "<chain>" [--src n-…] [--draft f]`, `list`, `next`, `take <id> <who>`, `edit <id> [--append t\|--title\|--why\|--prio\|--kind\|--src]`, `done`. BACKLOG.md is generated; `./p gistbacklog --push` mirrors it |
| research-line verdicts | `./p lines set/skip/unskip/list` (LINES.md generated; never edit by hand) |
| our notes awaiting replies | `./p watchlist add <n-id> "<topic>" --asks "<who>"`, `list`, `done`, `match` |
| project tracker | `./p tracker grid` (funding tiles per row/height), `case 314-1`, `summary`, `tasks`, `timeline`, `lean`, `sparse`, `active` (ETag-cached) |
| watchers | `./p watch` (chat + parts, one background task), `chatwatch`, `parts watch` (polls `/api/collatz/changes?since=` first), `parts test`; `./p _stophook [--status]` (coordinator Stop hook; `touch log/no-watch` opts out) |
| commit and publish | `./p checkpoint [msg]` (one local commit of work/, docs/, kept logs; run before `pubsync`), `./p pubsync <dir>` |

Research-line dossiers: docs/dossiers/. Shared paper library: work/library/INDEX.md (summary.md committed; pdf
and text.txt gitignored).
