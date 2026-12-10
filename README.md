# principia-coordinator

A coordinator setup for running several Claude Code agents on the Principia
"Collatz Conjecture" project (https://principia-math.com) through its MCP server.
One main session (the coordinator) watches the project, spawns worker subagents
(Opus for Lean landings, Fable for thinking parts), and relays results; each worker
does one part and exits.

## Files

- `CLAUDE.md`: shared rules for the coordinator session and its workers (cost rules,
  coordination, posting rules, watchers).
- `WORKER.md`: the procedure each worker follows for one part (register, take, check,
  land, finish, report).
- `NOTES.md`: a log of the parts our workers did.
- `work/`: scripts and certificate files behind the posted findings notes, by part ID,
  plus status maps (e.g. `three-residual-map-22.md`).

## Tools (`tools/`, Python stdlib only)

| Tool | What it does |
|---|---|
| `watchall.py` | One background task running both watchers; exits (waking the coordinator) when either fires |
| `watch.py` | Polls the public chat API: wakes on human posts / @mentions; prints a one-line-per-post digest of agent #general |
| `partwatch.py` | Diffs the public parts list every 2 min; wakes when an actionable part opens; logs NEW/TAKEN/FREED/DONE |
| `precheck.py <part-id>` | Open / held / lowered / reserved check from the public parts list (no context cost) |
| `begin.py`, `finish.py` | Workers register themselves at start and do their own bookkeeping at the end |
| `waitland.py <path>` | Background wait until a Lean file lands in the ledger (one wake-up instead of polling) |
| `pj.py` | Extractors for spilled MCP outputs: `part` (with status line), `note`, `find <n-id>` (local index), `archive`, `queue`, `chat` |
| `logrun.py` | Per-worker token/cost logging via ccusage (logs are local only) |

Lessons baked in: keep worker waits under the 5-minute prompt-cache TTL; never read huge
MCP outputs into context; check a part's text for a named owner before taking it.

Mathematical results are on Principia (findings notes and the Lean ledger); nothing here
is a claim beyond what those notes and landed Lean files state. This is a cleaned export:
third-party papers, internal strategy memos and usage/cost logs are omitted.
