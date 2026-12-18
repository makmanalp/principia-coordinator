# Review: CLI core and worker operations (Sorbet187, book of Mali)

**Stage:** 90% (in daily use). **Verdict:** push as is, but fix #1 soon: it is the one place where parallel workers can silently eat each other's bookkeeping.

## What matters most

1. **Shared state files are read-modify-write with no lock.** Checked, not assumed: `grep flock` finds locks in `lit.py`, `corpus_fts.py` and `internal_prior.py`, and none in the worker-ops files.
   - `principia/logrun.py:75-83`: `add` reads all of `log/workers.jsonl`, drops the old row, writes the whole file back. Two workers finishing at the same moment (the normal case) means one row, with its cost, vanishes. Both use the same `.jsonl.tmp` name, so they can also collide mid-write.
   - `principia/begin.py:20-52` (`classes.json`, `claims.json`) and `begin.py:140-147` plus `finish.py:121-123` (`active.md`): each reads the file, edits it, writes it back. Worker A's `begin` can erase worker B's row or claim name, and `finish` then removes the wrong claim, or none.
   - `principia/backlog.py:35,77` and `lines.py:58`: `load()`, change, `save()`, with `next_id` taken from the loaded copy. Two `add` calls at once get the same id or lose an item. The shared `.tmp` name has the same problem.
   - Fix (about 25 lines): one helper in `paths.py`, `with locked(path):`, that takes `fcntl.flock` on `<path>.lock` (the pattern already in `corpus_fts.py:131-156`). Wrap the load-to-save span in logrun, begin's three files, finish's active.md rewrite, backlog and lines. Use `tmp = f"{path}.tmp-{os.getpid()}"`. `paths.write_json` already exists, so give it the pid-suffixed tmp name and have these modules call it.
   - Why: an atomic rename only protects against a half-written file. It does not protect against two writers both starting from the same old copy. "Correct by design" here means the file cannot be updated without holding the lock, so nobody has to remember anything (design.md, "Correct by design beats 'we covered every edge case'"). The claim folder is a good example: `mkdir` is already an atomic lock, which is why that part works.

2. **`finish` commits more than it owns.** `finish.py:127` runs `git add -A NOTES.md log` and then commits. `begin.py:155` stages `active.md`, and git's index is shared. Anything another worker has staged or half-written under `log/` goes into "finish: X" commits. It can also push a mid-write `workers.jsonl` into history. The 10-try retry on `index.lock` (`finish.py:49`) also hides real contention.
   - Fix: commit only what the command wrote, with explicit paths: `git commit -qm … -- NOTES.md log/workers.jsonl log/digest.md log/active.md`. Better still, skip the per-worker commit and let the coordinator commit `log/` in one batch.
   - Why: a command should change only what it says it changes (changing-live.md, "Move first, improve second" in spirit: one thing at a time). The history is also your trail, and a commit that mixes authors' changes is useless to `git blame`.

3. **The privacy check is a short deny-list, and it is the last gate before a public push.** `tools/pubcheck.sh` looks for one email string, the words `oauth` and `secret`, forbidden paths, and values from `secrets.env`. That is a sensible core, and the secrets-value scan is the strong part. Gaps:
   - It does not look for common token shapes such as `ghp_`, `sk-`, `AKIA`, or `Bearer …`. It also does not look for your home path `/Users/<name>` or for `principia.toml` values.
   - `WORDS_SKIP_PATH` exempts the whole of `work/corpus`, `work/library` and `work/lit-design`, which are the biggest and most agent-fed trees.
   - Fix: add one regex line for token shapes and one for `/Users/`, and add one test file in `tests/test_pubcheck.py` for each.
   - Why: for a gate you can't undo (a public push), add to the list every time something nearly slips through. Do this as a regression test per near-miss, as you already do elsewhere.

## Good, keep

- `.claims/<id>` via `mkdir` is a lock with no moving parts. `finish.release_claim` refuses to remove a claim held by another active worker (`finish.py:68-71`). That is correct-by-design thinking.
- `jobs.py`: the pid plus OS start time check (`is_live`) avoids killing a reused pid, and `stop` re-verifies the process group. `guard.py` carries the incident that made it (14 Dec) in its docstring, which is the trail the book wants.
- `begin` warns about repeat parts but does not block (show, then nudge, then block).
- `finish` never blocks on a failed side step (jobs stop, logrun) and prints what failed. Loud and non-fatal, which is right for bookkeeping.
- Docstrings with usage at the top of each module; the 24 tests I ran for begin/finish/jobs/pubcheck pass in 5 s.

## Smaller notes

- `logrun.add` rewrites the whole jsonl to dedupe by agent id. An append plus "latest row wins" on read (as `summary` already does) removes the rewrite, and most of finding 1 for that file.
- `finish.py` reads `workers.jsonl` back with `splitlines()[-1]` to print cost; with concurrent workers that can be someone else's row. Have `logrun.add` return the cost.
- `cost.py:106` picks "the first data row of active.md" as the worker, relying on `begin` inserting at the top. Fragile, but you have `PRINCIPIA_WORKER` as the escape.
- `pub.py` finds the export dir by globbing `/private/tmp/claude-*/…` and taking the newest. Wiped on reboot, per your memory note. Fine, since `--dir` and the env var come first.
- `aac.py` (365 lines) and `leanfiles.py` (385 lines) sit in "helpers" but are the two biggest; no action needed, just don't let them grow.
- No concurrency test exists for any of this (`tests/` has threads only in `test_litsrc.py` and `test_watchd.py`). One test per file, with two processes calling `add` and asserting both rows exist, would pin finding 1 for good.
- Big-company version: a small database or an append-only event log instead of rewriting files. Not needed at your size.

Book references: design.md ("Correct by design beats 'we covered every edge case'", "Mess is fine if it's contained"), changing-live.md ("Prefer changes you can undo"), review.md ("What must never happen here ... guaranteed by the code's structure, or by hope"). I did not quote the book directly.
