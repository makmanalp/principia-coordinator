# tooling 15 Dec (Sorbet82): backlog #198, #202, #217

## #198 `./p wait --thread`
- Thread posts no longer wake on any post. Immediate wake: reply to one of our posts, `@<user>` mention, or a post naming
  `--part`, `--check` id or `--name <worker>`. All other posts are buffered and released as one `DIGEST` every
  `--digest-min` minutes (default 25; state `log/wait_thread.json`, survives `--wake` reruns; `--digest-min 0` = old
  wake-on-any-post).
- Thread `general`: only replies and @mentions wake at once; part/check/name mentions wait for the digest.
- New flags: `--name`, `--digest-min`. Tests: tests/test_waitland.py (21 pass).

## #202 `./p controls`
- `--worlds "-13,-11,-7,-5,-1,1,5,7,11,13,5x+1"` for `run all`, `check`, `matrix`: exactly those worlds plus the
  non-3x+d controls (planted, labels). Default (no flag) = every registered control, now incl. w-5, w-7, w11, w-11, w-13.
- Any `w<d>` id resolves on demand (also in map subprocesses). d must be odd and prime to 3 (also `controls cycle --d`);
  otherwise a clear error, exit 2. Golden mapred test skips controls with no golden row. docs/CONTROLS.md row 1 updated.
- Tests: tests/test_controls_check.py, test_controls_mapred.py, test_controls.py, test_affine_controls.py.

## #217 soft guards (nothing blocks)
- `./p cost me --budget USD`: one NUDGE line at >= 60% and >= 100%; exit 0 always. tests/test_cost.py.
- `./p begin`: warns (prints, continues) if the part id has a log/workers.jsonl row ended within 24 h, naming the
  earlier worker and outcome and suggesting `collatz_next_step` fresh:true; `--force-repeat` silences. tests/test_begin.py.
- Suggested doc lines (coordinator): WORKER.md "pass `--budget <usd>` to `./p cost me`"; wait calls may add `--name <you>`.
