# What the book of Mali says about this repo (18 Dec 2026)

Six component reviews (Sonnet183-188) in this folder; coordinator synthesis below. Top claims spot-checked in code: finish.py:132, logrun.py:79-83, prior_sweep.py:309, lit.py:3683, unified.py:1788.

## Four patterns that recur across components
1. Experiments are never retired: ~24 PRINCIPIA_* tuning switches, the old search engines still wired in, the same notes/papers indexed three times (~1.1 GB SQLite), the litsrc move half done (source list in 4 places). Fix: one at a time, keep the winner as a constant with its eval number, delete the loser, compare evals before/after.
2. Failures go quiet: watcher "alive" = pid only; hold-expiry check swallows errors; engine silently falls back to old; C-vs-Python tests skip silently without cc; HTTP errors drop the server body. Fix: health file with last successful poll + urgent "stale" event; errors carry the bad value; skips are reported.
3. Shared files with no lock: workers.jsonl, active.md, claims.json, backlog.json are read-modify-write with a shared tmp name; finish commits all of log/. Fix: one locked(path) flock helper in paths.py (pattern exists in corpus_fts.py), pid-suffixed tmp, commit explicit paths.
4. Rules written but not enforced: "no eval row may drop" and the merge gate have no check; docs numbers drifted (not-slow suite 61 s, docs say 30 s); the test command table is in 4 files. Fix: eval baseline + --check in one pre-commit hook; numbers live in tests/README.md only.

## Worth keeping
Verifier separate from producer (affine), honest manifests, typed results instead of exceptions, atomic cache writes, shared host pacing, held-out evals, srcsig incremental builds, every checked join lands on an index.

## Order (biggest problem for smallest effort)
1. locked() helper + explicit commit paths (#340)
2. Watcher health + loud errors (#341)
3. Retire old engines and switches one at a time, eval-gated; frees disk (#342)
4. Eval baseline + pre-commit check (#343)
Later, as touched: split lit.py along litsrc; affine compile helper + needs_cc marker; prior_sweep state save every 25 notes, trim by date.
