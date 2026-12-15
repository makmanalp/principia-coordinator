# CHANGES-5 (#231: fts freshness by content, locked atomic builds)

- principia/corpus_fts.py: `signature()` = sha256(index) + sha256(cards.jsonl) + hash of sorted (key, size, mtime_ns) of library text.txt;
  file hashes cached per process by (path, mtime_ns, size). Stored in fts meta key `sig`. `build_locked()`: flock on
  fts.sqlite.lock, build in fts.sqlite.tmp-<pid> (copy of the old db, so incremental chunking still works), os.replace;
  tmp removed on failure; skips if another process built a fresh one meanwhile.
- principia/corpus.py: `_fts()` autobuilds when the db is missing or signature differs (no more mtime test).
  Busy lock: autobuild with an old db waits ~2 s then uses it ("index rebuild in progress; using previous index");
  no db or explicit `--build-fts`/`--rebuild`: waits up to 120 s. `fts_status()`.
- principia/lit.py: `./p lit corpus --fts-status` (stored vs current parts, rebuild due or not).
- .gitignore: work/corpus/fts.sqlite* (lock, tmp). docs/LIT-SEARCH.md one-liner.
- tests/test_lit_corpus.py: signature change (index, cards, library) rebuilds, unchanged doesn't, lock held by another
  process -> old db used / waits when none, no tmp files left.
