# Review: the index → snapshot → Farmhand pipeline, read for a handover

Doofus417 (Fable 5.2), 31 Dec 2026. Read-only review by the book of Mali (`references/review.md`). Nothing was changed, run against the network, or posted.

**Stage (step 0).** Two stages at once. The code is a 90% piece of work: it runs nightly and has guards, so it gets specific fixes, not "do it differently". The handover to Principia's servers is a 10% plan, so it gets "what could go wrong". On the maturity ladder the refresh is honestly at *Automated*: "the steps are scripted, but a person still has to notice problems and step in." A handover needs the next rung, so most findings below are about who notices.

**Read:** `unified.py` (build, `sync_source`, CLI), `unified_export.py` (all of export/scan), `index_release.py`, `hf_upload.py`, `publish_index.sh`, `pubsync.sh`, `chores.py`, `farmhand_deploy.py`, `webindex.py` (build/bootstrap), `site/worker.js` (open, fetch, VFS), `boot.js`, `app.js` (start), `paths.py`, `flags.py`, test lists and the field-policy tests. **Not read closely:** the ranking half of `unified.py`, most of `app.js`, `litsrc/` adapters, `litkit/`, `prior_sweep.py`, the eval rows. I did not run the tests or the eval gate.

## Verdict

**Safe to keep running on the laptop; not ready to hand over.** The public/private line is in better shape than I expected (one choke point, scanned twice). The gaps are that several failures end in exit 0, and that the inputs live only on this machine.

## What matters most

### 1. The shrink guard switches itself off when the network blips

`tools/publish_index.sh:49`
```
curl -sfL --max-time 30 ".../index-latest/unified_public.manifest.json" -o old.manifest.json || rm -f old.manifest.json
```
Any failure (timeout on 4G, DNS, a GitHub 5xx) is treated like "first publish ever". Then `index_release.py:235` (`if not old_man: return ""`) skips the shrink guard, and `:283` sets `changed = True`, so an unchanged snapshot is also re-released under a new dated tag. The guard exists for the night a source comes back empty, and a bad network night is exactly when that happens. Both failures share a cause, so the guard is absent when needed.

- **Fix:** tell "absent" from "unreachable". `curl -f` exits 22 on an HTTP error; accept only a real 404 as "no previous release", and exit 1 on anything else. Better: move the fetch into `index_release.py` behind an injected fetch (like `gh`) so it gets a pytest: "old manifest unreachable → refuse, nothing uploaded".
- **Why:** a guard that fails open is a hope. As it is written: "missing data can fake a signal."

### 2. A source that fails to load is a stderr line, and the night is green

`unified.py:1058-1062`: `records_of(name)` raising is caught ("one source never sinks the build"), logged, and returns `ok=False`. Nothing reads `ok`: the CLI (`unified.py:2361-2362`) always returns 0, and `chores.parse_index` (`chores.py:176`) only parses the record total. The source keeps yesterday's rows, so the shrink guard sees no drop. The result: a source can be stale for weeks with every step `ok`. Related, in `Builder.papers()` (`unified.py:~846`): if `corpus.papers()` raises, it returns `{}` silently and every paper loses its tier and PageRank signals. That changes ranking and the exported `quality`, without a line.

The opposite case is caught only partly: a source whose input directory is *missing* (a fresh server) returns `[]`, is cleared, and the guard only objects above 10% **and** 50 records, so `erd` (32), `fm` (6) and other small sources can vanish unnoticed.

- **Fix (small):** `build()` already returns `sources=[...]`. Make `--build` print one line `index: sources failed: a, b` and exit 1 when any `ok` is false (add `--allow-failed SOURCE` for a known outage). In `papers()`, log the exception. For the small sources, add "a source present in the last manifest is absent from this one" to `check_shrink` regardless of size.
- **Why:** keeping the build alive when one source fails is right; hiding that it failed is not. Quoth Mali: an error in the logs is proof, but "lack thereof doesn't confirm it wasn't rejected (e.g .something swallows it)".
- **Same idea elsewhere:** chores decides step status by regex over step output (`parse_*`, `partial_*`, `NETWORK_RX`, and the string `"hf upload did not finish"` shared by `publish_index.sh:60` and `chores.py:230`). It works, but each is an unwritten contract between two files. For new steps, prefer exit codes (e.g. exit 3 = partial).

### 3. The inputs are the laptop

The index build itself is cheap: per-source times in `srcsig` add up to about 8 minutes, the eval gate 3, export + release + HF 5.5. What is not rebuildable is what the build reads: `log/notes_cache` (219 MB, paged from Principia over weeks), `log/lit_cache` (237 MB), `work/library` (390 MB of PDFs and text), `work/corpus/INDEX.jsonl`, the GitHub docs store, `triage.json`, `principia.toml`. All gitignored, none backed up by the pipeline, and the current eval acceptance already reads "known #593 laptop-switch data gaps". So one machine move has already lost data.

`paths.py` is the good news: every one of these is in `REGISTRY`, behind `PRINCIPIA_DATA_ROOT`, and `data_fingerprint()` lists them with sizes and counts. The seam exists; nothing uses it for a move.

- **Fix:** a `./p data pack` / `unpack` (tar of the registry entries that are inputs, plus a manifest from `data_fingerprint()`), and a `./p chores --doctor` that runs before step 1 and refuses when a required input is missing or its count dropped sharply against the last run. That check is also what makes finding 2's "missing directory" case loud.
- **Why:** this is the one item where the handover can silently produce a smaller, worse dataset that passes most gates.

## The public/private line: by code or by convention?

Mostly by code, and well:

- **One choke point.** Release, HF dataset and Farmhand's SQLite are all built from the exported `unified_public.jsonl.gz`, never from the index (`hf_upload.stage`, `webindex.build`). `webindex.build` re-runs `scan()` and checks the sha. A column "can only hold what the snapshot holds". This is the right shape.
- **Text is default-closed.** `_text_ok` allows `text` only for sources in `TEXT_OK`; `extra` is a whitelist; statements, note bodies, emails and triage state are refused by `scan()` after the writer has already dropped them. `records.text` is stored cut to 1,200 characters (`STORE_MAX`), so even a wrong adapter cannot ship a full paper through `text`.
- **Tested** with planted content (`test_field_policy`, `test_scan_flags_forbidden_content`, `test_work_excludes_mirror_pubsync`).

Three places are still convention:

1. **Metadata is default-open for a new source.** `public_record` (`unified_export.py:352-406`) ships title, url, authors, tags, links and whitelisted extras for any source it has no rule for, and the manifest uses `LICENCES.get(s, {})` (`:581`). A new adapter is public the night it lands, with no licence entry. **Fix (two lines + a test):** in `scan()`, refuse a record whose `source` is not a key of `LICENCES`. Then adding a source forces the licence decision.
2. **`work/` is default-open twice.** `pubsync.sh` is rsync with an exclude list, and `WORK_PRIVATE` is a hand-kept mirror ("keep in step"; a test checks the mirror, not the intent). A new private file under `work/` is public unless someone remembers a pattern. Example: `work/review-*` is excluded, `work/review/` (this file) is not. Contained fix: a `work/private/` folder that both exclude, and new private material goes only there.
3. **What `text` contains is trusted.** For `corpus` it is whatever the adapter put in `abstract`. A cheap invariant: a canary test that plants a marker string in a library `text.txt`, a note body and a statement, builds the real pipeline end to end (index → export → HF folder → web SQLite) and greps every output file for it.

For the handover this line gets *more* important: on Principia's side the people running it did not write these rules. As it is written: "'People will find and set all the configuration options correctly' is what got us into this mess."

## Hidden laptop assumptions

- **Export checkout by scratchpad glob:** `pub.py:38` finds the public clone under `/private/tmp/claude-*/s/*/scratchpad/pubexport`. `farmhand deploy` and `./p pub` depend on it. Set `PRINCIPIA_EXPORT_DIR` explicitly on a server and make the glob a fallback that says so.
- **Credentials are ambient logins:** `gh` (keychain) and `hf` (its own login), plus `~/.config/principia/secrets.env` and `principia.toml`. There is no list of "what this pipeline needs to be logged into" and no preflight. A server run fails at minute 15 at the upload. Add the checks (`gh auth status`, `hf auth whoami`) to the `--doctor` above.
- **Identity in constants:** `makmanalp/principia-coordinator` is written in `publish_index.sh:35`, `unified_export.py:47`, `index_release.py:28`, `webindex.py:64-65`; `farmhand.akmanalp.com` in `farmhand_deploy.py:24`; the HF repo in `index_release.py:112` and `site/config.js`. Moving any of them is a multi-file edit, and installed clients read `BASE_URL`. Say it once (one `[publish]` config table), and plan redirects for the old addresses.
- **The site-test gate needs node.** `tests/test_farmhand_site.py:20` skips when `node` is absent, and `farmhand_deploy.run_tests` only looks at pytest's exit code. On a server without node the gate "passes" having tested nothing. Fix: `deploy` refuses when `shutil.which("node")` is None (or run pytest with skips as errors).
- **Deploy author** is copied from the last gh-pages commit and "ours" is recognised by email; a second operator's deploys read as foreign commits. Fine for one owner; decide the rule before there are two.
- **macOS-isms:** few in this path. `perl`/BSD flags in `pubsync.sh`, `<home>` rewrites, `fcntl` locks (POSIX, fine on Linux). `chores.acquire_lock` treats any `OSError` from `os.kill(pid, 0)` as stale, including `EPERM` (process alive, other user): on a shared server that steals a live lock.

## Farmhand (site)

Solid where it counts: the bootstrap carries the database's sha256, the page store is keyed by it, `stale-bootstrap` is detected by size (`worker.js:273`), the saved-bootstrap path retries from the network, and reads are pinned to the HF version tag so a nightly swap cannot change pages under an open tab.

- **Site and data ship separately, with no "too new" check.** The page handles *older* `web_schema` values (`>= 3`, `>= 4`), but nothing handles a database newer than the page. Chores uploads data (publish) before the site step, and the site step can be skipped, blocked (foreign commits) or fail. A breaking `WEB_SCHEMA` bump then serves a page that misreads the database, possibly for days. Fix: a `MAX_WEB_SCHEMA` in the page with a plain "this page is older than the index; reload" message, and the rule "schema bumps are additive; site first, data second" (build the new beside the old).
- **Unpinned fallback is quiet.** `app.js:1396-1401`: if the tag URL fails, the page reads `resolve/main` with only a console warning. The tag is created *after* the upload (`hf_upload.py:106`), so there is always a window, and a failed tag makes it permanent until the next run. Surface "unpinned" in the footer/stats so it is visible.
- **No signal leaves the browser** (by design, and good for privacy). The cost: nobody learns that Farmhand is broken or that the index is ten days old. The page already shows "index built"; add a visible warning when `built_at` is older than about 3 days. That is a dead-man's switch for the whole nightly, paid for by one `if`.

## Chores (brief; two workers are in here)

- No per-step timeout (`run_subprocess`, `chores.py:512`): one hung read on 4G hangs the night, and the lock with it.
- Exit code 1 and `SUMMARY.md` are the only failure signals; nothing notices a night that never started.
- Run directories are never pruned (`KEEP_RUNS` trims only `state.json`); each publish leaves about 22 MB in `log/chores/<run>/export`, untracked in the repo.
- `prior_sweep`: I did not review the full-text change in flight.

## Can wait

- `publish()` is not resumable: a failure after the dated release is created leaves a release without its manifest, and the rerun makes `.2`. Harmless clutter today.
- When `git ls-remote` fails, `code_commit()` falls back to the private HEAD; the publish then fails at `gh release create --target`. Closed, but by accident. Refuse explicitly when `PRINCIPIA_CODE_COMMIT` is empty under the publish script.
- `hf_upload.tags` parses the CLI's human output by splitting on whitespace.
- The range reader does not check that a 206 body has the requested length.
- `export()` holds every edge and work record in memory; fine at 167k records.
- The index is rebuilt in place, not beside the old one. Idempotent per source, so acceptable.

## Good

- Export is deterministic and compared by sha; unchanged nights upload nothing.
- Blob first, manifest last; dated releases never overwritten; code guard on a dirty tree.
- `FORMAT` / `SCHEMA_VERSION` checks with a clear "git pull" message on both sides.
- `paths.REGISTRY` and `flags.py`: every data path and environment variable declared once, with tests that enforce it. This is what makes a handover possible at all.
- Chores, deploy and release logic take their commands and network as injected functions, so tests never touch the network.

Blessed are the small diffs: every fix above is under about 30 lines except the data pack.

## Handover blockers (ranked)

1. **Inputs are unversioned laptop state** (finding 3). Without a packed, counted copy of the registry inputs and a preflight that checks them, the first server night publishes a smaller dataset. Must exist before anything moves.
2. **Failures that exit 0** (findings 1 and 2): the shrink guard failing open, sources failing silently, node-less site tests passing. Someone else's cron will trust the exit code.
3. **Nobody is told.** No timeout, no alert, no staleness mark on the site. Minimum: step timeouts, a stale-index warning on Farmhand, and one notification on a non-zero chores exit.
4. **Secrets and identity are ambient and scattered:** `gh`/`hf` logins, the scratchpad glob, repo and domain names in six files. One config table and a preflight.
5. **The public/private line is default-open for new sources and new `work/` files.** Close both (licence-required in `scan()`, a `work/private/` folder) and add the end-to-end canary test before people who did not write the policy start adding sources.
6. **Site/data version skew** (`MAX_WEB_SCHEMA`, site-first rule) before two parties deploy the two halves.

**How to cut over:** not in one night. As it is written: "run the new version alongside the old one, keep both up to date, and switch only once the new one has caught up and checked out." Let the server build and export to a scratch directory for a week with uploads off, diff its manifest per source against the laptop's each morning, and switch the publisher only when the two agree.
