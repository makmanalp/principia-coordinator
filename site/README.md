# Farmhand (the search page)

Static page: `index.html`, `app.js` (UI), `worker.js` + `engine.js` + `query.js` (search in a Web Worker over a range-read SQLite),
`style.css`. Data comes from the release asset the page's `config.js` names. Local checks: `./p farmhand build`, `./p farmhand search`,
tests `tests/test_farmhand_site.py` and `tests/test_webindex.py`.

## Warm start

A warm visit makes no network request before "Index ready". `boot.js` keeps the last `bootstrap.json` that opened in localStorage (one
entry per address) and opens that build at once; the network copy is fetched in the background, and a different build shows "A newer index
is available" in the footer. That copy is kept beside the known-good one as `next`, tried first on the next load and dropped if it fails;
a copy becomes known-good only after it has opened. `worker.js` starts the wasm engine when the worker is created and, on the pinned (tagged)
address, takes page 1 (the header) from the saved page store when it holds one; the store's key is the database's sha256, so no network
check is needed. On an unpinned address (HF `main`, `?db=`) page 1 is always fetched and must match the bootstrap (size, page size, the
header's `user_version` build tag) and the stored page 1, else "stale-bootstrap" and nothing is stored. A range answer is stored only when it
is exactly the bytes asked for (`net.js`); a failure at the CDN address is retried once from the address given. The page store evicts the
least recently used runs to make room for new ones. Stats for nerds say where the description and the header came from.

## Deploy

`./p pub` does NOT ship `site/`. Commit your change to `site/`, then:

    ./p farmhand deploy --dry-run     # file list and diffstat, nothing pushed
    ./p farmhand deploy               # tests, guards, commit, push, poll the live site

What it does: runs the two site test files, fetches `gh-pages` in the public export checkout (found like `./p pub` finds it:
`--dir`, `PRINCIPIA_EXPORT_DIR`, `[paths] export_dir`), makes a temporary worktree on `origin/gh-pages`, `rsync --checksum --delete`s `site/`
into it (keeping `CNAME`, `.nojekyll` and the pages `README.md`, which are not in `site/`; this file is not shipped either), commits with the
previous gh-pages commit's author and the private HEAD sha (trailer `Farmhand-deploy:`), pushes, then polls https://farmhand.akmanalp.com until a
changed file is served (up to 3 minutes; a stale answer is reported, not an error), and removes the worktree.

It refuses, with the reason on one line, when `site/` differs from HEAD (uncommitted or untracked files), when the site tests fail, or when
`origin/gh-pages` has commits we did not make since our last deploy (a change made on GitHub is never undone; look at them, then `--allow-foreign`
if overwriting is fine). `--skip-tests` exists for emergencies only.
