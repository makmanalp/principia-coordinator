# Farmhand: a Collatz literature index

The search page. Collatz comes from the Upper Sorbian hólc: boy, apprentice, farmhand.

A static page (no build step, no server) that searches the whole public snapshot of the unified index. SQLite compiled
to WebAssembly runs in a Worker and reads one database file over HTTP range requests.

| file | what |
|---|---|
| `index.html`, `app.js`, `style.css` | the page: search, record view (links, related), new this week |
| `worker.js` | the read-only HTTP-range VFS (page cache, read-ahead, parallel reads of result rows) and the SQL |
| `query.js` | query -> FTS5, identifier keys, class filter as rowid ranges (folds like `litkit/textfold.canon`) |
| `config.js` | `DB_URL`; `?db=<url>` overrides it. `bootstrap.json` is read from the database's folder |
| `vendor/sqlite-wasm/` | official [`@sqlite.org/sqlite-wasm`](https://www.npmjs.com/package/@sqlite.org/sqlite-wasm) 3.55.0-build1 (Apache-2.0; SQLite public domain) |

`sql.js-httpvfs` was not used: no release since 2022.

## Data

`./p lit index --export-web OUTDIR [--from-snapshot FILE]` (`principia/webindex.py`) writes `unified_public.sqlite`
(~108 MB, 8 KiB pages, VACUUMed, one FTS5 index) and `bootstrap.json` (~15 kB: classes, newest, top by PageRank, pages
to prefetch) from the public snapshot and nothing else. Same snapshot, same bytes. Triage labels are dropped.

## Try it locally

    ./p lit index --export-web /tmp/web
    python3 -I tools/range_server.py site --mount out=/tmp/web
    # open http://127.0.0.1:8765/?db=/out/unified_public.sqlite

(`python -m http.server` ignores Range headers and will not work.)

## Cost per visit (local server, 152k records)

First load: about 27 requests, 420 kB of database, plus sqlite-wasm (1.6 MB uncompressed, cached) and the page. Then:

| query | requests | bytes |
|---|---|---|
| Terras periodicity | 7 | 74 kB |
| Sidon | 21 | 213 kB |
| a Lean name / a DOI | 2-3 | 16-25 kB |
| Lagarias, "collatz conjecture" (thousands of matches) | ~30 | 1.2-1.4 MB |

The footer of the page shows the numbers for the last action.

## Upgrading sqlite-wasm

Copy `dist/sqlite3-bundler-friendly-*.mjs` (as `sqlite3.mjs`), `dist/sqlite3.wasm` and `LICENSE.md` from the npm
tarball (check its `dist.integrity`). The initialiser is exported as `t`; see the import in `worker.js`.
