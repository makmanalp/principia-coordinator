# Farmhand: a Collatz literature index

The search page. Collatz is said to come from the Upper Sorbian hólc: boy, apprentice, farmhand.

A static page (no build step, no server) that searches the whole public snapshot of the unified index. SQLite compiled
to WebAssembly runs in a Worker and reads one database file over HTTP range requests.

| file | what |
|---|---|
| `index.html`, `app.js`, `style.css` | the page: search with per-category counts and highlighted snippets, record view (source link, all fields, links and related with reasons), Almanac, About, advanced SQL mode. All state is in the query string |
| `md.js` | markdown + math rendering into DOM nodes (no innerHTML); loads `vendor/katex/` only when a page shows math |
| `worker.js` | the read-only HTTP-range VFS (page cache, read-ahead, parallel reads of result rows) and the SQL |
| `query.js` | the query language -> FTS5 (user text only inside quoted strings), filters, identifier keys, class filter as rowid ranges (folds like `litkit/textfold.canon`), URL state |
| `llms.txt` | for agents: data URLs, schema, search syntax, URL parameters, tested example SQL. Keep it in step with `webindex.py` (`WEB_SCHEMA`) |
| `config.js` | `DB_URL` (`?db=<url>` overrides it; `bootstrap.json` is read from the database's folder) and `RECORD_URL_STYLE` |
| `search/`, `record/`, `almanac/`, `about/` | each page's `index.html`: a copy of `index.html` with `<base href="../">`, written by `python3 -I tools/farmhand_pages.py` (rerun after editing `index.html`; a test fails on a stale copy) |
| `vendor/sqlite-wasm/` | official [`@sqlite.org/sqlite-wasm`](https://www.npmjs.com/package/@sqlite.org/sqlite-wasm) 3.55.0-build1 (Apache-2.0; SQLite public domain) |
| `vendor/katex/` | [KaTeX](https://www.npmjs.com/package/katex) 0.19.1 (MIT): `katex.min.js`, `katex.min.css`, woff2 fonts (tarball integrity checked against the registry) |

The CSP allows inline style attributes only (`style-src-attr`), which KaTeX needs; no inline scripts or stylesheets.

`sql.js-httpvfs` was not used: no release since 2022.

## URLs

Pages are real paths (`/`, `/search/`, `/record/`, `/almanac/`, `/about/`), so a static host with no rewrites (GitHub
Pages) answers each with HTTP 200; state is in the query string (`/search/?q=…&in=papers,notes`, `/record/?id=<cid>`,
`/almanac/?show=…`), the hash only marks a place in a page. Navigation is `history.pushState`, links are relative to
the site root (the `<base>`), so a mirror under a subpath works. Record links are written `record/?id=<cid>`; set
`RECORD_URL_STYLE = "path"` for `record/<cid>` once the host rewrites `record/*` to `record/index.html` (both forms are
always read). Old links (`/?q=…`, `#r=…`) are rewritten in the browser. The full list is in `llms.txt`.

## Data

`./p lit index --export-web OUTDIR [--from-snapshot FILE]` (`principia/webindex.py`) writes `unified_public.sqlite`
(~110-170 MB, 8 KiB pages, VACUUMed, one FTS5 index) and `bootstrap.json` (~22 kB: classes, newest, top by PageRank, build
metadata, the Almanac's most-cited notes of the week, the id-to-URL table, pages to prefetch) from the public snapshot and
nothing else. Same snapshot, same bytes. Triage labels are dropped.
Derived at build time: a link for every record that has none (note on Principia, Stacks Lean file on GitHub, repo path,
DOI/arXiv/OpenAlex), corpus titles split into authors / title / venue, the reason and weight of each related record, and for
the Almanac the listing day (`adate`; corpus papers carry only a year, so theirs is the day they entered the index) and
the relevance floor (`almanac_ok`; "Show everything" is `?all=1`).

## Try it locally

    ./p lit index --export-web /tmp/web
    python3 -I tools/range_server.py site --mount out=/tmp/web
    # open http://127.0.0.1:8765/?db=/out/unified_public.sqlite (or /search/?q=terras&db=...)

(`python -m http.server` ignores Range headers and will not work.)

## Screenshot it headlessly

`./p browser shot --wait-ms` shows "Searching…" for ever here. That is the tool, not the page: `--wait-ms` is Chrome's
virtual time, which does not wait for the Worker's range requests. Wait for `body[data-done]` in real time instead,
with the same headless shell (from the repo root; outside the macOS sandbox):

    uv run --no-project --with playwright python - "$(./p browser path)" shot.png <<'EOF'
    import sys
    from playwright.sync_api import sync_playwright
    with sync_playwright() as p:
        g = p.chromium.launch(executable_path=sys.argv[1]).new_page()
        g.goto("http://farmhand.akmanalp.com/search/?q=Terras%20stopping%20time")
        g.wait_for_selector("body[data-done]", timeout=60000)
        g.screenshot(path=sys.argv[2])
    EOF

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
