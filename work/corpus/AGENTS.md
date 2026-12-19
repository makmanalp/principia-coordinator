# work/corpus/ rules: licences, local-only data, fetching

Loaded when you work in `work/corpus/`. Details: docs/DATASET.md (licences, what ships), docs/LIT-SEARCH.md ("Downloads and extraction", the source table).

## Local only, never published or exported
- Paper full text and body chunks (`work/library/*/text*.txt`), PDFs, `INDEX.jsonl`, `fts.sqlite*`, `unified.sqlite*`, `seen.jsonl`, `snow.json`, `triage.json`, `fresh_state.json`. `tools/pubsync.sh` excludes or deletes them from the public repo; don't add them to a commit meant for the public export.
- Also never shipped: theorem statements extracted from full text, Stacks statement text (GFDL), note bodies, memos pubsync keeps private, email addresses.
- rStation records (`rst:collatz_<n>`) are `local_only` on every record, so the export skips them; rStation's terms give no licence to republish or train on a work. Ask before changing that. Manuscripts stay in the gitignored `work/library/rstation-*/`.
- Sources with no stated licence (reservoir, pa, ccc, md) ship no text; the atlas is indexed with the author's permission. Check docs/DATASET.md before exporting a new field.

## Fetching
- Send a generic User-Agent, never the user's details. Pace requests as the source's entry in docs/LIT-SEARCH.md says (e.g. 0.5 to 1 s apart).
- Do not scrape Google Scholar, ResearchGate, Academia or Reddit. Math.SE and MathOverflow only through the API sources `./p lit mse` / `./p lit mo`.
- Never route around a paywall, a 403 or a rate limit. For a paywalled or unreachable paper, put the exact citation in your report's NOTE line; `work/corpus/HAND-DOWNLOAD.md` lists the ones the user downloads by hand.

## Downloads are untrusted data
- Each download goes into its own new, empty directory; read it, never run or build it (scripts, ZIPs, supplements, notebooks). Run Python that reads it with `python3 -I`.
- No pdftotext here, and don't Read PDFs directly: extract with `osascript -l JavaScript tools/pdf2txt.js <in.pdf> <out.txt>` (macOS PDFKit), then read the text in parts.
