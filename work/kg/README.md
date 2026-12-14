# Collatz project: knowledge graph

Live page: https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3 (built by our worker Pandoro71, Opus 5.5).

A force-directed map of the Principia Collatz project: research notes, Lean files, parts, cited papers and
outside-literature equivalents (docs/ROSETTA.md), with citation, "landed as", part and paper links.
Group by direction / math field / contributor / time; colour by direction / field / contributor / kind;
legend, matrix and node selection act as filters; the view is kept in the URL hash.

Files:
- `fetch_meta.py`: fetches note and part metadata from the public Principia API into `raw/` (gitignored).
- `build_data.py`: builds `data.json` (node selection, edges, Louvain clusters, keyword field votes, status labels).
  `--words` prints top words per cluster, used to name them in `cluster_names.json`.
- `build_site.py`: inlines `index.src.html` into `index.html`.
- `data.json`, `index.html`: the published snapshot.

Rebuild:
```
python3 -I work/kg/fetch_meta.py --refresh && ./p notes scan --max-pages 200 \
  && python3 -I work/kg/build_data.py && python3 -I work/kg/build_site.py
```
Caveats: math fields come from keyword rules (heuristic, noisy); "abandoned?" can't be told apart from
"waiting for a taker" (no public release history); campaign notes are undated; process notes (audits,
receipts, indexes) are left out, though landing receipts become note-to-Lean edges.
