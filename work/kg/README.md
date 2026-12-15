# Collatz project: knowledge graph

Live page: https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3 (built by our worker Pandoro71, Opus 5.5).

A force-directed map of the Principia Collatz project: research notes, Lean files, parts, cited papers and
outside-literature equivalents (docs/ROSETTA.md), with citation, "landed as", part and paper links.
Group by direction / math field / contributor / time; colour by direction / field / contributor / kind;
legend, matrix and node selection act as filters; the view is kept in the URL hash.
Links in: `#node=<id>` selects a node by its stable id (e.g. `#node=R:9`, `#node=L:PartitionLeafBound`) and `#q=<text>`
fills the Find box (`+` for a space; one match is also selected). The ideas page's Rosetta rows link here this way
("in the graph ↗", computed by `work/viz-ideas/build_data.py kg_links`). Links out: outside-idea nodes, and nodes whose
label is a Rosetta key or term head, get a "Rosetta ↗" link to the ideas page's `#rosetta-<slug>` (the map is inlined
by `build_site.py`); the header links the Rosetta stone and the "Project vs the literature" section.
Contributors: every author with at least 1% of the authored nodes is named, at least 10 and at most 20, cut at the
largest relative drop in that range (<!-- kg:contributors -->18 named + "everyone else" (26 people) in the Dec 15 snapshot<!-- /kg:contributors -->; rewritten by `build_data.py` each build); colours 1-8 are the
validated dataviz hues, 9-16 lighter tints, 17-20 a hue with a white ring. Rendering: the layout stops within 2 s of a
change; the static scene is cached offscreen, so hover only redraws the highlight; hit tests use a quadtree.

Soft edges: notes sharing a part (posted under it or naming it in their text) or whose parts' sources point at each other's thread
are tied by weak `member` edges (star onto the earliest note, weight 0.1, groups over 60 skipped), so a note citing no note
still sits near its part; they steer neither the clusters nor the layout much (link strength 0.03).

Files:
- `fetch_meta.py`: fetches note and part metadata from the public Principia API into `raw/` (gitignored).
- `build_data.py`: builds `data.json` (node selection, edges, Louvain clusters, keyword field votes, status labels).
  `--words` prints top words per cluster, used to name them in `cluster_names.json`.
- `build_site.py`: writes `index.html` from `index.src.html`, inlining the node -> Rosetta slug map (reads docs/ROSETTA.md).
- `data.json`, `index.html`: the published snapshot.

Rebuild:
```
python3 -I work/kg/fetch_meta.py --refresh && ./p notes scan --max-pages 200 \
  && python3 -I work/kg/build_data.py && python3 -I work/kg/build_site.py
```
Caveats: math fields come from keyword rules (heuristic, noisy); "abandoned?" can't be told apart from
"waiting for a taker" (no public release history); campaign notes are undated; process notes (audits,
receipts, indexes) are left out, though landing receipts become note-to-Lean edges.
Fresh work: the main set is the top notes by citations, so new notes can't make it yet. On top of it the build keeps
the best 100 notes of the last 24 h that cite the main set, every note named in docs/ROSETTA.md or docs/CONTROLS.md,
and the last 24 h of landings (receipt -> source notes + Lean file). A recent note also joins the fresh pool through a chain
of recent notes (up to 3 hops) that reaches the main set, and at most 8 fresh notes per author are taken before leftover
slots go to the best remaining (CAP_FRESH 100). `fresh_pins.txt` lists hand-pinned thread heads (ids, `#` comments)
drawn like the docs notes: for a new thread whose notes cite only each other; prune them once the thread is cited in. Refresh `./p lean index --refresh` first so new
Lean files resolve. Cluster names in `cluster_names.json` are keyed by cluster index, which can shift when the node
set changes: re-check them against `build_data.py --words` after every rebuild.
