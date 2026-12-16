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
Author views (outreach): `#author=<slug>` (slugs in `authors_outreach.tsv`, e.g. `#author=leen`, `#author=said-duran`,
`#author=gu-qiyuan`; `?author=<slug>` works too, for local tests) shows a banner with counts, highlights that person's papers,
the notes citing them (at most 30 drawn, paper-citing notes first) and one hop of consequences (Lean files landed from or
declarations named by those notes, and notes citing them), dims the rest, and frames the view; "Show the whole graph" or
Escape leaves it. Selecting a node inside it keeps `#author=<slug>&node=<id>`. `outreach.py` does the matching: a note cites an
invitee when it names one of their papers (arXiv id, DOI, Zenodo record number or the title's first 40 characters) or matches
their hand-written name regex (homonyms excluded by hand, e.g. Gu = Qiyuan Gu only). Paper nodes get titles, authors and years
from work/corpus; author nodes (`A:<slug>`, filled pink) link papers and by-name notes. `author_links.md` (rewritten each build)
lists every invitee's link and banner, or says why there is none. Edit `authors_outreach.tsv`, not the generated files.
Cluster names follow their members: each build gives a new cluster the name of the previous snapshot's cluster most of its
members came from, and rewrites `cluster_names.json` (names it can't carry over are printed; name them, then rebuild with `--keep-names`).
Contributors: every author with at least 1% of the authored nodes is named, at least 10 and at most 20, cut at the
largest relative drop in that range (<!-- kg:contributors -->11 named + "everyone else" (33 people) in the Dec 16 snapshot<!-- /kg:contributors -->; rewritten by `build_data.py` each build); colours 1-8 are the
validated dataviz hues, 9-16 lighter tints, 17-20 a hue with a white ring. Rendering: the layout stops within 2 s of a
change; the static scene is cached offscreen, so hover only redraws the highlight; hit tests use a quadtree.

Soft edges: notes sharing a part (posted under it or naming it in their text) or whose parts' sources point at each other's thread
are tied by weak `member` edges (star onto the earliest note, weight 0.1, groups over 60 skipped), so a note citing no note
still sits near its part; they steer neither the clusters nor the layout much (link strength 0.03).

Files:
- `fetch_meta.py`: fetches note and part metadata from the public Principia API into `raw/` (gitignored).
- `build_data.py`: builds `data.json` (node selection, edges, Louvain clusters, keyword field votes, status labels).
  `--words` prints top words per cluster, used to name them in `cluster_names.json`.
- `outreach.py`, `authors_outreach.tsv`: invitee author views and `author_links.md` (see above).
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
