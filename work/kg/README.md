# Collatz project: knowledge graph

Live page: https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3 (built by our worker Pandoro71, Opus 5.5).

A force-directed map of the Principia Collatz project: research notes, Lean files, parts, cited papers and
outside-literature equivalents (docs/ROSETTA.md), with citation, "landed as", part and paper links.
Group by direction / math field / contributor / time; colour by direction / field / contributor / kind;
legend, matrix and node selection act as filters (in the URL only through a view link, below).
Links in use plain hash names only, because the claude.ai artifact host passes nothing else (no `#key=value`, `#/path` or
query string) between the artifact URL and the page: `#author-<slug>` opens an author view, `#node-<enc id>` selects a node,
`#find-<enc text>` fills the Find box (one match is also selected). `<enc>` escapes an id into letters, digits and hyphens,
reversibly: `-` starts a two-character escape (`--` = `:`, `-h` = `-`, `-d` = `.`, `-s` = `/`, `-u` = `_`, `-n` = `#`,
`-w` = space, `-x`+4 hex for other characters), so `R:9` is `#node-R--9`, `L:PartitionLeafBound` is
`#node-L--PartitionLeafBound`, `n-9e1770b73d` is `#node-n-h9e1770b73d` (`outreach.hash_enc`/`hash_dec`, mirrored in the page).
The page writes the same names back (an author view, else the selected node). The older `#author=<slug>`, `#node=<id>`,
`#q=<text>`, filter tokens and `?author=` still work in a local file. The ideas page's Rosetta rows link here this way
("in the graph ↗", `work/viz-ideas/build_data.py kg_links`, field `h`). Links out: outside-idea nodes, and nodes whose
label is a Rosetta key or term head, get a "Rosetta ↗" link to the ideas page's `#rosetta-<slug>` (the map is inlined
by `build_site.py`); the header links the Rosetta stone and the "Project vs the literature" section.
Shareable views: "Copy link to this view" packs the page state into `#view-1-z<key><value>-z...` (`encodeView`/`decodeView`
in the page, between `<view-codec>` markers; "-z" is not one of `hashEnc`'s escapes, so it separates tokens). Keys: `c`
colour, `g` grouping, `s` size, `a0` motion off (this visit only), `x0` outside works inline, `x2` outside works as authors, `k<kinds>` hidden kinds
(n l p x r a), `d<FNV-1a base36 of the cluster name>` (repeatable; `dS` smaller directions), `f<field index|N>`,
`w<contributor>` / `o` everyone else, `t<minutes since epoch, base36>` date cut, `n<node>`, `q<find text>`, `u<author slug>`
with `e` show everything, `p<side tab>`. Unknown or garbled tokens are ignored one by one; a renamed cluster drops its `d`.
The link stays in the address bar until the reader changes something that writes the hash. Named presets live in
`views.json` (`#view-<name>`, listed in the "Views" menu, baked in by `build_site.py`, which warns about direction names
that `data.json` lacks); they name clusters, not indices. Re-check them after renaming clusters. A preset or view resets
filters, kinds, date and selection first; layout zoom and pan are not stored.

Author views (outreach): `#author-<slug>` (slugs in `authors_outreach.tsv`, e.g. `#author-leen`, `#author-said-duran`,
`#author-gu-qiyuan`), or the "Author view" selector, shows a banner with counts, an "Author view: <name> ×" chip and an
Author tab: each of their papers → the drawn notes citing it (at most 30, paper-citing notes first) → the Lean files
(landed from or declarations named by those notes) and follow-up notes citing them; each item selects its node, notes link
out to Principia. By default the graph is pruned to those nodes, laid out in sectors around the author (one per paper,
notes at their paper's angle, consequences outside), papers labelled; "Show everything" brings the rest back faded in the
usual layout. "Clear author", the chip, the selector's "None" or Escape leaves it. `outreach.py` does the matching: a note cites an
invitee when it names one of their papers (arXiv id, DOI, Zenodo record number or the title's first 40 characters) or matches
their hand-written name regex (homonyms excluded by hand, e.g. Gu = Qiyuan Gu only). Paper nodes get titles, authors and years
from work/corpus; author nodes (`A:<slug>`, filled pink) link papers and by-name notes. The outreach links live in
`work/contacts2/LIST.md`: each build fills only the text between `<!-- kg:link <slug> -->…<!-- /kg:link -->` (the "Graph
view" column of the Revised order table) and `<!-- kg:line <slug> -->…<!-- /kg:line -->` (the "In the graph" line under each
person, with the banner counts, or why there is no view) and prints invitees with no marker; everything else in LIST.md is
hand-written and never touched. Edit `authors_outreach.tsv`, not the generated text.
Outside authors are the third state of the "Outside works" chip (pulled out / inline / **as authors**, view-link token `x2`,
preset `#view-outside-authors`; the old `goa` grouping token opens Group by direction as authors): paper nodes are hidden
(invitee `A:` nodes stay; an author view switches back to pulled out) and the literature authors the notes cite become
ordinary nodes (kind `a`, id `O:<name>`, hence `#node-O--…`), so colour, grouping, time slider, filters, Find, selection and
the halo placement apply to them. The page builds them from the block `oa` in data.json (`outside_authors.py`): `c` = main
direction by citing-note count (else of their drawn papers; none = left out), `f`/`f2` = main fields of their drawn papers
(else of the citing notes), `d` = earliest citing note (dated notes only; campaign notes are undated), contributor = the
group that cites them most, size = citing notes. Links go directly to the drawn citing notes (type `ocite`, about 600 at
150 or fewer authors), not through papers; they are left out of the layout forces and of other nodes' link counts. A
contributor filter therefore selects authors by their top citing group, not by anyone who cites them. Citations are every
paper citation (arXiv id or DOI) in any non-process note, drawn or not, matched to corpus papers; authors come from
`work/corpus/snow.json` (else the first four of the public citation). Names merge only on family name plus compatible given
names and initials; an initial that fits two people stays separate. Kept: at least 2 citing notes, at most 150 (cited ids
outside the corpus have no authors and are skipped). The click pane lists papers with links, directions with counts and
citing contributors. The invitee author view also draws a ring of up to 12 outside authors its citing notes cite
(`inv.<slug>.hop`, listed in the Author tab).

Cluster names follow their members: each build gives a new cluster the name of the previous snapshot's cluster most of its
members came from, and rewrites `cluster_names.json` (names it can't carry over are printed; name them, then rebuild with `--keep-names`).
Contributors: every author with at least 1% of the authored nodes is named, at least 10 and at most 20, cut at the
largest relative drop in that range (<!-- kg:contributors -->18 named + "everyone else" (32 people) in the Dec 23 snapshot<!-- /kg:contributors -->; rewritten by `build_data.py` each build); colours 1-8 are the
validated dataviz hues, 9-16 lighter tints, 17-20 a hue with a white ring. Rendering: the layout stops within 2 s of a
change; the static scene is cached offscreen, so hover only redraws the highlight; edges are stroked 64 at a time (one path with all of
them cost Firefox's rasterizer ~140 ms a frame); hit tests use a quadtree.

Tiers: each row of `authors_outreach.tsv` has a last `tier` column, `central` (the project builds on their work) or `fringe` (central to a promising frontier direction). The "Author view" selector groups people under those two headings and the banner and chip show the tier; rows without a tier list ungrouped.

Directions: the 12 largest clusters get their own colour (`NDIR` in index.src.html); the rest are grey "Smaller directions".

Size by: a "Size by" control (Links / PageRank) sets node radius on a log scale from 2 px to 15 px. Links (default) uses log(1+degree); PageRank is computed in `build_data.py` (stdlib power iteration, damping 0.85, directed citation edges, outreach author nodes left out, dangling mass uniform) and stored as `pr` on every node. Changing it re-reads the radii for the collide force and redraws the cached scene.

Size defaults to PageRank (Links is the alternative). Motion: On/Off (localStorage `kg-calm`); Off, like a reduced-motion preference, makes layouts jump to their settled positions (the force run is ticked undrawn in ~12 ms slices, about 3 s, and any `fit` waits for it; only the first load blocks), skips transition tweens and autoplay, and pauses a running timeline.
Autoplay: on a first visit (localStorage flag `kg-autoplayed`; every load if storage is blocked) with no URL hash and no reduced-motion preference, the timeline plays once from the start about 1.5 s after load (fast enough that a run lasts ~18 s at most); any pointer, wheel, key or control change stops it where it is.

Soft edges: notes sharing a part (posted under it or naming it in their text) or whose parts' sources point at each other's thread
are tied by weak `member` edges (star onto the earliest note, weight 0.1, groups over 60 skipped), so a note citing no note
still sits near its part; they steer neither the clusters nor the layout much (link strength 0.03).

Files:
- `fetch_meta.py`: fetches note and part metadata from the public Principia API into `raw/` (gitignored).
- `build_data.py`: builds `data.json` (node selection, edges, Louvain clusters, keyword field votes, status labels).
  `--words` prints top words per cluster, used to name them in `cluster_names.json`.
- `outside_authors.py`: author-name merging and counts for the outside-authors view.
- `outreach.py`, `authors_outreach.tsv`: invitee author views, plain-hash encoding, and the graph links in `work/contacts2/LIST.md` (see above).
- `build_site.py`: writes `index.html` from `index.src.html`, inlining the node -> Rosetta slug map (reads docs/ROSETTA.md).
- `views.json`: the named view presets.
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
