# Visualization ideas for the exported dataset (running list)

Started 19 Dec 2026 at the user's request. Add ideas here, never delete; mark ones that get built (`built: <path>`) or dropped (`dropped: <why>`).
Data: the public snapshot (docs/DATASET.md; fields id, cid, ids, source, kind, subkind, date, authors, trust, quality, signals, tags,
links, parent, status), the corpus citation graph (work/corpus/graph.tsv, PageRank), project notes metadata, the Lean ledger, git history.

Availability key: **have** = in the snapshot today; **derive** = computable from data we hold (often git history or note text);
**missing** = needs new collection.

## Time: when did things appear

1. **Three clocks per item.** For each paper or result: published (record `date`), first seen by us (git history of
   work/corpus/papers.tsv / snow.json: first commit containing the id; triage.json `first_seen` since 17 Dec), first referenced in a
   project note (earliest note citing its id, via the xref table). A strip plot per item, or a scatter of published vs first-referenced.
   Shows lag: classic papers rediscovered late, new preprints picked up within a day. *derive*
2. **Rediscovery timeline.** Ideas the project reinvented before finding the paper: note date of the idea vs date we first cited the
   prior art (prior sweep hits, "known as" rows in docs/ROSETTA.md). *derive*
3. **Arrival stream.** New records per day by source (arXiv, Zenodo, HAL, OpenAlex, Crossref…) as a stacked area, with the nightly
   refresh's per-source counts; anomalies show sources going quiet or bursting. *derive* (log/corpus_refresh/*.json)
4. **Corpus growth vs project growth.** Records, notes and Lean landings over time on one axis set; does literature discovery lead or
   follow project activity? *derive*
5. **Publication history of the problem.** Papers per year 1937–2026 split by kind (refereed, preprint, claimed proof, AI-produced,
   formal), log scale; the 2019 Tao bump and the 2025–26 AI/Zenodo surge. *have*
6. **Half-life of attention.** For each paper, how long it keeps being cited in project notes after first reference (citation decay
   curves, by source type). *derive*

## Communities and source types

7. **Who vouches.** Treemap or sunburst: source → trust tier → kind, sized by record count, coloured by median quality. *have*
8. **Community islands.** The citation/coauthor graph coloured by community (refereed number theory, dynamical systems, amateur
   Zenodo, AI-produced, formal/Lean, project notes). Which communities cite each other at all? A chord diagram of cross-community
   citations. *have* (graph) + *derive* (community labels)
9. **The claimed-proof ecosystem.** Claimed proofs over time, by venue (Zenodo, viXra, journals with weak review), with retractions
   and our crank flags; do they cite each other or the mainstream? *have* (flags) + *derive*
10. **AI-produced mathematics wave.** AI-produced records (ProofAtlas, AI-labelled preprints, AI-assisted Zenodo) over time; overlap
    with formal verification (machine-checked vs not). *have*
11. **Languages.** Records by language over time (English, Spanish, Japanese, Chinese…), and translation twins linked. *derive*
    (language detection; twin links from #359)
12. **Formal vs informal coverage.** Per topic or per classic result: has paper / has Lean / has both, with coverage labels
    (direct / partial / corrected / refuted / open) from result cards. *have* for cards, *derive* for topics

## Entities and the graph

13. **Concept timelines.** For a concept (2-adic conjugacy, stopping time, cycles bound, density, Terras parity vectors…): every
    record mentioning it over time, by community; when a concept crosses from one community into another. *derive* (concept layer,
    #291 phase 2)
14. **Constant genealogy.** The history of a numeric bound (x^0.3 → 0.43 → 0.65 → 0.84 → 0.8892 …, cycle-length lower bounds 17 →
    68 → 91 → 170…) as a step chart with the papers and Lean landings marking each improvement. *derive* (numeric extraction from
    statements)
15. **PageRank over time.** How the most central papers change as the graph grows (bump chart of top-20 by month). *derive*
16. **Project ↔ literature bridge.** Bipartite view: project notes on one side, papers on the other, edges = citations; which papers
    the project leans on (#196) and which notes have no prior art at all. *derive*
17. **Author career lines.** Authors as horizontal lines across years with their records as dots, coloured by kind; spot
    long-running amateurs, one-off claimants, mainstream researchers who touched the problem once. *have*
18. **Lean provenance.** For a landed theorem: the paper it formalizes, the notes that led there, the people involved, as a timeline
    (overlaps #236). *derive*

## Search and quality views (internal, but publishable)

19. **Where search fails.** Eval rows on a map of the corpus (embedding or graph layout), marking never-returned answers; clusters of
    failure show what the index can't see. *derive* (#353 output)
20. **Duplicates and twins.** Strong-id groups and title twins as small multiples; how many records collapse into one work. *have*
21. **Licence map.** What we can and can't redistribute, by source and over time (the "content shipped" column). *have*

## Open questions for a design/research pass

- Which of these are novel versus standard bibliometrics (science-of-science timelines, citation lag, community detection)? What
  tools and prior work exist (e.g. VOSviewer, CiteSpace, Connected Papers, OpenAlex-based dashboards)?
- Interactive (a web page over the snapshot / SQLite) or static figures for a paper/blog post?
- What would a mathematician on the project actually use weekly, versus what is interesting once?

## Deep research round 1 (19 Dec)

The full reports are saved in `docs/ideas/dataset-viz-research/`:
- `01-literature-map.md`: the dataset read as a graph, plus the fields and methods that apply (science of science, main path, CD index, alluvial maps, Mathlib/AFP network studies).
- `02-four-novel-views.md`: prior art and design for ideas 1, 2, 14 and 18, with the verified bound histories.
- `03-gaps-from-chat.md`: what the reports missed.

Their 2026 claims (AI bounds, disruption-index critiques, the Mathlib network paper) are preprints or vendor posts; treat them as provisional.

### The dataset's real numbers (local index, 19 Dec; the reports couldn't read these)

- **121k records** locally, 113k public. Corpus has 10.9k records but only 2.8k dated papers, heavily recent: 1970s 8, 1980s 16, 1990s 52, 2000s 100, 2010s 208, 2020s 2,404.
- **Notes cover 18 days** (1–18 Dec 2026, about 30k notes; 21 on day one, then 2.5–4k a day). Any "monthly" analysis of notes is really daily.
- **The corpus citation graph is not in the index or the snapshot.** `work/corpus/graph.tsv` has 4,216 `cites` edges. `quality` and PageRank are computed from it, but the unified `links` table has no corpus `refs` at all. DATASET.md implies otherwise. *Cleanup before HF.*
- **The note→note graph exists but doesn't join.** Notes link to `principia:n-…` while note records have cid `principia:note:n-…`. With the prefix fixed, 65.6k note→note edges resolve (22k citing notes, 18.7k cited, 8 self-links). Another 25k links go to Lean ledger entries (`principia:lean-…`) and 1.2k to parts (`principia:m-…`), neither of which is in the index. Only 35 note→paper links resolve. *Cleanup before HF.*
- **Hub skew:** one note (n-9e1770b73d, the height-1 whole-case relations) gets 4,388 links; the next gets 300.
- **No author lists on corpus records.** 2,337 of them have OpenAlex ids, so authors can be filled from OpenAlex. Ideas 8 and 17 are therefore "derive", not "have".
- **Typed edges that do resolve:** stacks formalized_by/formalizes 34k each, corpus part_of 8.8k, atlas refs 2.8k and member_of 2.5k, aac bridges 16.

### Corrections to the list above

- **#8 (coauthor islands) and #17 (author career lines):** need OpenAlex author data first.
- **#15 (PageRank over time):** monthly PageRank by snapshot date tracks our collecting, not the field. Compute it by publication year instead: the graph as of year Y uses only papers published by Y.
- **#14 (constant genealogy):** drop the "x^0.3" and "Sinai" steps. The verified density lineage is Crandall 1978 (γ>0) → Krasikov 1989 0.43 → Wirsching 1993 0.48 → Applegate–Lagarias 1995 0.65 and 0.81 → Krasikov–Lagarias 2003 0.84. Then come the 2026 AI-produced claims, plotted as claims (msharpe248 0.8676; Mazur/ProofAtlas x^0.90; a positive-density claim). Our "0.8892" needs a source. Cycle bounds: Simons–de Weger 2005 m≤68, later 75; Hercher 2023 m≤91. Check the 17 and 68 values against the papers. Verification: Barina 2^68 (2020-05-07), 2^69 (2021-12-10), 2^70 (2023-07-09), 2^71 (2025-01-15).

### New ideas from the research

22. **Main path of Collatz research.** The highest-traffic chain through the citation DAG (key-route search path count), drawn on a vertical time axis and checked against Lagarias's annotated bibliographies. *Needs the citation graph shipped.*
23. **Disruption (CD index) per paper,** with care: report papers with few references separately (crank preprints often have none), and use a fixed 5-year window. Descriptive, not a verdict.
24. **Topic drift as an alluvial diagram.** Note communities per slice (Infomap on note links plus key-term co-occurrence), with splits and merges over time. At 18 days, slice by day or by every 2k notes.
25. **Note reuse.** The share of notes ever linked by a later note, time to first reuse, and preferential attachment (do hubs keep winning?).
26. **Status transition flows.** Claimed → lean-claimed → lean-checked, open → proved; regressions shown as red back-flows (the Lakatos layer). *Needs nightly status history: start archiving per-record status/trust now.*
27. **Bound dependency panel.** Cycle bounds as a function of the verification limit (Hercher's bounds rise with each Barina step).
28. **Staleness monitor.** Flag notes and records that cite a superseded value, such as an old verification limit.
29. **Frontier distance for the atlas.** For each sufficient condition, how far the current best estimate is from what the condition needs.
30. **AI-claim audit ledger.** Grades on AI-produced records: already known / retrieval / independent rediscovery / novel / refuted, with transitions over time. This reuses the categories Aletheia and whataifound use, and fits our coverage labels (#356).

### Verdict: interesting, easy, hard

- **Easy now** (index only): #7 who vouches, #5 publication history, #9 claimed proofs over time, #10 AI wave, #20 twins, #21 licence map, the source×source link matrix, and #25 note reuse once the prefix fix is in.
- **Easy after the two cleanups** (ship graph.tsv as `refs`; fix the note-link prefix): #22 main path, #16 project↔literature bridge (weak, only 35 resolved note→paper links; arXiv/DOI matching would raise it), #24 alluvial, the CD index (#23).
- **Most interesting / novel:** #2 rediscovery timeline (no precedent found; our "known as" rows plus dates are the data), #14 constant genealogy with trust tiers, dependency edges and formalization whiskers, and #26 status flows.
- **Hard:** #14 needs numeric bound fields on atlas estimates, curated by hand at first. #26 needs a status history we don't keep yet. #1 three clocks needs per-record first-seen dates from git, with backfill correction (start the clock at the later of publication and first-seen). #8 and #17 need OpenAlex author enrichment. Embedding maps and link prediction are later work.

### Side notes (user, 19 Dec)

- **Ranking across sources of very different sizes.** `lit local` already ranks one mixed list: 30k notes, 54k Stacks records and 2.8k papers. The crowding fixed tonight (template notes ×0.4, at most 2 ProofAtlas near-duplicates in the top 10) is a narrow case of the general problem. Principled options for later: normalize scores per source (z-score or rank-percentile within each source before merging), or interleave sources by quota (reciprocal-rank fusion per source), with the eval deciding.
- **Heavy-tailed link counts.** Note in-degree looks power-law (one note has 4,388 links, the next 300). Use log(1+degree), or PageRank damped by the source's size, as a feature or a visual size, never raw counts; plot degree distributions on log-log axes. The single 4,388-link hub (an "all 19 cases" relations note that many queue tasks cite) would otherwise swamp any centrality.

- **Multiples and frontier fringes** (user 19 Dec). Results reached independently more than once (Merton's "multiples": a project note and a later paper, or two papers, with no citation, author or thread between them) drawn as pairs on a timeline, coloured by community (project / arXiv / Zenodo / MO). Alongside: the fringe of the frontier, i.e. what's being worked on right now inside the project vs just outside it (recent papers and preprints on the same concepts), so you can see where both sides are pushing on the same edge and where only one is. Data: confirmed pairs from `./p prior rediscovery` (#379), concepts/works ids (#291), record dates and the nightly status history.
