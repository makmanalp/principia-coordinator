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
