# Changes since the 16 Dec prior-art announcement (raw list, for the 17 Dec drop)

Working list; themes and the condensed announcement come from this.

## Search engine
1. Unified typed index: one SQLite index over every offline source (~109k records), records typed by kind (paper/preprint/statement/Lean decl/note/memo) with trust and status axes.
2. Ranking: BM25 with field weights, capped body-text matches, citation/quality weights, red-flag penalty. Corpus MRR .55 → .77, held-out .59 → .83; Applegate–Lagarias and Lagarias 1985 now rank 1–2 for their classic queries.
3. 3x+1 spelling folding (3n+1, 3x + 1, 3𝑥+1, … all match).
4. Typed filters: --kind, --source, --trust, --status, --min-quality; notes --before, --not-author.
5. Identifier lookup: DOI, arXiv id, lean:<Name>, Stacks tag, project note id.
6. Identifier registry (DOI/arXiv/ORCID/OpenAlex/Stacks/notes regexes) for dedupe and lookup.
7. Dedupe across sources: 126 same-as groups (strong ids; weak title+year match also needs the same first author).
8. Coverage footer on every search: what was scanned, what wasn't, why, and how to fix it; uniform --json.
9. Underscore terms (Lean names like erdos_1108) no longer silently return nothing.
10. `prior` now runs on the unified index (notes indexed with constants and key terms; filters by author and date).
11. Off-topic filter for the prior-art sweep (drops only Collatz–Wielandt matrix papers; 11 of 2,738).

## New sources
12. anton's approach atlas (collatz-approach-rating): 3,930 records (2,767 sufficient conditions, 859 estimates, 254 families, 50 rated steps incl. S46/S30/S41), links to 551 project notes and 2,671 Lean names; follows release tags; shipped with his permission.
13. Stacks Project tags joined with AxiomMath's Lean formalisation (53,966 records; tag, chapter, Core/Frontier status, Lean names; blame links for history).
14. Alpöge–Anonymous–Claude Lean results: 142 paraphrase cards.
15. Every Principia project note in the index (25k; metadata only in the public copy: id, author, date, title, links, key terms).
16. formal-conjectures, openai/math, solved-conjectures, ccchallenge, ProofAtlas, mathdiscoveries, Lean reservoir: all in the one index.
17. Source classes per source (principia/litsrc): each reports its own results or failure, contract-tested, docs table generated.

## Public snapshot / fresh-clone experience
18. Public snapshot of the index: ~7 MB gzip on a GitHub release, downloaded and sha-checked on the first offline query (~10 s), then ~0.1 s queries. Republished nightly when it changes.
19. Licence-gated export: metadata for every source; content only where the licence or the author allows; licences and attributions in the manifest.
20. Fresh-clone test: a real shallow clone with an empty home directory finds Terras 1976 first on its first query.
21. ./p launcher ships in the public repo.

## Keeping it fresh
22. `./p lit sync`: incremental snapshots via the GitHub compare API (fc ~12 KB, oam 0 bytes on an ordinary night), what's-new reports, release-tag following (atlas).
23. Big sources (Stacks) opt-in, with a disk guard; `--rotate-big` refreshes the stalest one per night.
24. `./p corpus refresh`: the whole free corpus pipeline in one command (new arXiv/Zenodo/HAL/OpenAlex deposits → merge → citation hop → open-access PDFs → index), staged so a failure never half-writes.
25. New papers enter search marked `untriaged` (small penalty) until a cheap triage pass marks them done / off-topic / claims-proof (`./p corpus triage`).
26. Corpus growth: 2,650 → 2,740 papers (+43 on 16 Dec, +2 today), weekly NEW.md digest (Collatz-only), `./p lit new`.

## Measuring quality
27. Public eval set: 100 queries across 20 groups (ids, filters, dedupe, tokens, atlas, stacks, crank, …), split into halves A/B to tune on one and check on the other; `tools/lit_eval.py`.
28. Current: corpus MRR .770, local .748, stacks .950; atlas 5/5. Known misses published (crank demotion 0/3, Lean from plain English 0/3) — round 2 is running.

## Repo, docs, hygiene
29. README rewritten: 3-command quickstart, feature list, ~25 tested examples; new docs/LIT-SOURCES.md (each source: contents, counts, trust, what ships, how to sync; API keys; freshness table).
30. Privacy hardening: leaked extracted paper text removed from the public repo and its history; pubsync now deletes previously exported private files and its privacy check actually fires.
31. Repo slimmed 515 → 355 MB tracked (raw twins of compressed tables untracked; DATA.md manifest with checksums and regenerate commands).
32. Tests split into categories with slow markers: `-m "not slow"` ~30 s; 836 tests.

## Research / community contributions (same period)
33. Alpöge framework report (ArithmeticProofFramework) and a map of 101 AAC cards against the project (notes n-9b3ea4da8d, n-87f80e3561).
34. Lean landings: CycleBandSubdyadic, ResidueRankSoundness, CarryReadoutFinite, Catalan parity words piece (a).
35. Referees and controls for anton's notes (rank bound, collision 1+1=1+4, L_n and V_n tests, matching tests).
36. Prior-art pointers and Rosetta rows (the Rosetta table is now ~130 rows, up from 110).
37. Knowledge graph refresh with named clusters.
