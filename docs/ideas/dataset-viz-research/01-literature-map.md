# Analyzing and Visualizing the Principia Collatz "Unified Index": Dataset Guide and Literature Map

The Principia unified index is not one clean network. It is a heterogeneous, typed, partly temporal knowledge graph of 113,129 records about the Collatz (3x+1) problem, drawn from 13 sources. Two layers can carry real network analysis right away: a 2,790-paper citation graph (the `corpus` source) and a 29,428-note project-notes layer with dates, authors and links.\[1\] So the most useful methods come from three places: citation-network scientometrics (the CD/disruption index, main path analysis, burst detection, sleeping beauties), temporal community mapping (alluvial diagrams), and newer work on dependency graphs of formal mathematics (Mathlib/AFP network studies, Lean blueprints). Start with a citation historiograph plus main path of the corpus, then a growth and reuse analysis of the notes layer. Leave the fancier novelty and embedding metrics for later.

## TL;DR

- **What the data is:** a public nightly snapshot (`unified_public.jsonl.gz`, about 10 MB, 113,129 records on 18 Dec 2026) that merges Collatz papers (with a citation graph), Stacks Project tags and Lean declarations, DeepMind formal-conjectures declarations, an "approach atlas" of rated steps, and Principia's own project notes and memos. Every record has `kind`, `subkind`, `trust`, `status`, `date`, `quality`, typed `links` (`same_as`, `formalized_by`/`formalizes`, `part_of`, `member_of`, `refs`, `bridges`, `mentions`) and a `parent` record it can fold into. It is a directed, multi-typed (multilayer) graph with node attributes and partial timestamps, not a single DAG.
- **What the fields are called:** *science of science* / *scientometrics* (citation metrics and disruption), *history and philosophy of mathematics* (Kuhn, Lakatos and the Crowe–Dauben "revolutions in mathematics" debate), *economics of innovation* (recombination and novelty), *science mapping* (VOSviewer, CiteSpace, CitNetExplorer, alluvial maps), and *mathematical knowledge management* / formal-library network analysis (Mathlib and AFP dependency graphs, Lean blueprints).
- **What to do first:** (1) build the corpus citation DAG and draw it as a CitNetExplorer-style timeline with a main path overlay, colored by `trust` and red flags; (2) compute in- and out-degree, PageRank, CD index and depth on that DAG; (3) for the notes layer, track monthly growth, link reuse (preferential attachment and aging) and Infomap communities over time as an alluvial diagram; (4) map cross-layer "knowledge transfer" (paper→Lean `formalized_by`, `bridges`, `mentions`) as Sankey and matrix views. Use Python (networkx/igraph, infomap, Funk's `cdindex`), DuckDB/SQLite, Graphviz/ELK for layered layouts, and Gephi or VOSviewer for exploration.

## Key Findings

1. **The dataset is a multilayer provenance graph, not a theorem dependency DAG.** Unlike Mathlib-style dependency graphs, the snapshot (as documented) does not ship lemma→lemma proof dependencies. Its edges are citation (`refs`), identity (`same_as`), formalization (`formalized_by`/`formalizes`), containment (`part_of`, `member_of`, plus the `parent` field), and looser semantic ties (`bridges`, `mentions`).\[1\] Methods built for proof DAGs (depth, foundationality, transitive reduction) apply cleanly only to the citation layer and to any proof-dependency subgraph you extract yourself, for example from Lean sources.
2. **The citation layer is small (2,790 papers) but rich in labels.** Each paper carries a tier, PageRank, cited-by-others counts, trust (refereed vs preprint) and red flags such as `claims_full_proof`.\[1\] That size suits exhaustive, per-node analyses such as the CD index, main path, and historiographs. Corpus-wide statistical claims will be noisy, though.
3. **The notes layer is where "knowledge accretion" can actually be watched.** About 30k dated, authored, linked project notes amount to a live record of a collaborative research program. Growth curves, reuse and aging, consolidation vs destabilization (a CD index over note links), and community evolution (alluvial diagrams) all fit it directly.
4. **Disruption metrics are useful but contested.** The CD index of Funk & Owen-Smith (made famous by Park, Leahey & Funk 2023 in *Nature*) is under active methodological attack. Holst, Algaba, Tori, Wenmackers & Ginis's 2026 Nature *Matters Arising*, "Dataset artefacts can partially drive the measured decline in disruption" (Nature 656, E7–E13), is summarized in a VUB press release as finding that "in the study's largest dataset, the artefacts account for 93% of the reported decline between 1945 and 2010." A 2026 Gingras preprint argues the index "does not measure scientific innovation". Treat CD values as descriptive structural signals, not verdicts on innovativeness.
5. **There is now direct precedent for network analysis of formal math libraries.** Li, Peng, Severini & Shafto (2026) analyzed Mathlib as a multilayer network (308,129 declarations, 8.4 million edges, 7,563 modules). They found that centrality mostly picks out language infrastructure rather than mathematical importance.\[2\] That is a key warning for any "load-bearing lemma" metric you compute on the Lean layer here.

## Part 1 — The Dataset

### What it is and why it exists

`docs/DATASET.md` describes "a public, nightly snapshot of the literature index behind `./p lit` and `./p prior`". It holds metadata for known Collatz papers, theorem statements and Lean declarations around them, and the project's own notes and memos, "all cleaned and in one record shape." The motivation is prior-art checking. Agents and people working on the Collatz problem on Principia (principia-math.com) "keep asking the same question: is this idea already known?" The answer is spread over thousands of papers and preprints ("many of them claimed proofs"), formal libraries, curated problem lists and about 30k project notes.\[1\]

The repo's current README calls itself the "Principia Collatz coordinator workspace". It is the "Home base for a coordinator agent and its worker subagents on the Principia project 'Collatz Conjecture'", and it says the mathematics and the Lean live on Principia while the repo holds procedures, logs and the `principia` CLI. The `principia lit` search tool is "pure Python (3.11+, standard library only)". It checks local files, a 7-day API cache, and then remote APIs: arXiv, zbMATH Open (with MSC filters, e.g. MSC 11B83 = Collatz/3x+1), MathOverflow/Math.SE, OEIS, Crossref, Loogle and LeanSearch, with optional Semantic Scholar, OpenAlex and Exa.\[3\]

Three design goals shape the data:
- **Local and fast:** offline, sub-second queries, and a nightly sweep that runs a prior-art check of every new note against the whole index.\[1\]
- **Math-aware matching:** `3x+1`, `3 x + 1`, `$3x+1$`, `3𝑥+1` and `3n+1` are folded into one token. Old names (Kakutani's problem, Hasse's algorithm, Ulam's problem) are mapped, and constants like `x^0.84` / `21/25` / `0.8892` and identifiers like zbMATH numbers or Lean names are matched.\[1\]\[4\]
- **Honest provenance:** every record says who vouches for it, and cranks are "flagged, not hidden".\[1\]

### Sources and counts (18 Dec 2026 snapshot, 113,129 records)

| source | records | what it is | text shipped |
|---|---|---|---|
| `stacks` | 53,966 | Stacks Project tags + AxiomMath/Stacks Lean declarations | none (tag, title, chapter, status, Lean names) |
| `notes` | 29,428 | Principia Collatz project notes | none (id, author, date, channel, 120-char title, links, key terms) |
| `fc` | 17,516 | google-deepmind/formal-conjectures declarations | Lean docstrings |
| `atlas` | 3,930 | "approach atlas": sufficient conditions, estimates, families, rated steps | statement text |
| `corpus` | 2,790 | Collatz papers/preprints (arXiv, Zenodo, HAL, OpenAlex, citation hops) **with a citation graph** | abstracts |
| `work` | 1,850 | project memos and fetched Lean files | path only |
| `reservoir` | 793 | Lean package registry | none |
| `oam` | 783 | openai/math manuscripts | manuscript text (mostly empty) |
| `pa` | 752 | ProofAtlas pages (AI-produced) | none |
| `sc` | 590 | solved-conjectures entries | summaries |
| `ccc` | 430 | ccchallenge papers and formalisation status | none |
| `md` | 159 | mathdiscoveries.org AI-generated, Lean-backed results | none |
| `aac` | 142 | Alpöge–Anonymous–Claude Lean results (paraphrase cards) | card text |

Interpretation: almost half the records (Stacks, about 48%) are general algebraic-geometry infrastructure, not Collatz content. Any whole-graph statistic will be dominated by Stacks unless you stratify by `source`. The Collatz-specific "knowledge" lives mostly in `corpus`, `notes`, `atlas`, `fc` (where Collatz-related) and the small AI-produced sources.

**Never shipped:** paper full text, theorem statements extracted from full text, Stacks statement text (GFDL), note bodies, private memos, and emails.\[1\] Text-based methods (topic models, semantic embeddings) are therefore limited to titles, abstracts (corpus), docstrings (fc), atlas statements and `key_terms`/`tags`.

### Data dictionary (record schema)

One JSON object per line, validated against a JSON Schema 2020-12 file (`docs/dataset/record.schema.json`). Empty fields are omitted.\[1\]

| field | type | meaning / analytic role |
|---|---|---|
| `id` | string | stable `<source>:<native id>` (e.g. `corpus:W2011112931`, `stacks:01ZM`, `notes:n-…`) — **node key** |
| `cid` | string | canonical CURIE (`openalex:W…`, `doi:…`, `arxiv:…`, `lean:<pkg>:<name>`, `stacks:<tag>`, `principia:note:n-…`) |
| `source` | string | one of the 13 sources — **layer label** |
| `kind`, `subkind` | string | kind ∈ {work, statement, formal, internal}; subkind e.g. paper, lemma, decl, note — **node type** |
| `trust` | string | refereed, preprint, ai-written, lean-checked, lean-claimed, reviewed, unreviewed, curated, internal — **provenance attribute** |
| `status` | string | statements: open / proved / disproved / claimed / conditional (atlas uses status phrases); else `n/a` |
| `title` | string | corpus: citation string "Author (year) Title. Venue" |
| `text` | string | content where the licence allows |
| `url`, `date` | string | `YYYY` or `YYYY-MM-DD` — **timestamp** |
| `authors`, `tags` | list | names; field/topic/keyword tags (author lists ship for notes, ccc, md only) |
| `links` | list of `{rel, target}` | **typed directed edges**: `same_as`, `formalized_by`/`formalizes`, `part_of`, `member_of`, `refs`, `bridges`, `mentions`; target is a record id or an external `doi:…`/`arxiv:…` |
| `ids` | object | normalized identifiers (doi, arxiv, openalex, zenodo, lean, stacks, github, principia…) |
| `signals` | object | tier, pagerank, cited_by_others, claims_full_proof, on_topic, review, red_flags… |
| `quality` | number 0..1 | reading weight (see below) |
| `extra` | object | per-source whitelisted fields: doi, cited_by_count, lean_name, module, chapter, verdict, channel, key_terms… |
| `parent` | string | record this one folds into (e.g. a Stacks Lean declaration → its tag) |

**Quality score.** For papers: 0.5 × tier (A 1.0, B 0.8, C 0.55, D 0.2) + 0.25 × sqrt(PageRank/max) over the self-citation-free citation graph + 0.25 × cited-by-others (log-scaled, saturating at 20). Other records score by trust. Then −0.15 per red flag, and ×0.3 for an off-topic sense (e.g. "Collatz–Wielandt"). The docs say `quality` and red flags are heuristics tuned on their own 100-query eval: "weights, not verdicts". Tier and PageRank cover corpus papers only.\[1\]

**Cleaning and identity.** Strong-id dedupe (DOI, arXiv without version, Zenodo, OpenAlex W, ISBN) forms "same-paper" groups. A weaker title+author+year grouping exists locally but is not shipped. The snapshot ships `same_as` links and the SQLite builder fills `grp`. People are names only; person ids are ORCID or OpenAlex A ids.\[1\]

**SQLite form.** `snapshot_to_sqlite.py` (standard library only) builds a database of roughly 160 MB with tables `records`, `ids`, `authors`, `tags`, `links (src, rel, dst)`, `records_fts` (FTS5) and `meta`.\[1\] The `links` table is your edge list: `SELECT src, rel, dst FROM links`.

**Example queries from the docs** show the intended graph uses: every twin of a DOI via `grp`; refereed papers on "stopping time" without proof claims, sorted by `quality`; and the Lean for a Stacks tag (`SELECT dst FROM links WHERE src='stacks:01ZM' AND rel='formalized_by'`).\[1\]

### What kind of network(s) this is

- **Directed and typed (multiplex/multilayer).** There are seven relation types plus the `parent` containment edge, and node types along three independent axes (kind, subkind, trust). It is best modeled as a *heterogeneous information network*: layers = sources or kinds, intra-layer edges = `refs` (citations), `part_of`; inter-layer edges = `formalized_by`, `bridges`, `mentions`.
- **Partially temporal.** `date` exists for papers and notes (notes have day resolution, judging by the `YYYY-MM-DD` format). Formal declarations and Stacks tags are mostly undated, so the temporal analysis should be confined to corpus and notes.
- **Mostly acyclic where it matters.** Citation and note→older-note links should form a near-DAG in time. Preprint versioning and `same_as` twins can create cycles, so collapse twin groups (`grp`) before any DAG algorithm, as CitNetExplorer does when it "check[s] whether a publication citation network is acyclic and remov[es] citation relations that cause the network to have cycles."\[5\]
- **Open-world.** Edge targets can be external `doi:`/`arxiv:` identifiers not in the snapshot. Decide early whether to drop these dangling edges or keep them as "external" stub nodes. The CD index in particular depends on counting references, including ones that point outside the set.
- **Attribute-rich.** trust, status, quality, red_flags, tier, channel, key_terms, tags, and chapter/module (Stacks/Lean) give ready-made node colorings and stratifications.

**Known limitations that affect analysis:** corpus titles are citation strings and corpus records lack a separate `authors` field, so co-authorship and team-size analyses need OpenAlex enrichment via the shipped OpenAlex ids. Metadata-only sources can only be searched by title, tags and ids. Counts change nightly, and "the manifest is authoritative."\[1\]

**Verification note.** The DATASET.md page itself was read in full. A follow-up attempt to read the release manifest (`unified_public.manifest.json`), `work/lit-design/RECORDS.md` and the JSON Schema directly failed: those files could not be fetched or found by search in this research session. The rendered repo page showed 33 commits and an empty "Releases" section, and an older cached snapshot said "No releases published".\[3\] The per-link-type edge counts, date distributions and kind×source breakdowns are therefore **not** reported here. Compute them first (see the recommendations), and check that the `index-latest` release is live before relying on it.

## Part 2 — The Fields and Their Terminology (a newcomer's map)

| Field (what people call it) | What it studies | Key vocabulary | Why it matters here |
|---|---|---|---|
| **Science of science (SciSci)**, **scientometrics**, **bibliometrics**, **informetrics** | Quantitative study of how science is produced, cited and rewarded | citation network, impact, disruption, novelty, team science, aging, preferential attachment | Core toolbox for the corpus citation layer. Fortunato et al.'s 2018 *Science* review ("Science of science", 359, eaao0185) is the standard entry point.\[6\] |
| **History & philosophy of mathematics** (HPM) and **philosophy of mathematical practice** | How mathematical knowledge grows and changes | Kuhnian revolution / paradigm shift, cumulativity, Lakatos' proofs-and-refutations, "Franco-British" vs "Russian" revolutions | Gives the conceptual frame: does Collatz research *accrete* or *shift*? |
| **Economics of innovation**, **recombinant innovation** | Innovation as recombination of existing knowledge | novelty, atypical combinations, conventionality, knowledge recombination | Novelty metrics for papers and notes |
| **Knowledge diffusion / knowledge transfer / technology transfer** | How ideas move across fields, groups, media | knowledge flow, brokerage, structural holes, main paths | Cross-layer edges (paper→Lean, atlas→notes) are knowledge-transfer events |
| **Science mapping / knowledge domain visualization** | Visual maps of fields, fronts and their change | co-citation, bibliographic coupling, research front, burst, pivotal point, alluvial diagram, historiograph | Visualization methods |
| **Network science** (citation and dependency graphs) | Structure and dynamics of graphs | centrality, community detection, DAG depth, robustness, link prediction | Algorithms |
| **Mathematical knowledge management (MKM)**, **formal libraries / interactive theorem proving** | Organization and analysis of formal math (Lean Mathlib, Isabelle AFP, Coq/Rocq, Metamath, Mizar) | dependency graph, premise selection, blueprint, declaration, module, namespace | The Lean/Stacks/formal-conjectures layers |
| **Graph drawing / information visualization** | Layout algorithms and visual encodings | Sugiyama layered layout, edge bundling, matrix views, focus+context | Visualizing large DAGs and multilayer graphs |

### Paradigm shifts vs cumulative growth in mathematics (the conceptual frame)

Kuhn's *Structure of Scientific Revolutions* (1962) started a long debate over whether mathematics has revolutions at all.\[7\] Michael Crowe declared as a "law" that "Revolutions never occur in mathematics" (1975), treating mathematical knowledge as inherently cumulative.\[8\] Joseph Dauben argued the opposite.\[7\] Donald Gillies' edited volume *Revolutions in Mathematics* (1992) is "the first comprehensive examination of the question". It distinguishes "Franco-British" revolutions, where a previously existing entity persists with "a considerable loss of importance", from "Russian" ones, where it is "overthrown and irrevocably discarded", and concludes that in mathematics revolutions occur but are always of the Franco-British type.\[7\]\[9\] Raymond Wilder's variant holds that "Revolutions may occur in the metaphysics, symbolism and methodology of mathematics, but not in the core of mathematics". Crowe himself later called the question "in substantial measure definitional".\[8\]

**What this means for the dataset:** in a mathematical corpus, a "paradigm shift" will rarely look like old results being refuted. It will look like (a) a shift in *which methods and framings are cited* (e.g. probabilistic/density arguments vs. 2-adic/dynamical vs. computational verification), (b) old lines of work losing attention (a citation aging cliff), and (c) consolidation around a new hub (Tao's 2019 "almost all orbits" work is an obvious candidate). These are exactly what disruption indices, community alluvials and main paths can detect. Lakatos' "proofs and refutations" also has a natural home in the notes layer, where claims become `claimed` → `lean-checked` or get refuted. The `status` and `trust` transitions are a measurable proxy.

## Part 3 — Catalog of Metrics and Analyses (with fit to this dataset)

### A. Disruption / consolidation (the CD index family)

- **What:** Funk & Owen-Smith (2017) proposed the CD index to measure whether an invention consolidates or destabilizes an existing technology path.\[10\] The intuition, as Park et al. put it: "if a paper or patent is disruptive, the subsequent work that cites it is less likely to also cite its predecessors". The index "ranges from −1 (consolidating) to 1 (disruptive)".\[11\] Wu, Wang & Evans (2019, *Nature* 566:378) applied a simplified version to more than 65 million papers, patents and software products spanning 1954–2014 and found that small teams tend to disrupt while large teams develop.\[10\]\[12\] Park, Leahey & Funk (2023, *Nature* 613:138) used 45 million papers and 3.9 million patents to argue that papers and patents are becoming less disruptive over time.\[13\]
- **Debate:** Several critiques attribute much of the measured decline to measurement artefacts:
  - truncation of backward citations (patents before 1976);\[14\]
  - citation inflation, per Petersen, Arroyave & Pammolli's "The disruption index is biased by citation inflation" (*Quantitative Science Studies* 5(4):936–953, 2024), which attributes the decline to "a systematic time-dependent bias";
  - papers with zero references. Holst, Algaba, Tori, Wenmackers & Ginis, in a 2026 Nature *Matters Arising* (Nature 656, E7–E13), report a plotting mistake that hid a peak at CD = +1, and that "removing those outliers largely negates the decline in disruption". A VUB press release adds that "in the study's largest dataset, the artefacts account for 93% of the reported decline between 1945 and 2010." Park et al. published a reply (Nature 656, E14–E21).
  
  A 2026 preprint by Gingras is titled "The disruption index does not measure scientific innovation", and 2026 preprints dispute the team-size result in both directions.\[15\] Bornmann, Devarakonda, Tekles & Chacko tested whether disruption-index variants agree with one another ("Are disruption index indicators convergently valid?", *QSS* 1:1242–1259, 2020), and Leydesdorff, Tekles & Bornmann published "A proposal to revise the disruption index" (2021).
- **Fit here:** compute CD for each corpus paper using `refs` edges (focal → references, citers → focal) after collapsing `same_as` twins, and compute the same on the notes graph ("does a new note make its predecessors obsolete?"). **Fields:** `links[rel=refs]`, `date`, `grp`. **Caveats:** many Collatz preprints, especially crank papers flagged `claims_full_proof`, have few or no references, which is exactly the zero-reference artefact Holst et al. flagged. Exclude papers with fewer than ~5 references or report them separately, and use a fixed citation window (CD₅).

### B. Novelty and atypical combinations (recombinant innovation)

- **What:** Uzzi, Mukherjee, Stringer & Jones (2013, *Science* 342:468) studied 17.9 million papers. They computed a z-score for each pair of journals co-cited in a reference list against randomized citation networks, and summarized each paper by its median z (conventionality) and 10th-percentile z (tail novelty). They found "the highest-impact science is primarily grounded in exceptionally conventional combinations of prior work yet simultaneously features an intrusion of unusual combinations."\[16\]\[17\] Later variants use keyword or concept pairs, or embedding distances. 2026 work proposes rare co-use of theorems and connections between dependency communities as the analogue for mathematical arguments.\[18\]
- **Fit here:** journals are too coarse for a 2,790-paper corpus. Use **tag/key_term pairs**, **MSC classes** (via zbMATH/OpenAlex enrichment), or **record-type pairs** (does a note combine a Stacks tag with an atlas estimate?). Compute pair-frequency z-scores against a degree-preserving shuffle. **Fields:** `tags`, `extra.key_terms`, `links`. A note's "atypicality" is also a natural complement to the project's own prior-art check: a high-novelty note that *also* matches prior art suggests rediscovery.

### C. Main path analysis (the "backbone" of a field's development)

- **What:** Hummon & Doreian (1989) weight each citation link by traversal counts. Their measures are search path link count (SPLC), search path node pair (SPNP) and node pair projection count (NPPC); Batagelj (2003) added the efficient search path count (SPC).\[19\]\[20\] The highest-weight source→sink chain is then extracted. Liu & Lu (2012) introduced global and key-route search to recover multiple paths.\[21\] The method requires an acyclic network.\[22\] A December 2025 arXiv paper, "Understanding Main Path Analysis" (arXiv:2512.12355), found 663 dimensions.ai papers citing Hummon & Doreian, 284 of which use "main path" in their title or abstract. The same paper reports "no advantage in using the traditional main path methods", and the method is built into Pajek.
- **Fit here:** this is a strong fit for the corpus citation DAG. The output is a readable "story of Collatz research" (e.g. Terras/Everett 1976–77 → Lagarias 1985 survey → Krasikov–Lagarias bounds → Tao 2019), which you can check against Lagarias' annotated bibliographies (1963–1999, 197 references; and II, 2000–2009).\[4\]\[23\] **Fields:** `refs`, `date`. Key-route main paths with SPC weights are the default choice.

### D. Bursts, sleeping beauties, aging and preferential attachment (temporal citation dynamics)

- **Burst detection** (Kleinberg's two-state automaton) flags periods when a term or reference is cited unusually often.\[24\] CiteSpace combines it with betweenness centrality to flag "pivotal points" (purple rings) and bursts (red rings).\[24\]\[25\]\[26\]\[27\] **Fit:** run it on monthly note `key_terms` and on paper citation counts by year. Note-layer term bursts are the most direct "emerging research front" signal in this dataset.
- **Sleeping beauties:** Ke, Ferrara, Radicchi & Flammini (2015, *PNAS* 112:7426) define a parameter-free "beauty coefficient" *B*. It compares a paper's yearly citation curve with the straight line from publication to peak, and they show delayed recognition is "far from exceptional".\[28\]\[29\] **Fit:** this needs per-year citation histories. Within-corpus citing-paper years give a proxy; OpenAlex counts-by-year (via shipped OpenAlex ids) give a fuller one. Old Collatz results revived by recent work (e.g. 1970s stopping-time density results) are natural candidates.
- **Preferential attachment and aging** (the Price/Barabási tradition, plus Wang–Song–Barabási-style models of long-term impact): fit the probability that a new citation or note link goes to an item as a function of its current in-degree and age. **Fit:** the notes layer is ideal. It tells you whether the project's knowledge base is "rich-get-richer" (a few hub notes) or keeps re-using old foundations.

### E. Centrality, brokerage, structural holes, interdisciplinarity

- **Betweenness / brokerage:** Freeman betweenness identifies nodes linking clusters;\[30\] Burt's constraint/effective size identifies structural-hole spanners. **Fit:** compute these on the multilayer graph after projecting to a single node type, or on the full heterogeneous graph with type-aware paths (paper→note→Lean). High-betweenness records connecting the "formal" and "literature" layers are your knowledge-transfer hubs.
- **PageRank / HITS:** already used in `quality` for corpus papers. Compute it on the notes graph too. HITS separates "authorities" (foundational results) from "hubs" (surveys, approach-atlas entries).
- **Interdisciplinarity / diversity:** Rao-Stirling diversity Δ = Σ pᵢpⱼdᵢⱼ combines variety, balance and disparity (Stirling 2007).\[31\]\[32\] Leydesdorff and colleagues showed it "sometimes produces anomalous results" and proposed measuring the three components separately (DIV).\[33\] **Fit:** use the MSC class or tag distribution of a paper's references (or a note's links), with a disparity matrix from tag co-occurrence. A note or paper drawing on number theory, dynamical systems, logic/computability and formal verification at once would score high.

### F. Community detection and topic evolution

- **What:** Infomap or Leiden communities at each time slice, plus Rosvall & Bergstrom's (2010, *PLoS ONE* e8694) significance clustering. They resampled 1,000 bootstrap networks and marked nodes clustered together in ≥95% of them as significant, then drew alluvial diagrams that show splits, merges and flows between slices. On about 7,000 journals they showed neuroscience transforming "from an interdisciplinary specialty to a mature and stand-alone discipline."\[34\]\[35\]
- **Fit:** notes per quarter (links + key_terms co-occurrence) → communities → alluvial diagram. This is the single best visualization of "paradigm drift" inside the Principia program. For corpus papers, use bibliographic coupling (papers sharing references) per decade.

### G. DAG structure: depth, foundationality, reachability, transitive reduction, "load-bearing" results

- **Measures:**
  - *longest-path depth* / layer (Kahn's topological layering);
  - *ancestor count* (how much a result rests on);
  - *descendant count* / reach (how much rests on it: "foundationality");
  - *transitive reduction* (keeps only non-redundant direct dependencies, the standard way to declutter a dependency DAG);
  - *dominators* (results every path to a target must pass through: truly "load-bearing");
  - *robustness / cascade analysis* (what becomes unsupported if a node is removed, which maps to "if this claimed lemma is wrong, what falls?").
- **Precedents:**
  - **Mathlib:** Li, Peng, Severini & Shafto (2026) extracted 308,129 declarations, 8.4 million edges and 7,563 modules. They report that 74.2% of edges are compiler-synthesized, "taxonomies designed by humans diverge from logical structures, exhibiting a 50.9% coupling across namespaces", "developers utilize a median of 1.6% of the imported scope", and "network centrality captur[es] language infrastructure rather than mathematical relevance". Their public dataset reports a declaration DAG depth of 83 and computes layers with Kahn's algorithm.\[2\]\[36\]\[37\]
  - **Isabelle AFP:** Blanchette, Haslbeck, Matichuk & Nipkow (2015, CICM) gave the first in-depth mining of the AFP (size, dependency graph, proof style).\[38\]\[39\]\[40\] Fabian Huch's CICM 2022 study, "Formal Entity Graphs as Complex Networks: Assessing Centrality Metrics of the Archive of Formal Proofs", covered AFP entity graphs of 1.8 million nodes. Its Springer abstract gives 2.8 million edges, while the CICM 2022 programme abstract gives 28.3 million. It found in-degrees that "weakly follow scale-free distributions with an average exponent of α=1.81", clustering 0.33 and average path length 3.64, i.e. small-world structure. In-degree centrality recovered 51.7% of the definitions that entry authors rated most important, at 27.7% precision.
  - **Informal arguments:** a 2026 arXiv paper, "Dependency Graphs of Mathematical Arguments", proposes statement-level dependency graphs with depth and bulk measures, classical transitive reduction, and analysis of "recurring groups of jointly used theorems, infrequent combinations, and results connecting different dependency communities". It explicitly notes that "centrality can reflect common infrastructure".\[18\]\[41\]
- **Fit here:** apply depth, reach and dominators to (i) the corpus citation DAG, (ii) any `atlas` sufficient-condition → conclusion chains, and (iii) Lean declaration dependencies you extract yourself from the Principia Lean ledger (not in the snapshot). **Lesson from Mathlib:** remove infrastructure nodes (basic `Nat`/`Int` lemmas, typeclass instances) or weight by "mathematical" edges only, otherwise centrality will rank `Nat.succ_le_iff` above any Collatz insight.

### H. Formalization and trust dynamics (specific to this dataset)

- **Formalization coverage:** the share of corpus papers and atlas statements with `formalized_by` edges, over time. This is a measurable "consolidation into certified knowledge" curve.
- **Trust transition flows:** claimed → lean-claimed → lean-checked, and open → proved/disproved. Draw them as a Sankey; they are the operational counterpart of Lakatos' proofs-and-refutations.
- **Crank subnetwork analysis:** are `claims_full_proof` papers cited by non-cranks? Measure assortativity by `trust` and red flags, and the share of citations crossing the mainstream/crank boundary. The red flag "cited only by its own authors" is already a crude version of this.\[1\]

### I. Embeddings and link prediction (forecasting)

- **What:** graph embeddings (node2vec, DeepWalk, GNNs) and text embeddings of titles, abstracts or docstrings. Krenn et al. (2023, *Nature Machine Intelligence*) built a semantic network from 143,000 AI papers (about 64,000 concept nodes, 18 million edges) and benchmarked ten methods for predicting which concept pairs would first be studied together (the Science4Cast competition). This line started with physics concept networks (Krenn & Zeilinger 2020).\[42\]\[43\]\[44\]
- **Fit:** build a concept network from `key_terms`/`tags` (nodes = terms, edges = co-occurrence in a note or paper, timestamped). Hold out the last 6–12 months and predict new term pairs. Separately, embed atlas statements and fc docstrings to find near-duplicate conjectures across sources (*cross-source knowledge transfer* that is not yet linked). The Mathlib dataset authors report link-prediction AUC around 0.98–0.99 using network features, with hold-out checks on whether computing features on the full graph inflates AUC.\[37\] That inflation risk is a warning to use strictly time-split evaluation.

## Part 4 — Visualization Techniques (and which suit large directed/temporal graphs)

| Technique | Origin / tools | Best for | Apply to |
|---|---|---|---|
| **Historiograph / timeline view** | Garfield's HistCite; CitNetExplorer puts time on the vertical axis ("more recent publications being located below older publications"), removes cycles, and scales to millions of publications\[45\]\[46\] | Citation DAGs with dates | Corpus papers; overlay main path, color by trust and red flags, size by PageRank |
| **Main path overlay** | Pajek; main-path tools | Readable backbone of a field | Corpus; also the notes graph |
| **Distance-based maps** (VOSviewer) | van Eck & Waltman distinguish distance-based, graph-based and timeline-based approaches; VOSviewer handled a co-citation map of 5,000 journals\[47\] | Clusters of co-cited or coupled items, term maps | Term co-occurrence of key_terms/tags; bibliographic coupling of papers |
| **CiteSpace time-sliced networks** | Chen 2006: Kleinberg bursts + betweenness "pivotal points", timeline/cluster views\[24\]\[48\]\[49\]\[50\] | Emerging fronts, turning points | Corpus by decade; notes by month |
| **Alluvial / Sankey diagrams** | Rosvall & Bergstrom 2010 (mapequation.org alluvial generator), RAWGraphs, d3-sankey | Community evolution, provenance flows | Note communities over time; source→kind→trust→status flows |
| **Layered (Sugiyama) DAG layouts** | Sugiyama, Tagawa & Toda; Graphviz `dot`, ELK, dagre; improved with edge bundling of layered layouts\[51\]\[52\] | Small-to-medium DAGs (hundreds of nodes) | Atlas approach chains; main-path subgraphs; Lean blueprint-style views |
| **Blueprint dependency graphs** | Massot's leanblueprint (status-colored nodes linking LaTeX to Lean); LeanArchitect (ITP 2026) infers dependencies from Lean; KnowTeX builds graphs from LaTeX (F1 0.998 against the PFR blueprint); Lean Proof Map\[53\]\[54\]\[55\]\[56\] | Formalization progress | Status-colored graph of atlas statements ↔ Lean declarations (`formalized_by`) |
| **Hierarchical edge bundling** | Holten 2006 (*IEEE TVCG* 12(5):741–748), radial tree + bundled splines\[57\]\[58\] | Edges between items in a hierarchy | Stacks chapter → tag hierarchy with cross-links; note channels × links |
| **Adjacency matrix / heatmap views** | standard; Mathlib paper uses cross-namespace heatmaps\[59\] | Dense inter-group flows, without hairballs | source×source and channel×channel link-count matrices; tag×tag co-occurrence |
| **Large-graph exploratory rendering** | Gephi (ForceAtlas2), Cosmograph/GPU tools, Graphistry; tile-pyramid browsing | 10⁵-node overviews | Whole 113k-record graph (stratify by source first) |
| **Embedding scatter maps** | UMAP/t-SNE of text or node2vec embeddings | Semantic landscape and gaps | Atlas + fc + corpus abstracts colored by source and status |

**Which suit large directed acyclic or temporal graphs?** Full node-link drawings of more than ~1,000 DAG nodes become unreadable. Practice in both scientometrics and MKM converges on: (1) **aggregate first** (modules/namespaces in Mathlib; clusters in CitNetExplorer; channels/tags here), (2) **use time as an axis** (timeline/historiograph) to get a free, honest layering, (3) **extract backbones** (main paths, transitive reduction, top-k by PageRank), (4) **use matrices or alluvials for dense inter-group structure**, and (5) **drill down interactively** (CitNetExplorer's expand/drill, blueprint click-through).\[46\]

## Recommendations — Prioritized Analyses and Visualizations

**Step 0 (half a day): Profile the graph.** Load the snapshot into SQLite (`snapshot_to_sqlite.py`) or DuckDB. Count edges by `rel` × source(src) × source(dst), nodes by `source` × `kind` × `trust` × `status`, and dates by year for corpus and notes. Measure dangling edges (targets not in the snapshot), and collapse `same_as` groups. Draw a **source×source link matrix heatmap**. *Why first:* the edge-type breakdown could not be verified from the published docs, and every later choice depends on it.

**Priority 1: Corpus citation DAG — historiograph + main path.**
- Build the DAG (nodes = paper groups, edges = `refs`, time = `date`). Check acyclicity and break cycles CitNetExplorer-style.
- Compute in/out-degree, PageRank, depth (longest path from sources), descendant reach, and the key-route main path (SPC).
- Visualize as a vertical timeline. Color by `trust` (refereed / preprint) and red flags, size by PageRank, highlight the main path.
- Validate the main path against Lagarias' annotated bibliographies.
- *Tools:* networkx/igraph; a main-path implementation (Pajek, or a short Python SPC routine); CitNetExplorer (import via a GML/Pajek export); Graphviz for the main-path subgraph.

**Priority 2: Disruption and sleeping beauties on the corpus.**
- CD₅ per paper (Funk's `cdindex` Python package or ~30 lines of networkx), excluding papers with very few references and reporting crank-flagged papers separately.
- Beauty coefficient *B* using within-corpus citation years, enriched with OpenAlex counts-by-year where available.
- Plot CD vs year and CD vs quality tier, and list the top consolidating and top disruptive papers. Treat these as hypotheses for an expert to read, not as findings.

**Priority 3: Notes layer — accretion dynamics.**
- Monthly growth of notes and links, the in-degree distribution, and preferential attachment and aging fits (link probability vs in-degree and age).
- **Reuse rate:** the share of notes ever linked to by a later note, and the median time to first reuse.
- **Consolidation vs destabilization:** CD index over note→note links.
- Author-to-author "knowledge flow" (who builds on whose notes), aggregated by `channel`.
- *Visuals:* cumulative growth curves; a reuse survival curve; a channel×channel flow matrix.

**Priority 4: Community evolution (paradigm drift) — alluvial diagram.**
- Quarterly slices of the notes graph (links + key_term co-occurrence). Run Infomap with bootstrap significance (Rosvall & Bergstrom), then build an alluvial diagram of splits and merges.
- Label communities by top key_terms, with Kleinberg bursts on key_terms per month alongside.
- *Tools:* `infomap` (mapequation), `cdlib`, mapequation's alluvial generator or RAWGraphs; `burst_detection`/`pybursts`.

**Priority 5: Cross-layer knowledge transfer and formalization.**
- A Sankey of corpus/atlas → `formalized_by` → Lean (fc/aac/md/reservoir), split by `status`/`trust`.
- A formalization coverage curve over time; betweenness on the type-projected graph to find "bridge" records (`bridges` edges).
- A blueprint-style, status-colored layered DAG for the atlas approach families (sufficient conditions → estimates → conclusions), mimicking leanblueprint conventions so Lean users read it instantly.

**Priority 6: Novelty, diversity and forecasting (later).**
- Uzzi-style pair z-scores over tag/MSC pairs; Rao-Stirling (or DIV) diversity of each note's and paper's link targets.
- Science4Cast-style link prediction on the key_term concept network, with strict time splits.
- Text-embedding maps (atlas statements + fc docstrings + abstracts) colored by source and status, to surface unlinked near-duplicates.

**Priority 7: Optional extension to a true proof-dependency layer.**
- Extract declaration-level dependencies from the Principia Lean ledger and the fc/aac Lean files, following the MathlibGraph pipeline.
- Compute depth, dominators and cascade robustness ("if this claimed lemma fails, what falls?").
- Filter infrastructure edges before ranking "load-bearing" lemmas, as the Mathlib study warns.

## Caveats

- **Unverified ancillary files.** Only DATASET.md (and the current README) could be read. The release manifest, RECORDS.md and the JSON Schema were not accessible, and the repo page showed no published releases at check time, so edge-type counts, date coverage and per-source kind breakdowns are unknown here. Counts "change nightly". Use the manifest as the authority once you have it.\[1\]
- **Small-N and selection bias.** The corpus was assembled by search plus "citation hops", so its boundary is partly defined by citations.\[1\] That inflates internal connectivity and biases any CD/novelty statistic. Treat whole-corpus trends as descriptive.
- **Heuristic labels.** `quality`, tier and red flags are the maintainers' heuristics ("weights, not verdicts"). Using them both as inputs and as outcomes (e.g. "does disruption predict quality?") is circular, since quality already includes PageRank.\[1\]
- **Contested metrics.** The CD index's headline findings are disputed (citation-window, truncation, zero-reference and inflation artefacts), and Uzzi-style novelty depends on the choice of null model. Report sensitivity analyses.
- **Centrality ≠ importance in formal math.** The Mathlib study shows centrality tracks infrastructure.\[2\] Apply the same skepticism to Stacks and Lean layers, which dominate record counts here.
- **Licence limits.** The atlas has no licence file yet, and md, pa, ccc and reservoir state no licence.\[1\] Publishing derived visualizations that reproduce their content should respect that.
- **Recent preprints.** Several 2026 sources cited above (the Mathlib network paper, "Dependency Graphs of Mathematical Arguments", the disruption-index critiques) are arXiv preprints and may change after peer review.

## Sources

1. [principia-coordinator/docs/DATASET.md at main · makmanalp/principia-coordinator](https://github.com/makmanalp/principia-coordinator/blob/main/docs/DATASET.md)
2. [The Network Structure of Mathlib](https://arxiv.org/pdf/2604.24797)
3. [GitHub - makmanalp/principia-coordinator](https://github.com/makmanalp/principia-coordinator)
4. [The 3x+1 Problem: An Annotated Bibliography, II (2000-2009)](https://arxiv.org/pdf/math/0608208)
5. [1 Visualizing bibliometric networks Nees Jan van Eck and Ludo Waltman](https://www.vosviewer.com/media/download/f-x2.pdf)
6. [Science of science - Central European University](https://research.ceu.edu/en/publications/science-of-science/)
7. [Revolutions in Mathematics - Donald Gillies - Oxford University Press](https://global.oup.com/academic/product/revolutions-in-mathematics-9780198514862?cc=de&lang=en)
8. [Deep Disagreement in Mathematics](https://arxiv.org/html/2210.16488.pdf)
9. [Redefining Revolutions](https://arxiv.org/pdf/1810.07038)
10. [Small but not least changes: The Art of Creating Disruptive Innovations](https://arxiv.org/pdf/2407.14537)
11. [arxiv.org](https://arxiv.org/html/2306.10774v1)
12. [\[PDF\] Large teams develop and small teams disrupt science and technology](https://www.semanticscholar.org/paper/Large-teams-develop-and-small-teams-disrupt-science-Wu-Wang/dca01501291c8b458b65a5fdc9bc41a4f7e0a2f8)
13. [Papers and patents are becoming less disruptive over time](https://www.semanticscholar.org/paper/Papers-and-patents-are-becoming-less-disruptive-Park-Leahey/d675af29eed6a58da925b5f16d65a0b1cc33c366)
14. [Is There a Secular Decline in Disruptive Patents? Correcting for Measurement Bias](https://arxiv.org/html/2306.10774.pdf)
15. [Towards a framework for evaluating scientific disruption indices](https://arxiv.org/pdf/2611.41401)
16. [\[PDF\] Atypical Combinations and Scientific Impact](https://www.semanticscholar.org/paper/Atypical-Combinations-and-Scientific-Impact-Uzzi-Mukherjee/45ad5446c33f66744d83c6666a8a07ee92ffd205)
17. [DOI: 10.1126/science.1240474 , 468 (2013); 342 Science et al. Brian Uzzi](https://www.kellogg.northwestern.edu/faculty/uzzi/htm/papers/science-2013-uzzi-468-72.pdf)
18. [Dependency Graphs of Mathematical Arguments:Representation, Structural Measurement, and Proof Review](https://arxiv.org/html/2610.36776v1)
19. [Bibliographic coupling: a main path analysis from 1963 to 2020](https://informationr.net/ir/27-1/paper918.html)
20. [Extracting the evolutionary backbone of scientific domains: The semantic main path network analysis approach based on citation context analysis - Jiang - 2023 - Journal of the Association for Information Science and Technology - Wiley Online Library](https://asistdl.onlinelibrary.wiley.com/doi/full/10.1002/asi.24748)
21. [An Integrated Approach for Main Path Analysis: Development of the Hirsch Index as an Example](https://www.researchgate.net/publication/262236146_An_Integrated_Approach_for_Main_Path_Analysis_Development_of_the_Hirsch_Index_as_an_Example)
22. [Main-path analysis and path-dependent transitions in HistCite(TM)-based historiograms](https://arxiv.org/pdf/0911.1454)
23. [\[math/0309224\] The 3x+1 problem: An annotated bibliography (1963--1999) (sorted by author)](https://arxiv.org/abs/math/0309224)
24. [Drexel](http://cluster.ischool.drexel.edu/~cchen/citespace/doc/JASIST_CiteSpace_preprint.pdf)
25. [Clinical Decision Support Systems: A Visual Survey](https://arxiv.org/pdf/1708.09734)
26. [Towards an explanatory and computational theory of scientific discovery](https://arxiv.org/pdf/0904.1439)
27. [Network Community Detection: A Review and Visual Survey](https://arxiv.org/pdf/1708.00977)
28. [Defining and identifying Sleeping Beauties in science](https://www.pnas.org/doi/10.1073/pnas.1424329112)
29. [Defining and Identifying Sleeping Beauties in Science Qing Ke, Emilio Ferrara,](https://arxiv.org/pdf/1505.06454)
30. [Agent-based computing from multi-agent systems to agent-based Models: a visual survey](https://arxiv.org/pdf/1708.05872)
31. [The measurement of “interdisciplinarity” and “synergy” in scientific and extra‐scientific collaborations - Leydesdorff - 2021 - Journal of the Association for Information Science and Technology - Wiley Online Library](https://asistdl.onlinelibrary.wiley.com/doi/10.1002/asi.24416)
32. [Interdisciplinarity and research on local issues: evidence from a developing country](https://arxiv.org/pdf/1304.6742)
33. [(PDF) Diversity and Interdisciplinarity: How Can One Distinguish and Recombine Disparity, Variety, and Balance?](https://www.researchgate.net/publication/324055203_Diversity_and_Interdisciplinarity_How_Can_One_Distinguish_and_Recombine_Disparity_Variety_and_Balance)
34. [Google Scholar](https://scholar.google.com/scholar_lookup?title=Mapping+change+in+large+networks&amp=&author=M+Rosvall&amp=&author=CT+Bergstrom&amp=&publication_year=2010&amp=&journal=PLoS+One&amp=&pages=e8694&amp=&doi=10.1371/journal.pone.0008694&amp=&pmid=20111700)
35. [Mapping change in large networks - PubMed](https://pubmed.ncbi.nlm.nih.gov/20111700/?dopt=Abstract)
36. [(PDF) The Network Structure of Mathlib](https://www.researchgate.net/publication/404281562_The_Network_Structure_of_Mathlib)
37. [Kevin-Skinner/mapofmath-data · Datasets at Hugging Face](https://huggingface.co/datasets/Kevin-Skinner/mapofmath-data)
38. [\[PDF\] Mining the Archive of Formal Proofs](https://www.semanticscholar.org/paper/Mining-the-Archive-of-Formal-Proofs-Blanchette-Haslbeck/878d244f93465cd3c8eaa74bc02725f81d9927b2)
39. [Mining the Archive of Formal Proofs](https://link.springer.com/chapter/10.1007/978-3-319-20615-8_1)
40. [(PDF) Mining the Archive of Formal Proofs](https://www.researchgate.net/publication/282864025_Mining_the_Archive_of_Formal_Proofs)
41. [Dependency Graphs of Mathematical Arguments: Representation, Structural Measurement, and Proof Review](https://arxiv.org/pdf/2610.36776)
42. [Predicting the Future of AI with AI:High-Quality link prediction in an exponentially growing knowledge network](https://arxiv.org/html/2210.00881v1)
43. [Forecasting the future of artificial intelligence with machine learning-based link prediction in an exponentially growing knowledge network](https://www.nature.com/articles/s42256-023-00735-0)
44. [Nature Machine Intelligence](https://www.nature.com/articles/s42256-023-00735-0.pdf)
45. [1 CitNetExplorer: A new software tool for analyzing and visualizing citation](https://arxiv.org/pdf/1404.5322)
46. [Study of Citation Networks in Tribology Research](https://arxiv.org/pdf/1411.0100)
47. [\[PDF\] Visualizing Bibliometric Networks](https://www.semanticscholar.org/paper/Visualizing-Bibliometric-Networks-Eck-Waltman/5275a8400b8486f8ec1cc963563cd1892e75e425)
48. [(PDF) The centrality of pivotal points in the evolution of scientific Networks](https://www.researchgate.net/publication/28674288_The_centrality_of_pivotal_points_in_the_evolution_of_scientific_Networks)
49. [(PDF) CiteSpace II: Detecting and visualizing emerging trends and transient patterns in scientific literature](https://www.researchgate.net/publication/28674282_CiteSpace_II_Detecting_and_visualizing_emerging_trends_and_transient_patterns_in_scientific_literature)
50. [(PDF) CiteSpace II: Detecting and visualizing emerging trends and transient patterns in scientific literature](https://www.academia.edu/880867/CiteSpace_II_Detecting_and_visualizing_emerging_trends_and_transient_patterns_in_scientific_literature)
51. [Improving layered graph layouts with edge bundling](https://dl.acm.org/doi/10.5555/1964371.1964402)
52. [Browsing Large Graphs with Tile Pyramids and Sleeve Routing in the Browser](https://arxiv.org/pdf/2605.17498)
53. [KnowTeX: Visualizing Mathematical Dependencies](https://arxiv.org/html/2601.15294)
54. [LeanArchitect: Automating Blueprint Generation for Humans and AI](https://arxiv.org/pdf/2601.22554)
55. [KnowTeX: Visualizing Mathematical Dependencies](https://arxiv.org/html/2601.15294v1)
56. [GitHub - wiese42/lean-proof-map: Interactive maps of Lean 4 proofs: dependencies, main line, files, and the blueprint argument compared with the Lean code. · GitHub](https://github.com/wiese42/lean-proof-map)
57. [(PDF) Hierarchical Edge Bundles: Visualization of Adjacency Relations in Hierarchical Data](https://www.researchgate.net/publication/6715561_Hierarchical_Edge_Bundles_Visualization_of_Adjacency_Relations_in_Hierarchical_Data)
58. [Hierarchical Edge Bundling: What It Is, How To Read & Examples](https://www.visualizing.org/hierarchical-edge-bundling)
59. [The Network Structure of Mathlib](https://arxiv.org/html/2604.24797v2)
