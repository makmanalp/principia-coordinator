# Four Novel Views for the Principia Collatz Index: Bound Genealogies, Rediscovery, Recognition Lag, and Formalization Provenance

All four ideas have solid foundations in prior work, but only two are new in the sense that matters. The "rediscovery timeline" (a project's own reinvention lag) and the trust-tiered "constant genealogy" (bounds coded by refereed vs. Lean-checked vs. AI-claimed provenance) have no direct precedent that I could find. The "three clocks" lag view and the formalization-provenance and status-flow views mostly repackage established methods: survival analysis, leanblueprint/ETP dashboards, and PROV graphs. Their value comes from applying those methods correctly to this dataset, not from novelty.

## TL;DR

- **Build the constant genealogy first; it is the most distinctive and best-supported idea.** The Collatz bound histories can be verified from primary sources: density exponents 0.43 (1989) → 0.48 (1993) → 0.65/0.81 (1995) → 0.84 (2003), m-cycle exclusions up to m ≤ 91 (Hercher 2023), and Barina's verification log reaching 2^71 on 2025-01-15. In 2026 these bounds are also being moved by unrefereed, AI-produced, Lean-checked claims (x^0.90, then a claimed positive-density result). A step chart encoded by trust tier is therefore both new and needed.
- **The rediscovery timeline is the most novel idea, and recent prior art supplies a ready-made taxonomy.** Merton/Simonton and Bikard's "idea twins" measure multiples *between* independent teams, but nobody appears to measure a single project's lag between reinventing an idea and finding its prior art. The 2025–26 Erdős-problems episodes, in which GPT-5's "10 solved problems" turned out to be literature finds and Google's Aletheia sorted its results into "independent rediscovery" vs. "literature identification", give you categories you can copy directly.
- **Treat "three clocks" and status flows as survival analysis and provenance problems, not just scatterplots.** Use Kaplan–Meier curves with right-censoring for time-to-first-note, start each paper's "at-risk" clock at max(publication date, corpus-add date) to neutralize bulk-import backfill, and borrow the leanblueprint colour grammar and ETP's explicit/implicit status categories for formalization views.

## Key Findings

### 1. Constant genealogy (bound/record progression)

**The verified Collatz histories**

*Density exponent for integers reaching 1 (π₁(x) ≫ x^γ).* Terence Tao's 2020 blog post gives the canonical lineage. Krasikov and Lagarias in 2003 established γ = 0.84, which "improved upon previous values of γ = 0.81 obtained by Applegate and Lagarias in 1995, γ = 0.65 by Applegate and Lagarias in 1995 by a different method, γ=0.48 by Wirsching in 1993, γ=0.43 by Krasikov in 1989, and some γ>0 by Crandall in 1978."\[1\] The primary source is Krasikov & Lagarias, "Bounds for the 3x+1 Problem using Difference Inequalities," Acta Arithmetica 109 (2003), 237–258 (arXiv math/0205002).\[2\] Two items in your agent's proposed sequence do not appear in this lineage: "x^0.3" and a "Sinai" step. Sinai's 2003 paper is the "Statistical (3x+1) problem" and is not a density-exponent record in Tao's list. Verify both before charting them. Note also that two 1995 entries share a year, so a step chart must handle same-year ties.

*The 2026 AI-produced frontier, which your chart must encode separately.* Several unrefereed claims now sit above 0.84:
- A public GitHub repository (msharpe248/collatz) claims a machine-verified exponent of 0.8676 and an informal x^0.895 from scaling the Krasikov–Lagarias program. It also says the 0.8418 record "was first formalized by Menta2357/collatz-classical, July 2026."\[3\]
- A curated AI-results tracker (postcutoff.com) reports Mazur's "Certified x^0.90 Lower Bounds for Collatz Predecessor Sets" (ProofAtlas, July 17, 2026). It also reports a September 2026 claim of the "first linear lower bound … an explicit positive proportion of n < X reach 1 within 10.46 ln n steps," described as "Developed mainly by AI agents, Lean-checked twice, not yet peer reviewed," with thresholds as extreme as N ≥ 2^2^2^2^87640.\[4\]

The "0.8892…" value in your agent's list did not appear in any source I found. Treat it as a project-internal or AI-claimed figure until it is traced to a source. Your own `trust` field (refereed / lean-checked / ai-written / lean-claimed) is exactly the encoding this frontier needs.

*Non-trivial cycle bounds.* Hercher, "There are no Collatz m-Cycles with m ≤ 91," Journal of Integer Sequences 26 (2023), Article 23.3.5 (arXiv 2201.00406), sets out the lineage:\[5\]
- Simons and de Weger proved m ≥ 76; newer verification limits give m ≥ 83; Hercher proves m ≥ 92.\[5\]
- For odd steps K, Eliahou (1993) proved K > 10^7, "subsequently improved by Hercher and Puchert … to the current K > 7.2 · 10^10."\[6\]
- Hercher also states what it would take to reach the next threshold, K ≥ 1.375·10^11. He notes that his method needs about 40% of the verification range required by earlier methods, which matters because the fastest verification project "needed over 27 months for completing the search up to … 2^69."\[5\]
- In total-step terms, a Lean contribution to the bohemian-miser/solve-collatz project (November 29, 2026) formalizes "every non-trivial cycle has length ≥ 186,265,759,595, matching the literature," explicitly "with Barina's 2^68 as a named hypothesis."\[7\]

The values 17 and 68 in your agent's sequence did not appear in the sources I checked. Re-verify them against Simons–de Weger before plotting.

*Verification limit.* Barina's project log gives clean, dated steps:
- started 2019-09-04
- 2^68 on 2020-05-07
- 2^69 on 2021-12-10
- 2^70 on 2023-07-09
- 1.5 × 2^70 on 2023-11-03
- 2^71 on 2025-01-15
- currently "2075 × 2^60 (≈ 2^71.02)," per Barina's project page (pcbarina.fit.vutbr.cz), which adds that "the work unit is 2^40 numbers" and that verifying one work unit "takes 5 seconds on average" on modern GPUs

The papers are Barina, J. Supercomputing 77 (2021) 2681–2688 and J. Supercomputing 81 (2025) 810. A later preprint, "A Reproducible Extension Beyond 2^71 and Exact First-Descent Statistics for the Collatz Map," uses Barina's open-source verifier on the work unit [2^71, 2^71+2^40) and claims convergence "for every n < 2^71 + 2^40 = 2361183242534334234624." A GitHub issue on an AI-written encyclopedia flags a "2.95 × 10²⁰ verification limit [as] unsourced and out of date," which shows how stale records spread.

**The key structural insight is that these bounds depend on each other.** The cycle bounds are conditional on the verification limit: each jump in Barina's limit raises Hercher-style cycle bounds. A genealogy chart should therefore show dependency edges between series, not just three independent step lines.

**Prior art for record and bound tracking**

- *Polymath8 / bounded gaps:*
  - The Polymath retrospective documents H₁ ≤ 70,000,000 (Zhang) → 4,680 (Polymath8a) → 600 (Maynard) → 246 (Polymath8b).\[8\]
  - Tao's 2013 progress reports and Andrew Sutherland's MIT slides show live record tables, including "subject to verification" provisional entries.\[9\]\[10\] That is a direct precedent for showing claimed vs. confirmed records.
  - MathWorld's current bounded-gaps page has a table with columns "bound on H₁ · report date · reference · disclosed AI role · reported verification and scope." It lists Stadlmann (Aug 31, 2026, H₁ ≤ 240, "no AI disclosed") and H. Zhang (Sep 2, 2026, 240, "proof attributed to GPT-5.6 Sol").\[11\]
  - This is the closest existing analogue to a trust-tiered genealogy. Copy its column design.
- *Curated multi-constant timelines:* "The frontiers of mathematics" (jasonwillems.com) presents selected-history timelines for the matrix-multiplication exponent ω (e.g., Coppersmith–Winograd 1990 ≈2.375477; Le Gall 2014 <2.3728639; Alman–Vassilevska Williams 2020; Duan–Wu–Zhou 2022 <2.371866; Alman et al. 2024 <2.371339). It flags an August 2026 OpenAI "≤ 186" bounded-gaps preprint whose "Lean formalization assumes three input axioms."\[12\] It is a good visual reference for "conditional on axioms" annotation.
- *Machine-maintained bound databases:* Tao, Trudgian and Yang's Analytic Number Theory Exponent Database (ANTEDB) is described in "New exponent pairs, zero density estimates, and zero additive energy estimates: a systematic approach" (arXiv 2501.16779).\[13\] It "aims to be a living database that systematically collects, abstracts, develops code for, and optimises results and relations for" exponents such as μ(σ) and zero-density exponents. By combining existing results it produced "four new exponent pairs."\[13\]\[14\]\[15\] This is the strongest precedent for treating bounds as a dependency graph of implications, which is exactly the verification → cycle-bound relationship in Collatz.
- *AI-driven constant improvement:* an arXiv paper on AI-guided Lean proof refinement (2611.10961) includes a "Historical lower bounds on the Korenblum constant" table and plots the "magnitude of bound improvements over refinement iterations." Its footnote that both constants "have moved since submission" shows that record tables go stale fast.\[16\]
- *Scholarly work on the pattern of improvement:*
  - Farmer & Lafond, "How predictable is technological progress?" (Research Policy 45, 2016) used the Santa Fe Performance Curve Database (built by Bela Nagy et al.) covering 66 technologies. Their central finding, as later summarized, is that long-term trends are "random walks around an exponential." The lesson is to forecast the improvement *rate*, not the next point.\[17\]\[18\]
  - Miller & Ben-Naim (arXiv 1308.4180) formalize "incremental records," where "improvements in records diminish steadily with time."\[19\]
  - A speedrunning/ML study ("Power Law Trends in Speedrunning and Machine Learning") finds a power-law in which "big improvements become rarer over time."\[20\]
  - An MIT meta-study of algorithm lower bounds (Emily Liu, 2021) found that "all of the lower bounds proven after the 2000s were conditional."\[21\] That argues for making *conditional* bounds a first-class visual category.
  - I found no study of rates of improvement specific to pure-mathematics constants. The closest are ANTEDB and the algorithm meta-studies, so a Collatz genealogy with increment statistics would be a small original contribution.
- *ML trackers:* Epoch AI plots a "frontier (record-setting models)" line over all models.\[22\] That is the "dots plus running-best step line" idiom, and it is the right default for your density-exponent chart, with AI claims as dots and the accepted frontier as the line.

### 2. Rediscovery and multiple discovery

**Classical foundations**
- Merton's "Singletons and Multiples in Scientific Discovery" (Proc. Am. Phil. Soc. 105, 1961) studied 264 multiples and argued that "all scientific discoveries are in principle multiples." He also noted that "sometimes a scientist will make a new discovery which, unknown to him, somebody else has made years before."\[23\]\[24\] That second phenomenon is exactly your project's case.
- Simonton's 1978–1986 papers showed that a Poisson model "can predict almost all of the observed variation in the frequency distribution of multiples collected by Merton, and by Ogburn and Thomas." Under that model, singletons and even "nulltons" (discoveries never made) are common.\[25\]\[26\]
- A 2025 preprint, "Is Science Inevitable?" (arXiv 2502.06190), compiles Merton's (N=264), Simonton's (N=1,434), Protein Data Bank (N=880) and MAG (N=624, identified by Llama-3.1-405B) multiples. It finds a long-tail distribution "contradicting Merton's Poisson model."\[27\]\[28\]

**Quantitative detection methods**
- Bikard, "Idea twins: Simultaneous discoveries as a research tool" (Strategic Management Journal 41(8), 2020), harvests 10,927 PubMed paper pairs that are frequently co-cited, have "no author in common," and were "published no more than 1 calendar year apart." Twins are scored by Jaccard overlap of citers and by "rate of adjacent co-citation," meaning the two are cited in the same parenthesis, which measures how credit is split.\[29\]\[30\]
- Koffi & Marx (NBER w31316) scaled this to 27,551 twins in MAG.\[31\]
- The Science Advances paper "Uncovering simultaneous breakthroughs with a robust measure of disruptiveness" (arXiv 2502.16845) uses directional citation embeddings. Among highly cited candidate pairs, 64 of 80 (80%) were confirmed simultaneous discoveries. The data is on figshare.\[32\]\[33\]\[34\]
- New Things Under the Sun cautions that Bikard's method implies a simultaneous-discovery rate "significantly lower than 3%," but that it cannot estimate base rates because the algorithm requires specific paper characteristics.\[35\]

**AI-era rediscovery is now the most relevant prior art**
- In October 2025, OpenAI claimed GPT-5 "solved" 10 open Erdős problems. Thomas Bloom (erdosproblems.com) clarified that GPT-5 had found existing papers he was unaware of. whataifound.org grades this "Already known / Retrieval."\[36\]\[37\]
- Google DeepMind's Aletheia case study (arXiv 2601.22401) addressed 13 problems marked "Open": "4 through seemingly novel autonomous solutions, and 9 through identification of previous solutions in the existing literature." It defines **Independent Rediscovery** ("found a correct solution, but human auditors subsequently found an independent solution already in the literature") as distinct from **Literature Identification**. It also records Erdős-333 being briefly hailed as "solved" by GPT-5.2 Pro before the prior literature surfaced.\[38\]
- Erdős #728 (January 2026) was the first problem accepted as solved autonomously by AI "with no prior literature found." That acceptance came only after a forum participant (KoishiChan), "highly successful in locating prior literature in the past," searched and found nothing. The writeup explicitly notes that absence of prior art cannot be proven.\[39\]
- On the erdosproblems.com forum, as reported by heise online, Tao warned of "survivor bias": "Thousands of instances of these models are unleashed on the problems among the Erdős problems alone, but only the successful or partially successful cases are reported."

**What this means for your timeline.** The field already has a working vocabulary for your events: independent rediscovery, literature identification, and novel. It also has a social process for detecting them, the forum-based literature hunt. What nobody publishes is the *lag*: the time from a project's own note to the discovery of prior art. Your "known as" rows plus note dates would give the first such dataset I am aware of.

### 3. Recognition lag, citation lag, and uptake lag

**Bibliometric foundations**
- The theory of first citation runs through Schubert & Glänzel (1986), Egghe & Rousseau (1990), Rousseau's double-exponential models (1994), Egghe's heuristic study (2000) and Burrell (2001).\[40\]\[41\]
- Glänzel's work on citation delay shows strongly field-dependent skew. In a selected life-science field "almost two thirds of all cited papers are cited in the first two years," and 21.5% of 1980 papers were still uncited by 2000. Crucially, "the chance of uncitedness increases dramatically with belated first-citation."\[42\]
- Egghe et al. (2011) proposed a "First-Citation-Speed-Index." Bornmann & Daniel used Kaplan–Meier estimates with censored manuscripts. Nane's ISSI 2015 paper, "Time to First Citation Estimation in the Presence of Additional Information," models time-to-first-citation through the hazard rate, noting that "the uncited publications are in fact right censored observations." A March 2023 bioRxiv study, "Correlates of time to first citation in ecology and taxonomy," fits accelerated-failure-time models with Kaplan–Meier curves and median-time markers, reporting a median time to first citation of 9.5 months for multitaxa studies.
- These give you a ready template: KM survival curves, 95% confidence bands, a dashed line at median time, and stratification by group.

**Uptake lag**
- Morris, Wooding & Grant, "The answer is 17 years, what is the question" (J R Soc Med 104:510–520, 2011), reviewed 23 papers. They found that "few were comparable as different studies use different measures, of different things, at different time points."\[43\]
- The headline 17-year figure is a convergence of incompatible endpoints.\[44\] The lesson for "three clocks" is to define each clock precisely before comparing them.

**Formalization lag (from targeted follow-up research)**

| Result | Informal posting | Formalization complete | Lag |
|---|---|---|---|
| PFR / Marton (Gowers–Green–Manners–Tao, Lean 4) | arXiv 9 Nov 2023 | sorry-free 5 Dec 2023 | ~3–4 weeks |
| Exponential Ramsey (Mehta, Lean 3) | arXiv 16 Mar 2023 | ~6 months later; ~5 months of work, ~20k lines | ~5–6 months |
| Exponential Ramsey (Paulson, Isabelle AFP) | 16 Mar 2023 | AFP entry Sep 2024 | ~18 months |
| Liquid Tensor Experiment | challenge 5 Dec 2020 | 14 Jul 2022 | ~19 months |
| Bloom unit fractions | 2021 | "within a year" | <1 year |
| Cap set (Ellenberg–Gijswijt) | 2016 | 2019 | ~3 years |
| Four Colour Theorem | 1976 | 2005 (Coq) | ~29 years |
| Kepler / Flyspeck | — | 2003 → ~2014 | 11-year project |

Notes on these sources:
- The PFR paper itself says the formalization was "completed in just three weeks (and, in particular, before this paper was submitted for publication)."\[45\]
- Tao's AMS Notices piece (January 2025) gives "about 20 collaborators," while Quanta reported "25 volunteers"; the counts conflict.\[46\]\[47\]
- Mehta's Xena post is titled "Formalising modern research mathematics in real time."\[48\]
- Anthropic reports that Claude formalized Fermat's Last Theorem in 11 days, "13 million lines of Lean," which would complete Wiedijk's 100-theorem list.\[49\]\[50\] This is a vendor announcement. Wiedijk's page in my snapshot still showed "99%," with HOL Light 95, Isabelle 92 and Lean 82.\[51\]\[52\]
- I found **no peer-reviewed study of "theorem age at formalization."** The only systematic attempt is an unvetted one-commit GitHub project, "Strata of Mathematics." It dates 250 mathlib-linked famous theorems and reports that "mathlib formalized the shallow theorems first." Its formalization dates are only month-level upper bounds.\[53\]
- Mathlib upstreaming adds its own lag. A 2026 formalization paper notes that LLM-driven pull-request surges mean "it may take a long time for an upstreaming PR to be merged."\[54\]

**Pitfalls that apply directly to your dataset**
- *Right-censoring:* papers never referenced in a note are not "infinite lag." They are censored at the snapshot date, so use Kaplan–Meier, not means.
- *Backfill and late entry:* Shi et al., "When Collaborative Maintenance Falls Short: The Persistence of Retracted Papers on Wikipedia" (arXiv 2509.18403), defines the at-risk start as "the later of two dates: the paper's official retraction date or the date the citation was first added." By analogy, start your "time-to-first-note" clock at max(publication date, git first-added date). Otherwise a bulk import of 1,000 historical papers on one day creates a spurious vertical stripe of lags.
- *Left truncation:* an MDPI study shows how restricting the observation window distorts KM curves. Events before the window "[are] not captured," which "raises the survival function."\[55\] The project's own start date is your window start.
- *Clock definition:* following Morris et al., publish exact definitions. For example: publication = earliest of arXiv v1 or journal date; seen = git first-added; referenced = first note with a refs/mentions link.

### 4. Provenance of formalization and claim-status transitions

**Formal-status visual grammars already exist**
- Patrick Massot's **leanblueprint** dependency graph uses this legend:
  - boxes = definitions, ellipses = theorems
  - blue border = statement ready to formalize; orange border = not ready
  - green border = statement formalized; green background = proof formalized
  - dark green (#1CAC78) = "fully proved" (the proof and all ancestors)\[56\]\[57\]\[58\]\[59\]
  - Status is derived from `\leanok`, `\uses{}` and `\notready` annotations.
  - Tao's PFR tour explains that a node "blue with a green border" means "the statement has been formalized, and the proof is ready to be formalized also."\[60\]
- The **Equational Theories Project** (arXiv 2512.07087) settled all 22,028,942 implications among 4,694 magma laws.\[61\] Its dashboard classifies each as "explicitly true / implicitly true / explicitly false / implicitly false / no proof." *Explicit* means a Lean proof exists; *implicit* means it is derived by transitive closure.\[62\] A generating set of 10,657 positive implications established the whole graph, and the project built a custom visualization tool, Graphiti, for Hasse diagrams.\[63\] The explicit/implicit split maps directly onto your `lean-checked` vs. "follows from checked results" distinction.
- **DeepMind formal-conjectures** currently shows "5107 Statements, 1909 Open, 3198 Solved, 1250 Formally proved."\[64\] It tags declarations with attributes such as `@[category research open]` and `@[category research solved]`.\[65\] It now uses an attribute linking to an external proof, e.g. `formal_proof using lean4 at "https://palomar-registry.org/…"`. \[66\] That machine-readable provenance link is something your `formalized_by` links could mirror.
- **Wiedijk's "Formalizing 100 Theorems"** gives per-system counts but no per-theorem dates.\[67\] Metamath's version does give dates, e.g. "sqr2irr, by Norman Megill, 2001-08-20".\[68\] Mathlib's docs/100.yaml and 1000.yaml plus git history would let you date Lean entries.\[53\]
- **erdosproblems.com** had, per secondary coverage, 565 solved and 652 open problems as of August 2026.\[69\] It is the canonical public example of open→solved transitions with forum-documented provenance.

**General provenance tooling**
- W3C PROV (PROV-DM/PROV-O) is the standard model: entities, activities and agents linked by relations such as wasGeneratedBy and wasAttributedTo.
- Prov Viewer (Kohwalter et al., IPAW 2016) offers graph exploration with zooming, filtering and coloring.\[70\]
- PROV-O-Viz "leverages Sankey Diagrams to reflect the flow of information through activities."\[71\] That is a direct precedent for your status-flow Sankey.
- ProvAbs addresses abstracting large provenance graphs to the right granularity.\[72\]
- A DLR VISSOFT 2021 dashboard visualizes software-development provenance as PROV graphs with node timelines.\[73\]

**Claim-lifecycle precedents in the 2026 AI-math ecosystem**
- Minerval.ai records dated "Steward readings" of individual claims, e.g. "asserts without evidence, read whole."
- whataifound.org grades AI findings ("Already known," "Retrieval").
- MathWorld's bounded-gaps table records "disclosed AI role" and "reported verification and scope."\[11\]\[36\]\[74\]
- All three are claim-status ledgers. None shows *transitions* over time as a flow, which is your opening.
- I found no quantitative operationalization of Lakatos's *Proofs and Refutations* during this run. Treat claimed→refuted→repaired cycles as your own construct.

## Recommendations

**1. Constant genealogy, built as a small-multiples step chart with three panels: density exponent γ (linear y, 0→1), cycle bound (log y), verification limit (log₂ y).**
- *Encodings:*
  - post-step lines (`step-after`) for the accepted frontier
  - marker shape by `trust`: filled circle = refereed, hollow = preprint, diamond = lean-checked, cross = ai-written/lean-claimed
  - colour by `status` (proved vs. claimed vs. conditional)
  - dashed segments for conditional results, e.g. "assuming 2^68"
  - a ceiling line at γ = 1, the target
- *Dependency edges:* draw thin connectors from each verification-limit step to the cycle-bound step it enabled, following ANTEDB's "relations" idea.
- *Dual date marks:* for each improvement, plot publication date and Lean-ledger landing date as a horizontal "formalization whisker." The gap is your formalization lag.
- *Annotations:* label each step with author–year. Show AI claims above the frontier as off-line points with "not peer reviewed" badges, as MathWorld does.
- *Derived panel:* increment size vs. record index (log scale), to test the Miller–Ben-Naim and speedrun diminishing-returns pattern.
- *Data needed:* atlas "estimates" records with numeric value, units and direction fields, which may need adding; `trust`; `status`; `date`; `formalized_by` links; Lean ledger dates.

**2. Rediscovery timeline, built as a dumbbell (lollipop) chart.**
- One row per "known as" idea, with:
  - a dot at the project note date
  - a dot at the date prior art was found by the project
  - a tick at the prior art's own publication date
- Colour by category, reusing Aletheia's taxonomy: independent rediscovery, literature identification, or novel (no prior art found as of snapshot), with the last always labelled "as of date" in light of the #728 caveat.
- Sort by reinvention lag. Add a marginal histogram, and a Kaplan–Meier curve for "time until prior art found," censoring ideas still believed novel.
- *Metrics:*
  - rediscovery rate = ideas with prior art ÷ ideas logged
  - median time-to-recognition-of-prior-art
  - "age gap" = note date − prior-art publication date, which shows how old the reinvented knowledge was
- *Optional twin detection inside the corpus:* apply Bikard-style adjacent co-citation, or embedding nearest-neighbours as in the EDM paper, to find paper pairs in your 2,790-paper corpus that are probable Collatz multiples. Many crank "proofs" will cluster as near-duplicates.
- *Pitfall:* log failed literature searches, too. Otherwise you inherit the survivor bias Tao warned about.

**3. Three clocks, built from three coordinated views.**
- (a) A scatter of publication date (x) vs. first-seen date (y) with the y=x diagonal. Bulk imports appear as horizontal bands, which you should annotate explicitly as "backfill."
- (b) Kaplan–Meier curves for time-to-first-note, measured from max(pub, first-seen) and censored at the snapshot date. Stratify by `trust` or `source` (arXiv vs. HAL vs. citation-hop) and mark the median.
- (c) A ridgeline or strip plot of seen→referenced lag by year of first-seen, to show whether the project is speeding up.
- Exclude or separately colour the initial seed import. Use git first-added dates, not record `date`, for the "seen" clock.

**4. Formalization provenance and status flows, built in two complementary views.**
- (a) A per-theorem provenance timeline with swimlanes for literature (papers), notes, Lean, and people. Nodes come from `refs`, `formalizes`/`formalized_by`, `mentions` and `bridges` links, laid out on a date axis. Use leanblueprint colours for formal status so Lean users can read it instantly. Export as PROV-JSON so it can open in Prov Viewer.
- (b) An alluvial/Sankey diagram of status transitions between nightly snapshots: claimed → lean-claimed → lean-checked; open → proved/disproved/conditional. Columns are snapshot dates (monthly) and ribbons are record counts.
  - Add an ETP-style "explicit vs. implicit" split, where implicit means implied by checked results.
  - Show "regressions" (e.g., lean-claimed → claimed after a failed check, or proved → disputed) as red back-flows. That is your Lakatos layer.
  - This requires diffing snapshots, so start archiving nightly per-record `status`/`trust` history now if you are not already. Without it the Sankey can only be reconstructed from git.

## Verdict on Novelty

- **Constant genealogy: moderately novel.** Record tables are commonplace (Polymath8, MathWorld, ANTEDB, curated timelines). What is new is combining three things in one chart: trust-tier encoding, inter-bound dependency edges, and formalization-date whiskers. MathWorld's 2026 "disclosed AI role" table shows the need is recognized but not yet visualized.
- **Rediscovery timeline: highly novel.** Multiples research measures between-team twins, and AI-math audits classify rediscoveries. I found no measurement of a project's own reinvention-to-recognition lag.
- **Three clocks: low-to-moderate novelty.** The methods are standard (first-citation survival analysis). The new part is the project-side "seen" and "referenced" clocks, and the backfill correction is where most of the value lies.
- **Formalization provenance and status flows: low novelty as visual form, useful in combination.** Blueprints, the ETP dashboard and PROV-O-Viz Sankeys cover the pieces. Joining literature, notes, people and Lean into one dated provenance view, and showing status regressions, is less common.

## Adjacent Ideas Worth Adding

- **A "bound dependency graph" panel.** Hercher's cycle bounds are explicit functions of the verification limit. Plotting "what the cycle bound would be at verification limit X," with Barina's dated steps marked, turns a computing log into a mathematics chart.
- **An AI-claim audit ledger.** Mirror whataifound/Minerval-style grades on your `ai-written` records (already known / retrieval / independent rediscovery / novel / refuted) and show grade transitions over time.
- **A staleness monitor.** Flag records or notes that cite a superseded record value, such as an out-of-date verification limit. AI-written encyclopedias are already propagating stale Collatz limits.
- **A "frontier distance" view for the approach atlas.** For each sufficient condition, show how far the current best estimate is from what the condition requires, like γ's distance to 1. This is the Collatz analogue of the gap between upper and lower bounds.

## Caveats

- Several 2026 items (AI x^0.90 and positive-density Collatz claims, the FLT formalization, GPT-attributed bounded-gaps bounds) come from vendor announcements, GitHub repositories or aggregators and are not peer reviewed. Chart them as claims.
- Some values in your agent's proposed sequences (x^0.3, Sinai, 0.8892, cycle values 17 and 68) were not confirmed in the sources reviewed here.
- Formalization-lag figures come from individual project reports. PFR's contributor count differs by source ("about 20" vs. "25").\[46\]\[47\]
- No systematic dataset of theorem age at formalization exists beyond an unvetted hobby repository.

## Sources

1. [Equidistribution of Syracuse random variables and density of Collatz preimages](https://tagteam.harvard.edu/hub_feeds/3899/feed_items/2604039)
2. [Minerval · an open repository of claims](https://minerval.ai/claims/a58aff8b-659f-456c-850c-424e1f004651)
3. [GitHub - msharpe248/collatz: Machine-verified results on the 3x+1 problem (Lean 4): density exponent 0.8676 beating the 2003 Krasikov-Lagarias record, no-go theorems, the word-complexity ladder · GitHub](https://github.com/msharpe248/collatz)
4. [Collatz positive-density convergence, AI-developed, Lean-checked](https://postcutoff.com/e/2026-09-06-collatz-positive-density-log-time-mazur-codex/)
5. [23 11 Article 23.3.5 Journal of Integer Sequences, Vol. 26 (2023), 2 3 6 1 47](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)
6. [arXiv:2201.00406v3 \[math.NT\] 4 Apr 2023 There are no Collatz m-Cycles with m](https://arxiv.org/pdf/2201.00406)
7. [Round 1 contributions: 186-billion cycle bound, Monks, DeepMind statement, fast certificate by bohemian-miser · Pull Request #43 · bohemian-miser/solve-collatz · GitHub](https://github.com/bohemian-miser/solve-collatz/pull/43)
8. [The "bounded gaps between primes" Polymath project - a retrospective](https://arxiv.org/pdf/1409.8361)
9. [Bounded gaps between primes (Polymath8)](https://terrytao.wordpress.com/2013/06/30/bounded-gaps-between-primes-polymath8-a-progress-report/)
10. [New bounds on gaps between primes](https://math.mit.edu/~drew/PrimeGaps.pdf)
11. [Bounded Gaps Between Primes -- from Wolfram MathWorld](https://mathworld.wolfram.com/BoundedGapsBetweenPrimes.html)
12. [The frontiers of mathematics](https://www.jasonwillems.com/sites/math-frontiers/)
13. [New exponent pairs, zero density estimates, and zero additive energy estimates: a systematic approach](https://arxiv.org/pdf/2501.16779)
14. [New exponent pairs, zero density estimates, and zero additive energy estimates: a systematic approach](https://arxiv.org/html/2501.16779)
15. [\[2501.16779\] New exponent pairs, zero density estimates, and zero additive energy estimates: a systematic approach](https://arxiv.org/abs/2501.16779)
16. [Improving Analytic Constants via Interpretable AI-Guided Lean Proof Refinement](https://arxiv.org/pdf/2611.10961)
17. [(PDF) How predictable is technological progress?](https://www.researchgate.net/publication/272521896_How_predictable_is_technological_progress)
18. [Systems and methods to estimate rate of improvement for all technologies](https://image-ppubs.uspto.gov/dirsearch-public/print/downloadPdf/12099572)
19. [arXiv:1308.4180v1 \[cond-mat.stat-mech\] 19 Aug 2013 Scaling Exponent for](https://arxiv.org/pdf/1308.4180)
20. [(PDF) Power Law Trends in Speedrunning and Machine Learning](https://www.researchgate.net/publication/370152916_Power_Law_Trends_in_Speedrunning_and_Machine_Learning)
21. [A Metastudy of Algorithm Lower Bounds by Emily Liu](https://dspace.mit.edu/bitstream/handle/1721.1/140013/Liu-emiliu-meng-eecs-2021-thesis.pdf?sequence=1&isAllowed=y)
22. [Punctuated Equilibria in Artificial Intelligence: The Institutional Scaling Law and the Speciation of Sovereign AI](https://arxiv.org/pdf/2603.14664)
23. [Robert K. Merton and Innovation-Related Topics: Three Theoretical Ideas](https://papers.academic-conferences.org/index.php/ecie/article/download/2563/2484/10278)
24. [Multiple discovery - Wikiwand](https://www.wikiwand.com/en/Multiple_discovery)
25. [Multiples, poisson distributions, and chance: An analysis of the Brannigan-Wanner model](https://link.springer.com/article/10.1007/BF02017236)
26. [Abstracts 1-199 » Dean Keith Simonton, PhD](https://simonton.faculty.ucdavis.edu/research/abstracts/abs1/)
27. [Is Science Inevitable?](https://arxiv.org/pdf/2502.06190)
28. [(PDF) Is Science Inevitable?](https://www.researchgate.net/publication/388883492_Is_Science_Inevitable)
29. [The Bikard Twins FIVES Data by Michaël Bikard Assistant Professor of Strategy](http://five.dartmouth.edu/datafiles/FIVES_Documentation_Bikard_Twins_Data.pdf)
30. [Idea twins: Simultaneous discoveries as a research tool - vLex United States - vLex](https://law-journals-books.vlex.com/vid/idea-twins-simultaneous-discoveries-855606940)
31. [NBER WORKING PAPER SERIES CASSATTS IN THE ATTIC Marlène Koffi Matt Marx Working](https://www.nber.org/system/files/working_papers/w31316/w31316.pdf)
32. [Uncovering simultaneous breakthroughs with a robust measure of disruptiveness](https://arxiv.org/pdf/2502.16845)
33. [Uncovering simultaneous breakthroughs with a robust measure of disruptiveness](https://www.science.org/doi/10.1126/sciadv.adx3420)
34. [Item - Uncovering simultaneous breakthroughs with a robust measure of disruptiveness - figshare - Figshare](https://figshare.com/s/c6b0303cfeb549d742c0)
35. [How common is independent discovery? · New Things Under the Sun](https://www.newthingsunderthesun.com/pub/hwscc9mi/release/3)
36. [GPT-5 "solved 10 Erdős problems": it located existing solutions: graded Already known](https://whataifound.org/finding/2025-10-19-gpt5-erdos-retrieval)
37. [AI Solved an Erdős Problem. Sort Of.](https://aihola.com/article/gpt-5-2-erdos-problem-728-ai-math)
38. [Semi-Autonomous Mathematics Discovery with Gemini: A Case Study on the Erd\\H{o}s Problems](https://arxiv.org/pdf/2601.22401)
39. [Resolution of Erd\\H{o}s Problem #728: a writeup of Aristotle's Lean proof](https://arxiv.org/pdf/2601.07421)
40. [Kuleuven](https://lirias.kuleuven.be/server/api/core/bitstreams/067a8369-930a-46c2-b646-b318e895e4e7/content)
41. [FROM ZERO TO ONE: A PERSPECTIVE ON CITING 1](https://yingding.ischool.utexas.edu/Publication/JASIST-Yong-2019.pdf)
42. [The final publication is available at Springer via](https://lirias.kuleuven.be/retrieve/067a8369-930a-46c2-b646-b318e895e4e7)
43. [\[PDF\] The answer is 17 years, what is the question: understanding time lags in translational research](https://www.semanticscholar.org/paper/The-answer-is-17-years,-what-is-the-question:-time-Morris-Wooding/4be7607e3a8b61dfec064dc1aa89fd3ddcb255c9)
44. [The answer is 17 years, what is the question: understanding time lags in translational research - Zoë Slote Morris, Steven Wooding, Jonathan Grant, 2011](https://journals.sagepub.com/doi/10.1258/jrsm.2011.110180)
45. [arXiv:2311.05762v2 \[math.NT\] 12 Dec 2023 ON A CONJECTURE OF MARTON W. T.](https://arxiv.org/pdf/2311.05762)
46. [‘A-Team’ of Math Proves a Critical Link Between Addition and Sets](https://www.quantamagazine.org/a-team-of-math-proves-a-critical-link-between-addition-and-sets-20231206/)
47. [AMS :: Notices of the American Mathematical Society](https://www.ams.org/journals/notices/202501/noti3041/noti3041.html)
48. [Formalising modern research mathematics in real time](https://xenaproject.wordpress.com/2023/11/04/formalising-modern-research-mathematics-in-real-time/)
49. [Xena](https://xenaproject.wordpress.com/)
50. [Formalizing Fermat's Last Theorem \\ Anthropic](https://www.anthropic.com/research/formalizing-fermats-last-theorem)
51. [Formalizing 100 Theorems](http://www.cs.ru.nl/F.Wiedijk/100/)
52. [Formalizing 100 Theorems](http://www.cs.ru.nl/F.Wiedijk/100/index.html)
53. [GitHub - ralegionc/strata-of-mathematics: Do newer theorems stand on more mathematics? Statement depth of 250 famous theorems in Lean's mathlib against their discovery year. · GitHub](https://github.com/ralegionc/strata-of-mathematics)
54. [A Lean formalisation of the disproof of Ramaekers's conjecture](https://arxiv.org/pdf/2610.16323)
55. [Bias in Citation Visibility: Temporal Dynamics and the Unequal Life Cycle of Academic Articles—Evidence from SME and Internationalization Research](https://www.mdpi.com/2304-6775/13/4/62)
56. [GitHub - PatrickMassot/leanblueprint: plasTeX plugin to build formalization blueprints. · GitHub](https://github.com/PatrickMassot/leanblueprint)
57. [leanblueprint/leanblueprint/Packages/blueprint.py at master · PatrickMassot/leanblueprint · GitHub](https://github.com/PatrickMassot/leanblueprint/blob/master/leanblueprint/Packages/blueprint.py)
58. [Dependency graph](https://leanprover-community.github.io/flt-regular/blueprint/dep_graph_document.html)
59. [Dependency graph](https://leanprover-community.github.io/sphere-eversion/blueprint/dep_graph_document.html)
60. [TagTeam :: Formalizing the proof of PFR in Lean4 using Blueprint: a short tour - What's new - Online Mathematical Communication](https://tagteam.harvard.edu/hub_feeds/3899/feed_items/9040961)
61. [\[2512.07087\] The Equational Theories Project: Advancing Collaborative Mathematical Research at Scale](https://arxiv.org/abs/2512.07087)
62. [Equational Theories Project](https://teorth.github.io/equational_theories/dashboard/)
63. [The Equational Theories Project: Advancing Collaborative Mathematical](https://arxiv.org/pdf/2512.07087v2)
64. [Formal Conjectures](https://google-deepmind.github.io/formal-conjectures/)
65. [formal-conjectures/FormalConjectures/ErdosProblems/579.lean at main · google-deepmind/formal-conjectures · GitHub](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/579.lean)
66. [formal-conjectures/FormalConjectures/ErdosProblems/21.lean at main · google-deepmind/formal-conjectures · GitHub](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/21.lean)
67. [100 theorems in Lean](https://leanprover-community.github.io/lean3/100.html)
68. [Metamath A Computer Language for Mathematical Proofs Norman Megill with](https://us.metamath.org/downloads/metamath.pdf)
69. [Erdős Problems Fall to AI — and the Debate Over the Death of Mathematics](https://history.itlibra.com/en/events/erdos-problems-ai-2026)
70. [Prov Viewer: A Graph-Based Visualization Tool for Interactive Exploration of Provenance Data](https://link.springer.com/chapter/10.1007/978-3-319-40593-3_6)
71. [(PDF) Prov Viewer: A Graph-Based Visualization Tool for Interactive Exploration of Provenance Data](https://www.researchgate.net/publication/303790831_Prov_Viewer_A_Graph-Based_Visualization_Tool_for_Interactive_Exploration_of_Provenance_Data)
72. [ProvAbs: model, policy, and tooling for abstracting PROV graphs](https://arxiv.org/pdf/1406.1998)
73. [An Interactive Dashboard for Visualizing the](https://elib.dlr.de/146487/1/VISSOFT2021__Tool_Demo___Visualization_of_Software_Development_Provenance.pdf)
74. [https://terrytao.wordpress.com/2019/09/10/almost-all-collatz-orbits-attain-al… · Minerval](https://minerval.ai/sources/6fb1d439-851b-4f3e-9b25-2893f272c0b7)
