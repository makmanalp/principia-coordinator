# Contacts list 2: recent, close-in-area authors the project actually uses (Sorbet67, 14 Dec 2026)

Public professional identity only (names, affiliations as OpenAlex lists them, paper links). No emails or phones were looked for; nobody was contacted. Names already on list 1 (n-fdee201d62) are excluded: Lagarias, Applegate, Yolcu, Heule, Aaronson, Zantema, Endrullis, Barina, Hercher, Krasikov, Monks, Andaloro, Tao, Kontorovich, Wirsching, Sultanow, Petojevic, Tamura, Konieczny. Where they matter here I say "already on list 1".

Read this first: most of the closest-in-area work from 2026 is **unrefereed Zenodo/SSRN/HAL output, much of it AI-assisted** (several authors say so in their own abstracts). I have not hidden that; each entry carries a caveat. Affiliations are blank where OpenAlex has none (independent researchers, or just not recorded). Scores are from `rank.py`; entry order is the score order adjusted by hand (see "how ranked"). "Rank" = position in `ranked.tsv` (401 names scored).


## REVISION (coordinator correction): ranking driven by which of OUR notes cite them

New main signal, computed by `notew.py` (stdlib; output `notew.tsv`): for each of the 614 notes by @mali in log/notes_cache, find which corpus authors it cites (surname as a whole word, or an arXiv/Zenodo id of one of their papers). Note weight = (1 + number of distinct other notes, any author, that mention its id) x 2 if it is a new-direction note (the ids n-28cdc08346, n-1971837c92, n-5899ec0961, n-8f54b86d82, n-0d64d9786b, n-864fbe9298, or a title matching finite-certification / equal-time / unequal-time / pair coalescence / coefficient-blind / null-set / tile / E8 / consecutive). Author score = sum of weights of notes that cite them. PageRank is now a minor term. The recency, closeness and respond-likelihood adjustments follow as before and are done by hand. Caveats: the text match is crude (see false positives below), I counted note-to-note citations from the local cache (not `--cited-by`, which needs one request per note), and Rosetta rows were not added to this score.

**False positives removed:** Kraft (Kraft inequality, not Benjamin Kraft), Levy (Levy 0-1 law, not Dan Levy), Bernstein (Bernstein-Lagarias conjugacy map is by Daniel J. Bernstein, a very famous name, penalised anyway); Terras, Korec, Simons, de Weger, Matthews, Garner, Znam, Allouche are classical or senior authors, penalised or near-miss.

### Revised order (note score = sum of citing-note weights; the notes that drive it)
| # | Person | Note score | Driving notes (weight:id) | Graph view |
|---|---|---|---|---|
| 1 | D. Leen | 103 | 18:n-4a703cfe73 (audit of Leen pair estimate behind the E8 angular target); 14:n-856c14c67c (density inputs of E8/E4 criteria); 10:n-d9af3d2599 (last line as one relation chain); also n-fd2ca7adb0 | <!-- kg:link leen -->[#author-leen](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-leen)<!-- /kg:link --> |
| 2 | M. Inselmann | 41 | 14:n-856c14c67c; 7:n-e98a7ae973 and 7:n-016d6fa415 (two-branch notes on first-entry sums and short-shift overlap); n-99928fe75d | <!-- kg:link inselmann -->[#author-inselmann](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-inselmann)<!-- /kg:link --> |
| 3 | R. Burson | 37 | 10:n-82c74555bf (moonshot literature leads); 7:n-c732f02d23 (Rozier-Terracol vs stay-up set; Burson odd link = tower jump); 6:n-2d98a48ea9 | <!-- kg:link burson -->[#author-burson](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-burson)<!-- /kg:link --> |
| 4 | O. J. Said Duran | 28 | 10:n-d9af3d2599; 5:n-e5b08b0da2 (find the missing step, last line); 5:n-2d7e267995 (literature for the pair form) | <!-- kg:link said-duran -->[#author-said-duran](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-said-duran)<!-- /kg:link --> |
| 5 | I. A. Shaik | 24 | 14:n-856c14c67c (density inputs of E8/E4 criteria, audited, reliability concerns); 4:n-ff874d07b3; 3:n-a3930d1634 (Palomar/AI-repo density entries) | <!-- kg:link shaik -->[#author-shaik](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-shaik)<!-- /kg:link --> |
| 6 | O. Rozier and C. Terracol | 15 each | 7:n-c732f02d23; 5:n-2d7e267995; 3:n-e0d7744c9e | <!-- kg:link rozier -->[#author-rozier](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-rozier)<!-- /kg:link --> / <!-- kg:link terracol -->[#author-terracol](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-terracol)<!-- /kg:link --> |
| 7 | T. B. Hughes | 15 | 4:n-ff874d07b3 (Tao template, Ouroboros Lean statement read); 4:n-67198ddf7b (cheap-tests matrix); 4:n-4f5997e988 | <!-- kg:link hughes -->[#author-hughes](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-hughes)<!-- /kg:link --> |
| 8 | M. C. Siegel | 14 | 6:n-c7c5d8d2a5 (blind survey background); 4:n-ff874d07b3; 4:n-4f5997e988 | <!-- kg:link siegel -->[#author-siegel](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-siegel)<!-- /kg:link --> |
| 9 | M. D. LaDue | 14 | 10:n-82c74555bf; 2:n-cf425f0e2c (Novgorodtsev merge clock); 2:n-7c67ce546c (Rosetta) | <!-- kg:link ladue -->[#author-ladue](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-ladue)<!-- /kg:link --> |
| 10 | M. Elia and A. Tucker | 14 | 6:n-2d98a48ea9; 5:n-2d7e267995; 3:n-844de3bbf2 (link game with back-traced helpers); older (2015) authors | <!-- kg:link elia -->[#author-elia](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-elia)<!-- /kg:link --> / <!-- kg:link tucker -->[#author-tucker](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-tucker)<!-- /kg:link --> |
| 11 | Greenfeld / Madrid / Concalves (GGM) | 13 / 13 / 7 | 6:n-c7c5d8d2a5; 4:n-ff874d07b3; 3:n-e0d7744c9e | <!-- kg:link greenfeld -->[#author-greenfeld](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-greenfeld)<!-- /kg:link --> / <!-- kg:link madrid -->[#author-madrid](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-madrid)<!-- /kg:link --> / <!-- kg:link goncalves -->[#author-goncalves](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-goncalves)<!-- /kg:link --> |
| 12 | R. Tavares | 11 | 7:n-ff83474539 (M_e certificates, one-paid-step leaves); 2:n-ef9e64f9df (literature 4, divergence-only); 2:n-e0c3a12221 | <!-- kg:link tavares -->[#author-tavares](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-tavares)<!-- /kg:link --> |
| 13 | E. Y. Chang | 7 | 5:n-5cb23ea59a (never-closing classes vs classical); 2:n-ef9e64f9df | <!-- kg:link chang -->[#author-chang](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-chang)<!-- /kg:link --> |
| 14 | A. Kolpakov | 7 (low: his E8/tile-board work sits mostly in notes by others, not by @mali) | 7:n-ee970685a3 ((3;2,5) interval-free route, word certificates); E8 thread n-252b9f5e53, n-316886afa7 (Rosetta rows) | <!-- kg:link kolpakov -->no link: no project note cites them<!-- /kg:link --> |
| 15 | A. Novgorodtsev | 6 | 2:n-cf425f0e2c; 2:n-7c67ce546c; 2:n-1affc28fb0 | <!-- kg:link novgorodtsev -->[#author-novgorodtsev](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-novgorodtsev)<!-- /kg:link --> |
| 16 | E. Merle | 4 | 4:n-7abdb27147 (classical cycle results vs ledger); notes by others mention him more (38 notes) | <!-- kg:link merle -->[#author-merle](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-merle)<!-- /kg:link --> |
Authors below note-score 5 who stay on the list for closeness and respond-likelihood rather than note use: H. Nashida (finite-certificate barriers; n-cf425f0e2c), O. Vasilyev, Alon-Behajaina-Paran, M. Carelli, T. Stérin, J. Redero, B. Lee, B. Honarvar, Dhiman-Pandey (entries below).

**Effect of the correction.** Leen stays first (score doubles his lead). Inselmann, Burson, Said Duran and Shaik rise; Burson moves from 21 to 3, and note use now favours the pair-form, E8 density and Tao-template notes over the 2-adic geometry authors. Entries 1 to 23 below keep their original numbering and text; use this table for order. The notes driving Said Duran, Leen and Burson are the pair-form notes (n-2d7e267995, n-d9af3d2599), which is the direction the coordinator flagged as new (pair coalescence, equal- vs unequal-time meetings). For the finite-certification obstruction (n-5899ec0961) and consecutive/coefficient-blind notes (n-1971837c92) no corpus author scored high: they cite almost no external papers except Leen and Duran (consecutive) and Nashida/Yolcu (certificates). Check: n-28cdc08346 and n-1971837c92 do not appear in the top driving notes of anyone.

---
---

## The list

### 1. David Leen (independent; no affiliation public) — score 16.4, rank 1 of 401
- **In the graph.** <!-- kg:line leen -->David Leen: 7 papers · cited in 168 project notes · 6 Lean files · 30 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-leen<!-- /kg:line -->
- **Works.** "Exact rates in Collatz synchronization", Zenodo 10.5281/zenodo.23268750 (2026), https://doi.org/10.5281/zenodo.23268750 . "Quantitative synchronization of Collatz trajectories", Zenodo 10.5281/zenodo.23268755. "Late synchronization and the geometry of Collatz families", 10.5281/zenodo.23268752. Also "Gao's dyadic density-one coalescence conjecture", 10.5281/zenodo.23268761.
- **Our use.** Pair coalescence and absorption: the pair chain row and the a.e.-absorption row of docs/ROSETTA.md (Leen cited as the Same-status source); canonical pair process, k^(-1/2) survival rate (work/lit-nullset/LIT.md items 1 and 4). Mentioned in about 58 cached notes; e.g. n-4a703cfe73 (Leen pair estimate behind the E8 angular target), n-fd2ca7adb0 (Leen's family partition law and capacity for the H1 pair states).
- **Why likely to respond.** The most-used recent author we have, working on exactly our pair-walk question, and he is already tracking Said Duran's and others' parallel results (his Gao paper credits Duran). Small independent community.
- **Caveat.** Unrefereed; states AI assistance; Lean parts not public (LIT.md item 1). Treat as a strong source to be checked, not a settled one.

### 2. Omar Javier Said Duran (no affiliation public) — 12.0, rank 10
- **In the graph.** <!-- kg:line said-duran -->Omar Javier Said Duran: 4 papers · cited in 19 project notes · 2 Lean files · 10 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-said-duran<!-- /kg:line -->
- **Works.** "Consecutive integers coalesce with density one under the Collatz map: a formally verified proof of a conjecture of Gao", Zenodo 10.5281/zenodo.23003523 (2026). "Balanced merging of consecutive integers under the maps (qx+r)/2", 10.5281/zenodo.25061680. "A formally verified balance criterion for Gao's question...", 10.5281/zenodo.25058808.
- **Our use.** Consecutive-integer comparisons and pair coalescence, with Lean: the "a.e. absorption of the pair chain" Rosetta row; n-2d7e267995 (literature for the pair form), the `Merged` rows. Leen credits him with the first public proof of Gao's density-one statement.
- **Why likely to respond.** Closest match to "consecutive integers plus Lean", prolific in 2026, writes about balanced merging in the (qx+r)/2 family (our worlds).
- **Caveat.** Zenodo only, no refereed version; formal-verification claims should be checked in the repo before leaning on them; may be AI-assisted (the Lean claims are the selling point, read the statement).

### 3. Olivier Rozier and Claude Terracol (independent researchers; no affiliation recorded) — 12.9, rank 3
- **In the graph.** <!-- kg:line rozier -->Olivier Rozier: 3 papers · cited in 24 project notes · 2 Lean files · 12 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-rozier<!-- /kg:line -->
- **In the graph.** <!-- kg:line terracol -->Claude Terracol: 1 paper · cited in 22 project notes · 2 Lean files · 11 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-terracol<!-- /kg:line -->
- **Works.** Rozier, Terracol, "Paradoxical behavior in Collatz sequences", Discrete Math. (2026), arXiv:2502.00948. Rozier, "Parity Sequences of the 3x+1 Map on the 2-adic Integers and Euclidean Embedding", arXiv:1805.00133. Rozier, "The 3x+1 problem: a lower bound hypothesis", Funct. Approx. Comment. Math. (2017), https://doi.org/10.7169/facm/1583 .
- **Our use.** 2-adic conjugacy of the parity map and stay-up sets: n-c732f02d23 (close reading of Rozier-Terracol paradoxical sequences vs our stay-up set S); also cited in n-e0d7744c9e (literature map). Matches the project's 2-adic residue-class and parity-vector viewpoint.
- **Why likely to respond.** Refereed, recent, narrow and non-famous, long-term in this exact corner.
- **Caveat.** Independent authors; I did not verify the paper's relation to our stay-up set beyond n-c732f02d23's reading.

### 4. Maxwell C. Siegel (University of Southern California per OpenAlex) — 12.7, rank 5
- **In the graph.** <!-- kg:line siegel -->Maxwell C. Siegel: 2 papers · cited in 4 project notes · 7 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-siegel<!-- /kg:line -->
- **Works.** "(p,q)-adic Analysis and the Collatz Conjecture", arXiv:2412.02902 (2024). "The Collatz Conjecture & Non-Archimedean Spectral Theory, Part II", Part I arXiv:2007.15936; Siegel and O'Dwyer, "Almost-Boundedness of Collatz-Type Maps on Number Rings via Archimedean Methods", arXiv:2609.33018 (2026); "The Hydra Map and Numen Formalisms", arXiv:2601.17030.
- **Our use.** Tao-style almost-all arguments and the p-adic side: n-ff874d07b3 (Tao's theorem as template, class X(p,Q)), n-4f5997e988; the world/transfer rows. His 2026 paper generalises Tao's almost-boundedness to p-Hydras over number rings, a clean external check on our world-transfer statement.
- **Why likely to respond.** Active academic with a dedicated Collatz programme, recent and pushing toward our setting.
- **Caveat.** Mostly arXiv preprints (Part II appeared in a journal); heavy machinery, so a reviewer would need to target a single statement.

### 5. Felipe Concalves, Rachel Greenfeld, José Madrid ("GGM"; affiliations not recorded) — Madrid 10.0, rank 18
- **In the graph.** <!-- kg:line goncalves -->Felipe Gonçalves: 1 paper · cited in 12 project notes · 4 Lean files · 20 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-goncalves<!-- /kg:line -->
- **In the graph.** <!-- kg:line greenfeld -->Rachel Greenfeld: 1 paper · cited in 12 project notes · 4 Lean files · 20 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-greenfeld<!-- /kg:line -->
- **In the graph.** <!-- kg:line madrid -->José Madrid: 1 paper · cited in 11 project notes · 4 Lean files · 6 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-madrid<!-- /kg:line -->
- **Work.** "Generalized Collatz maps with almost bounded orbits", Indiana Univ. Math. J. (2025), arXiv:2111.06170.
- **Our use.** Rosetta rows "Tao-type almost-all statement in world d" and "offset law of a forest/ray" (both Same, ref n-ff874d07b3). Notes: n-ff874d07b3, n-e0d7744c9e.
- **Why likely to respond.** Refereed; the exact generalisation (dividing by p, multiplying by q) our worlds need; harmonic-analysis authors who are not tied to Collatz reputations.
- **Caveat.** Rank score for Greenfeld is low (3.0) only because of an author-parsing quirk in the index ("Concalves" is a corpus spelling); check spelling and affiliation before any approach. Authors may consider the problem done.

### 6. Aleksei Novgorodtsev (no affiliation public) — 13.0, rank 2
- **In the graph.** <!-- kg:line novgorodtsev -->Aleksei Novgorodtsev: 1 paper · cited in 6 project notes · 2 Lean files · 3 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-novgorodtsev<!-- /kg:line -->
- **Work.** "Exact Synchronized Coalescence Clocks and Peak-Envelope Transfer for a Positive-Density Family of Consecutive Collatz Trajectories", Zenodo 10.5281/zenodo.21848912 (2026), https://doi.org/10.5281/zenodo.21848912 .
- **Our use.** "Merge clock" rows of Rosetta (Same); n-cf425f0e2c (merge clock and Yolcu-Aaronson-Heule rewriting vs our pumps); n-94514c1ab2. Extends LaDue's criterion into dyadic coordinates.
- **Why likely to respond.** One short paper, recent, directly the same criterion; likely happy to be asked.
- **Caveat.** Single unrefereed Zenodo item; no other output found, could be a pseudonym.

### 7. Hiroyuki Nashida (no affiliation public) — 12.3, rank 7
- **In the graph.** <!-- kg:line nashida -->Hiroyuki Nashida: 2 papers · cited in 20 project notes · 3 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-nashida<!-- /kg:line -->
- **Works.** "Expanding cycles are not enough: a dichotomy for termination certificates of generalized Collatz maps", Zenodo 10.5281/zenodo.23081447; "Dimension-free barriers for matrix interpretations of the Collatz rewriting system...", 10.5281/zenodo.23081491; "A power-saving bound, uniform in the endpoint, for Collatz orbits that stay above a fixed barrier", 10.5281/zenodo.22986670 (all 2026).
- **Our use.** Finite certificates and rewriting termination: the "matrix rule removal" Rosetta row (with Yolcu-Aaronson-Heule, list 1), "interpretation barriers"; also mirrored by Merle's "mirror barrier" paper. n-cf425f0e2c, n-3975e50522.
- **Why likely to respond.** Proves impossibility results, not claims of victory, which matches our barrier-first habit and the tone of our notes.
- **Caveat.** Unrefereed Zenodo; AI-assisted flag appears on neighbouring items by the same corpus detection (5 papers flagged, treat as likely).

### 8. Eric Merle (no affiliation public) — 11.3, rank 12
- **In the graph.** <!-- kg:line merle -->Eric Merle: cited by name in 40 project notes · 10 Lean files · 2 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-merle<!-- /kg:line -->
- **Works.** "A mirror barrier: without a lower bound, staged valuation certificates still cannot rule out cycles of the 3x+1 map", Zenodo 10.5281/zenodo.24059252 (2026); "One Obstruction, Three Faces: Merle Lean stack", 10.5281/zenodo.23498095 (Lean 4 formalisations of Halbeisen-Hungerbuhler 1997, Lagarias 1990 and others); "Minor errata to Halbeisen-Hungerbuhler (1997) and Lagarias (1990)...", Zenodo 2026.
- **Our use.** Lean formalisation of classical cycle facts; mentioned in about 38 notes (e.g. n-3b3d42b96d cycle words and Diophantine bounds, n-f05cd4f979). Complements list 1's note about auditing the Lean m-cycle repositories.
- **Why likely to respond.** Finds and reports errata in classical papers; a natural reviewer of our cycle-half Lean statements.
- **Caveat.** Zenodo only; two flagged as AI-assisted by abstract keywords; check repo before trusting the Lean stack.

### 9. Alexander Kolpakov (University of Texas at Austin per OpenAlex) — 12.6, rank 6
- **In the graph.** <!-- kg:line kolpakov -->Alexander Kolpakov: no graph view (papers only: no note cites his corpus papers; 'Kolpakov' in notes names project work by the platform users kolpakovale / kolpakovalexander, not checked to be him).<!-- /kg:line -->
- **Works.** Kolpakov, Al Jumas, Luo, "Phase Structure, Trajectory Entanglement, and the Origin of Bimodality in the Collatz Map", HAL (2026); Luo, Kolpakov, al-Jammas, "Ternary Residue Mixing and Natural Density Descent for the Collatz Map", SSRN (2026).
- **Our use.** The E8/theta direction: n-252b9f5e53, n-316886afa7 (E8 thread rows in Rosetta; the handle `kolpakovale` appears in the project). Notes mention him about 86 times. He is a geometry-and-computation mathematician, the natural reader for the theta-series side.
- **Why likely to respond.** Already visibly in the project's orbit (notes and the E8 thread); working on Collatz in 2026.
- **Caveat.** Check whether the platform account `kolpakovale` and this author are the same person before assuming so (I did not verify); the two papers are unrefereed preprints.

### 10. Manuel Inselmann (no affiliation public) — 12.8, rank 4
- **In the graph.** <!-- kg:line inselmann -->Manuel Inselmann: 2 papers · cited in 66 project notes · 5 Lean files · 29 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-inselmann<!-- /kg:line -->
- **Works.** "An approximation of the Collatz map and a lower bound for the average total stopping time", arXiv:2402.03276; "Almost all orbits of an analogue of the Collatz map on the reals attain bounded values", arXiv:2401.17241; "On the average stopping time of the Collatz map in F_2[x]", arXiv:2401.12781 (SSRN 2025).
- **Our use.** Stopping-time density and Tao-style almost-all, cited in about 39 notes (e.g. n-99928fe75d audit of persistent minimum reductions).
- **Why likely to respond.** Focused independent author with real theorems on stopping-time averages.
- **Caveat.** Preprints only (no journal found); relation to Alon-Behajaina-Paran's F_2[x] paper is not checked.

### 11. Mark D. LaDue (affiliation not recorded) — 10.7, rank 13
- **In the graph.** <!-- kg:line ladue -->Mark D. LaDue: 1 paper · cited in 8 project notes · 1 Lean file · 4 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-ladue<!-- /kg:line -->
- **Work.** "Clusters of Integers With Equal Total Stopping Times in the 3x+1 Problem", Fibonacci Quarterly (2018), arXiv:1709.02979.
- **Our use.** Rosetta rows "contact", "Merged", "merge clock", "absorption", "charge law" (Same status; LaDue is the external anchor). n-cf425f0e2c, n-b686dcd6b8 (charge law).
- **Why likely to respond.** Refereed; the original source of the criterion Novgorodtsev translated; likely flattered.
- **Caveat.** Older (2017) and apparently not active in Collatz since; may have left the area.

### 12. Oleg Vasilyev (no affiliation public) — 11.7, rank 11
- **In the graph.** <!-- kg:line vasilyev -->Oleg Vasilyev: 2 papers · cited in 14 project notes · 6 Lean files · 8 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-vasilyev<!-- /kg:line -->
- **Works.** "Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph", arXiv:2611.20344; "Up or down by half: a family of Collatz-type maps", arXiv:2611.10311; "Real step maps: a Terras theorem and a map whose orbits almost all diverge", arXiv:2612.13882 (all 2026).
- **Our use.** Mahler comparisons and the worlds picture (n-c6780e3319, HV18 audit); a sibling-map family that gives test cases for our world-transfer claims.
- **Why likely to respond.** Three fresh arXiv papers, building directly on Terras.
- **Caveat.** arXiv only; another author has posted a counterexample to one of his cycle inequalities (Levinstein, Zenodo 2026), so check which claims survive.

### 13. Gil Alon, Angelot Behajaina, Elad Paran (Open University of Israel; Technion) — Paran 8.7, rank 35
- **In the graph.** <!-- kg:line alon -->Gil Alon: 1 paper · cited in 2 project notes · 1 follow-up note citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-alon<!-- /kg:line -->
- **In the graph.** <!-- kg:line behajaina -->Angelot Behajaina: 2 papers · cited in 3 project notes · 4 Lean files · 1 follow-up note citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-behajaina<!-- /kg:line -->
- **In the graph.** <!-- kg:line paran -->Elad Paran: 2 papers · cited in 3 project notes · 4 Lean files · 1 follow-up note citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-paran<!-- /kg:line -->
- **Work.** "On the stopping time of the Collatz map in F_2[x]", Finite Fields Appl. (2024), arXiv:2401.03210.
- **Our use.** Cousin setting for the 3x+d worlds and the "sibling map" family; the polynomial analogue of coalescence and stopping time. Cited in note literature maps (n-e0d7744c9e family).
- **Why likely to respond.** Refereed algebra group, accustomed to Lean-adjacent algebra; could weigh in on whether our transfer lemmas have a function-field analogue.
- **Caveat.** Their setting differs; match is Cousin, not Same.

### 14. Edward Y. Chang (Stanford University) — 10.1, rank 16
- **In the graph.** <!-- kg:line chang -->Edward Y. Chang: 1 paper · cited in 5 project notes · 1 Lean file · 3 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-chang<!-- /kg:line -->
- **Work.** "Exploring Collatz Dynamics with Human-LLM Collaboration", arXiv:2603.11066 (2026).
- **Our use.** Rosetta row "R_d (open balls at depth d)" lists his survivor sets as Same; n-5cb23ea59a.
- **Why likely to respond.** Public academic profile; an LLM-collaboration project, so he is sympathetic to our way of working.
- **Caveat.** Preprint; his own abstract describes AI-heavy methodology (about 1014 experiments); a tool-focused person, not a Collatz specialist.

### 15. Mishel Carelli (CISPA Helmholtz Center) — 6.4, rank 66
- **In the graph.** <!-- kg:line carelli -->Mishel Carelli: cited by name in 1 project note · 1 follow-up note citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-carelli<!-- /kg:line -->
- **Work.** "Loop Termination and Generalized Collatz Sequences", ICALP 2026, LIPIcs, https://doi.org/10.4230/lipics.icalp.2026.175 .
- **Our use.** Termination side: finite certificates, never-closes certificates and the rewriting rows, the same family as Yolcu-Aaronson-Heule (list 1); n-cf425f0e2c mentions him.
- **Why likely to respond.** A refereed theoretical computer scientist who just placed Collatz sequences inside decidability of termination; plausible interest in our regular-language "never-closes" certificates.
- **Caveat.** Low score because the corpus links him weakly; the match is conceptual, not result-by-result.

### 16. Tristan Stérin (Maynooth University) — 8.7, rank 34
- **In the graph.** <!-- kg:line sterin -->Tristan Stérin: 2 papers · cited in 1 project note · 1 follow-up note citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-sterin<!-- /kg:line -->
- **Work.** "Binary Expression of Ancestors in the Collatz Graph", Lecture Notes in Computer Science (RP 2019), arXiv:1907.00775.
- **Our use.** Predecessor trees and the mod-2^k graph viewpoint (De Bruijn rows of Rosetta).
- **Why likely to respond.** Refereed, with a strong automata and computing background.
- **Caveat.** Paper is from 2019; he moved to DNA-computing and tiling, so likelihood of renewed interest is modest.

### 17. Tyler B. Hughes (mathdiscoveries.org; no affiliation public) — 10.5, rank 14
- **In the graph.** <!-- kg:line hughes -->Tyler B. Hughes: 1 paper · cited in 7 project notes · 1 Lean file · 6 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-hughes<!-- /kg:line -->
- **Works.** "Almost-Bounded Orbits in Natural Density for the Decimal Last-Digit Ouroboros Map (with a Lean 4 Formalization for Classical Collatz)", Zenodo 10.5281/zenodo.25102049; "Breaking the One-Window Barrier for Classical Collatz Infinite Stopping Times", 10.5281/zenodo.24758732 (2026).
- **Our use.** n-ff874d07b3 reads his Lean statement and compares with Tao's template; Rosetta row "class X(p,Q)" (Cousin).
- **Why likely to respond.** Posts Lean sources and a prior-work log publicly, so presumably open to review.
- **Caveat.** His abstracts say "AI-assisted proof ... No human mathematician has yet refereed the proof". Flag clearly if contacted.

### 18. Julian Redero (no affiliation public) — 12.2, rank 9
- **In the graph.** <!-- kg:line redero -->Julian Redero: 1 paper · cited in 9 project notes · 2 Lean files · 4 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-redero<!-- /kg:line -->
- **Work.** "Hausdorff dimension of the 2-adic set of Collatz points with infinite coefficient stopping time", Zenodo 10.5281/zenodo.23885956 (2026).
- **Our use.** Rosetta row "the two 0.9659 constants" (Redero cited as unread); n-92524bdc93. A 2-adic dimension statement sharpening Lagarias 1985 Thm D.
- **Why likely to respond.** One focused 2-adic paper; the topic matches our 2-adic class sets.
- **Caveat.** Zenodo only; one item; might be AI-assisted.

### 19. Byoungwoo Lee (no affiliation public) — 15.5 pre-filter (surname under 4 letters dropped in the final run; see rank.py)
- **In the graph.** <!-- kg:line lee-byoungwoo -->Byoungwoo Lee: 4 papers · cited in 3 project notes · 4 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-lee-byoungwoo<!-- /kg:line -->
- **Works.** "Live Collatz Triple Coalescences with Mixed Periodic Ancestry and a Finite Fast-Anchor Obstruction", Zenodo 10.5281/zenodo.23854775 and two companion "hereditary-rank" papers (2026).
- **Our use.** Triple coalescence, an extension of our pair walk; the library entry lee2026-triples and work/lit-frontier.md.
- **Why likely to respond.** Direct extension of the pair-coalescence idea to three trajectories.
- **Caveat.** Unrefereed Zenodo; not mentioned in cached notes (zero hits), so our use is literature-only.

### 20. Renato Tavares (Universidade Federal de Goias) — 9.9, rank 20
- **In the graph.** <!-- kg:line tavares -->Renato Tavares: 1 paper · cited in 6 project notes · 3 Lean files · 1 follow-up note citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-tavares<!-- /kg:line -->
- **Work.** "Wirsching's Positive-Predecessor-Density Program: Proofs of Conjectures 1 and 3", arXiv:2608.27617 (2026).
- **Our use.** Positive-density-of-integers row; n-e0c3a12221 (density literature) and n-ff83474539. Wirsching himself is on list 1.
- **Why likely to respond.** Academic, a recent preprint on the exact structure our R_d growth rows use.
- **Caveat.** Preprint; claims are partial (two of three conjectures), so use as targeted.

### 21. Roy Burson (California State University, Northridge) — 10.0, rank 17
- **In the graph.** <!-- kg:line burson -->Roy Burson: 2 papers · cited in 24 project notes · 7 Lean files · 10 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-burson<!-- /kg:line -->
- **Work.** "Integer Representations and Trajectories of the 3x+1 Problem", arXiv:1906.10566 (2019).
- **Our use.** "Shortcut map" and "tower jump, crest link" rows (Cousin and Same); n-c732f02d23 (Burson's odd link is the tower jump), about 14 notes.
- **Why likely to respond.** Active academic in a university; his link reduction is cited repeatedly in our pair-form note.
- **Caveat.** Unrefereed arXiv; older; conditional results.

### 22. Barmak Honarvar Shakibaei Asli (affiliation not recorded) — 5.7, rank 85
- **In the graph.** <!-- kg:line honarvar -->Barmak Honarvar Shakibaei Asli: no graph view (no project note cites their papers or names them).<!-- /kg:line -->
- **Work.** "Near-conjugacy of Collatz map to circle rotation", Annals of Mathematics and Computer Science 34 (2026), https://doi.org/10.56947/amcs.v34.812 .
- **Our use.** Conjugacy side: a refereed, nonstandard conjugacy to an irrational rotation with bounded error. Not yet used in a note (zero hits); interest is from the "2-adic conjugacy" front.
- **Why likely to respond.** Recent, refereed, narrow, single clean theorem to check.
- **Caveat.** Low score; no note engagement yet. The error bound claim (|eps| <= 0.2749) is checkable numerically before writing to him.

### 23. Madhav Dhiman and Rohan Pandey (Pandey: University of Washington) — 9.5, rank 24
- **In the graph.** <!-- kg:line dhiman -->Madhav Dhiman: 1 paper · cited in 1 project note · 1 Lean file · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-dhiman<!-- /kg:line -->
- **In the graph.** <!-- kg:line pandey -->Rohan Pandey: 1 paper · cited in 1 project note · 1 Lean file · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-pandey<!-- /kg:line -->
- **Work.** arXiv:2602.06066 (2026), cited in Rosetta for the automatic-predictor bound (work on automatic sequences and Collatz).
- **Our use.** Row "automatic predictor needs >= c X^(21/25)" (Cousin), alongside Konieczny (list 1).
- **Why likely to respond.** Young authors; the result has an adjacent claim to ours.
- **Caveat.** I read only the Rosetta citation and corpus abstract, not the paper.

---

## Near misses (considered, not in top list)
- **Idris Ali Shaik** (score 12.2): four SSRN/Zenodo papers on natural-density descent, n-856c14c67c audits them (E8/E4 density inputs). Dropped because the notes audit raises reliability concerns and all output is unrefereed single-author.
  - In the graph: <!-- kg:line shaik -->Idris Ali Shaik: 2 papers · cited in 36 project notes · 2 Lean files · 19 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-shaik<!-- /kg:line -->
- **Jean-Louis Verger-Gaugry** (Universite Savoie Mont Blanc / Grenoble): refereed S-unit paper (UDT 2026), but his result is conditional on divergent trajectories; more senior; weak link to our fronts.
  - In the graph: <!-- kg:line verger-gaugry -->Jean-Louis Verger-Gaugry: 3 papers · cited in 10 project notes · 2 Lean files · 4 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-verger-gaugry<!-- /kg:line -->
- **Shalom Eliahou** (CNRS, Universite du Littoral): active (rational-base-3/2 papers with Andrieu and Vivion, Math. Comp. 2026) but senior, penalised; Rosetta row "Barrier 6" cites his 1993 cycle paper.
  - In the graph: <!-- kg:line eliahou -->Shalom Eliahou: 4 papers · cited in 40 project notes · 7 Lean files · 29 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-eliahou<!-- /kg:line -->
- **Mike Winkler**: older arXiv:1709.03385 coefficient stopping time; cited in two Rosetta rows; not recently active in the corpus.
  - In the graph: <!-- kg:line winkler -->Mike Winkler: 4 papers · cited in 9 project notes · 2 Lean files · 9 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-winkler<!-- /kg:line -->
- **Marcus Elia and Amanda Tucker**: arXiv:1511.09141 consecutive integers and Garner's conjecture; early-career paper from 2015, probably left the area.
  - In the graph: <!-- kg:line elia -->Marcus Elia: 1 paper · cited in 4 project notes · 5 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-elia<!-- /kg:line -->
  - In the graph: <!-- kg:line tucker -->Amanda Tucker: 1 paper · cited in 4 project notes · 5 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-tucker<!-- /kg:line -->
- **Sebastian Angermund**: arXiv:2506.19115 two-operator calculus for arithmetic progressions; related to our rays, in the library, but no note use.
  - In the graph: <!-- kg:line angermund -->Sebastian Angermund: 1 paper · cited in 6 project notes · 1 Lean file · 8 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-angermund<!-- /kg:line -->
- **Salone** (HAL 2026, pair (y, 3y+2) thin exponential families): relevant (LIT.md item 5) but only a single HAL preprint, full name not in the corpus; look it up before listing.
  - In the graph: <!-- kg:line salone -->Jean-Jacques Salone: no graph view (no project note cites their papers or names them).<!-- /kg:line -->
- **Gao (Discrete Math. 1993) and Garcia-Tal**: original sources of the density-one coalescence question, probably senior or out of area.
- **Benne de Weger, Eliahou, Mignotte, Terras, Conway, Kurtz, Simon, Oliveira e Silva**: heavily used but older/famous, penalised.
- **Emrah Yurtseven et al.** (arXiv:2611.11641, Lean-checked multipliers and Fatou basins): matched 11 Rosetta rows by string accident of the author list, not a real link.

---

## How ranked (rank.py; reproducible, stdlib; `python3 -I work/contacts2/rank.py > ranked.tsv`)
1. **Authors** parsed from the first field of each INDEX.jsonl citation (878 papers, 4000+ author strings); list-1 surnames removed; surnames under 4 letters skipped (this wrongly dropped "Lee" and "Ren"; Byoungwoo Lee's earlier-run score is quoted by hand).
2. **use** = for each of their papers that is a seed, (number of places cited in seed.tsv `where_cited`) + 2; plus 1.5*ln(1+notes mentioning the surname in log/notes_cache, whole-word, case-insensitive); plus min(8, mentions in docs/ROSETTA.md); plus 0.7*min(8, mentions in the lit memos).
3. **pr**: PageRank on graph.tsv (damping 0.85, 40 iterations), best of an author's papers, scaled to the corpus maximum.
4. **recent**: sum over papers from 2023 on of 1 + 0.3*(year-2023), capped at 4.
5. **close**: keyword weights on title and abstract (coalesc, merge, synchroni, 2-adic, almost all, lean, formali, certificate, absorption, conjugacy, e8, theta, 3x-1, 3x+d, ...), capped at 8, best paper.
6. **score** = pen * (2.5*ln(1+use) + 1.5*3.16*pr + min(recent,4) + close/2). pen = 0.2 to 0.6 for deceased, famous or senior names (hand list in rank.py: Conway, Erdos, Terras, Eliahou, Sloane, Kurtz, Simon, Oliveira e Silva and a few more), and x0.8 when all of an author's papers are unrefereed and an abstract mentions AI/LLM.
7. **Hand adjustment.** The raw score over-rewards authors with many unrefereed 2026 Zenodo papers. The listed order moves refereed and academically affiliated authors up (Rozier, Siegel, GGM, Alon-Behajaina-Paran, Chang, Carelli) relative to their score, and lists the AI-assisted ones with caveats instead of dropping them. Likelihood of response is a judgment, not computed; I did not probe anyone's availability.
8. Limits: the corpus is about 880 papers from a citation snowball with 133 hop-2 papers unexpanded (OpenAlex quota); affiliations come from OpenAlex only; author identity and pseudonymity are unchecked; "notes mentioning" counts are crude (a surname such as "Chang" can match other people).

Files: work/contacts2/rank.py, work/contacts2/ranked.tsv (top 400 with all features).

## Additions (user, 16 Dec 2026)

The user asked that these two go on the invite list. Both published, days before us or alongside us, results that sit right next to project lines:

- **Qiyuan (Alex) Gu** (no affiliation public). "Nontrivial Collatz cycles have at least 170 local minima" (Zenodo doi:10.5281/zenodo.25225225, with the m ≤ 169 version doi:10.5281/zenodo.25217463; preprints, CC BY 4.0). Same endpoint as @ChristianKudeba's 170-minima Lean line, from different inputs; relies on Bařina's 2^71 bound. Missed by the ranking above because `rank.py` drops surnames under 4 letters. Project notes: n-2185720e01 (prior-art matches, 16 Dec), Kudeba's chain (n-012906d32a, n-221245c85d).
  - In the graph: <!-- kg:line gu-qiyuan -->Qiyuan (Alex) Gu: 2 papers · cited in 10 project notes · 4 Lean files · 2 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-gu-qiyuan<!-- /kg:line -->
- **Omar Javier Said Duran**, already #4 above. Moved up in priority: "Merging with smaller numbers in the Collatz problem: a Lean-verified residue-class certificate" (Zenodo doi:10.5281/zenodo.25173188, 13 Dec 2026, preprint), with Thm 3.3 in Lean and a no-merging-rule theorem for classes N ≡ −1 mod 2^a. He is the author most directly aligned with the project's Lean-first way of working. Project note: n-2185720e01.
  - In the graph: <!-- kg:line said-duran -->Omar Javier Said Duran: 4 papers · cited in 19 project notes · 2 Lean files · 10 follow-up notes citing those · https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-said-duran<!-- /kg:line -->

Both: public professional identity only, nobody contacted yet; the user decides who and when.
