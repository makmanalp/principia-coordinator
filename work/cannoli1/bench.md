# `./p lit` mini-benchmark (Cannoli1, 2026-12-11)

10 Collatz queries, top 5 per keyless source (`arxiv zbmath mo mse crossref oeis`) plus `lit local`.
Raw titles: `work/cannoli1/bench_raw.json`. Verdicts are judgement calls; ✓ = a relevant hit in the top 5.

| # | query | relevant hits from | verdict (one line) |
|---|---|---|---|
| 1 | coalescence of Collatz trajectories | local ✓, arxiv ✓, zbmath ✓, oeis ✓ | Burson 2020 + Petojević–Tamura 2026 (arxiv/zbmath); OEIS has the "m, m+1 merge" counts; mo none, mse/crossref junk |
| 2 | 3x+1 2-adic conjugacy | zbmath ✓✓, arxiv ✓, mo ✓, mse ✓, crossref ✓, oeis ✓, local ✓ | best query: Bernstein–Lagarias 1996, Monks–Yazinski 2004, López–Stoll (zbmath); MO thread on the conjugacy map's periodicity conjecture |
| 3 | stopping time density Terras | zbmath ✓, crossref ✓, arxiv ✓, local ✓ | Terras 1976 (crossref) and 1979 (zbmath, crossref); arxiv gives recent stopping-time papers; mo/mse marginal |
| 4 | Collatz orbit merging n and 9n-1 | local ✓ only | our own notion: only our notes (n-cc2c3ffa58, n-716771752c) hit; remote sources return generic Collatz papers |
| 5 | Krasikov Lagarias predecessor density | zbmath ✓✓, crossref ✓✓, arxiv ✓, mo ✓, mse ✓, local ✓ | KL 2003, Applegate–Lagarias 1995 I/II, Wirsching 1993 (zbmath); MO density-conjecture heuristic; arxiv #2–4 are physics noise |
| 6 | parity vectors automaton 3x+1 | zbmath ✓, arxiv ✓, local ✓ | Stérin–Woods "Collatz process embeds a base conversion algorithm", Korec cellular automata (zbmath); Rozier 2018 parity sequences (arxiv); SE/crossref off-topic |
| 7 | Tao almost all Collatz | all six ✓, local ✓ | Tao 2019/2022 everywhere, plus Gonçalves–Greenfeld–Madrid and Siegel–O'Dwyer 2026; MO/MSE give readable explanations |
| 8 | Monks sufficient sets Collatz | arxiv ✓, zbmath ✓, crossref ✓, local ✓ | Monks et al. 2012/2013 in all three; mo/mse nothing; local finds our library entry and literature map n-e0d7744c9e |
| 9 | Collatz cycles Diophantine Simons de Weger | zbmath ✓✓, crossref ✓✓, arxiv ✓, mse ~ | Simons–de Weger 2004/2005, Simons "Exotic cycles", Hercher m≤91 (arxiv); mo none |
| 10 | Everett Terras stopping time | crossref ✓, local ✓ | Terras 1976 only; Everett 1977 is missed by keyword search (its title is "Iteration of the number-theoretic function …"), but `zbmath "au:Everett" --msc 11B83` finds it |

**Per source.** zbMATH (with field syntax and MSC 11B83) is the most precise for classic literature: 8/10.
arXiv 8/10 for recent work, weak on pre-1990 papers. Crossref 7/10 but needs a topic word, and is
flooded with 2025–26 "proof" preprints. MathOverflow 3/10 and Math.SE 3/10: worth it for folklore only
when the question is a well-known topic. OEIS 3/10 by words, better with terms. `lit local` 10/10 and it is
the only source for project-specific ideas (query 4).

**Changes the benchmark prompted:** zbMATH answers 404 for "no documents" (now treated as zero hits);
all-AND queries missed often, so arxiv/zbmath/SE retry once relaxed around the first name-like word;
local ranking favours lines that contain several query words together over big paper texts.
