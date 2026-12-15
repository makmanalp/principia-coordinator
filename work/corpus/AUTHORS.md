# Author-based corpus expansion (Sorbet80, 2026-12-15)

Method: "authors influential to us, then everything they published, recent first". Bibliographic only; abstracts, full text and INDEX.jsonl stay local.

## Ranking
Score = 2*ln(1+doc mentions) + ln(1+in-corpus citation links) + recency bonus (2 if newest corpus work >= 2024, 1 if >= 2018) + 0.3*(works since 2024, max 10).
- doc mentions: surname hits in docs/ROSETTA.md, docs/CONTROLS.md, docs/dossiers/, work/prior-sweep/TOP10.md, work/lit*/ (a surname-level count: homonyms, e.g. Tao, Gu, Ren, inflate or deflate it).
- in-corpus links: in-degree of the author's papers in the snowball graph (snow.json edges).
- Seeds forced in (brief + coordinator list); Bugeaud/Siksek/Rhin had no Collatz-relevant works found.
Machine-readable: work/corpus/authors.tsv.

| rank | author | doc mentions | corpus links | newest yr | score | on-topic works found | off-topic filtered | NEW added | new with full text |
|---|---|---|---|---|---|---|---|---|---|
| 1 | Lagarias | 216 | 974 | 2021 | 18.64 | 33 | 0 | 5 | 3 |
| 2 | Leen | 71 | 53 | 2026 | 17.54 | 28 | 0 | 1 | 1 |
| 3 | Monks | 83 | 45 | 2025 | 14.99 | 3 | 0 | 0 | 0 |
| 4 | Tao | 55 | 211 | 2022 | 14.41 | 5 | 13 | 0 | 0 |
| 5 | Terras | 69 | 203 | 1976 | 13.82 | 1 | 0 | 0 | 0 |
| 6 | Eliahou | 18 | 71 | 2026 | 12.77 | 6 | 1 | 0 | 0 |
| 7 | de Weger | 17 | 71 | 2026 | 12.36 | 5 | 0 | 0 | 0 |
| 8 | Barina | 11 | 114 | 2025 | 12.31 | 7 | 0 | 0 | 0 |
| 9 | Tamura | 55 | 4 | 2026 | 12.26 | 3 | 0 | 1 | 0 |
| 10 | Wirsching | 32 | 157 | 2003 | 12.06 | 10 | 1 | 4 | 0 |
| 11 | Applegate | 43 | 84 | 2005 | 12.01 | 7 | 0 | 1 | 1 |
| 12 | Bernstein | 38 | 65 | 1996 | 11.52 | 3 | 0 | 0 | 0 |
| 13 | Said Duran | 8 | 18 | 2026 | 11.44 | 27 | 0 | 7 | 6 |
| 14 | Krasikov | 29 | 84 | 2003 | 11.25 | 3 | 0 | 0 | 0 |
| 15 | Rozier | 14 | 24 | 2026 | 11.23 | 12 | 0 | 0 | 0 |
| 16 | Yolcu | 35 | 19 | 2023 | 11.16 | 3 | 0 | 0 | 0 |
| 17 | Garner | 37 | 41 | 1985 | 11.01 | 2 | 1 | 0 | 0 |
| 18 | Petojevic | 22 | 4 | 2026 | 10.48 | 2 | 1 | 2 | 0 |
| 19 | Simons | 11 | 86 | 2022 | 10.44 | 6 | 0 | 0 | 0 |
| 20 | Heule | 24 | 19 | 2023 | 10.43 | 3 | 0 | 0 | 0 |
| 21 | Kontorovich | 24 | 45 | 2009 | 10.27 | 6 | 1 | 1 | 0 |
| 22 | Sultanow | 8 | 22 | 2026 | 9.83 | 8 | 0 | 2 | 1 |
| 23 | Winkler | 4 | 11 | 2026 | 9.8 | 24 | 3 | 1 | 1 |
| 24 | Korec | 12 | 57 | 1994 | 9.19 | 3 | 0 | 0 | 0 |
| 25 | Siegel | 3 | 21 | 2026 | 9.06 | 15 | 1 | 1 | 0 |
| 26 | Belaga | 11 | 46 | 2007 | 8.82 | 6 | 0 | 0 | 0 |
| 27 | Matthews | 11 | 45 | 2010 | 8.8 | 4 | 5 | 1 | 0 |
| 28 | Kosobutskyy | 0 | 44 | 2026 | 8.51 | 17 | 0 | 1 | 1 |
| 29 | Hercher | 18 | 4 | 2022 | 8.5 | 3 | 0 | 1 | 0 |
| 30 | Mignotte | 9 | 43 | 2007 | 8.39 | 5 | 0 | 0 | 0 |
| 31 | Oliveira e Silva | 6 | 53 | 1999 | 7.88 | 10 | 11 | 7 | 7 |
| 32 | Redero | 13 | 0 | 2026 | 7.58 | 24 | 0 | 11 | 8 |
| 33 | Wei Ren | 0 | 92 | 2026 | 7.43 | 9 | 6 | 3 | 3 |
| 34 | El Jaouhari | 4 | 0 | 2026 | 6.12 | 10 | 0 | 0 | 0 |
| 35 | Everett | 20 | 0 |  | 6.09 | 1 | 0 | 1 | 1 |
| 36 | Aberkane | 0 | 25 | 2024 | 5.86 | 13 | 0 | 1 | 1 |
| 37 | Mazur | 14 | 0 |  | 5.42 | 0 | 0 | 0 | 0 |
| 38 | Chamberland | 2 | 23 | 2014 | 5.38 | 6 | 0 | 2 | 0 |
| 39 | Rhin | 12 | 0 |  | 5.13 | 0 | 0 | 0 | 0 |
| 40 | Sinai | 8 | 0 |  | 4.39 | 2 | 0 | 0 | 0 |
| 41 | Terracol | 8 | 0 |  | 4.39 | 1 | 0 | 0 | 0 |
| 42 | Steiner | 8 | 0 |  | 4.39 | 1 | 0 | 1 | 0 |
| 43 | Allikvere | 0 | 2 | 2026 | 3.4 | 10 | 0 | 4 | 2 |
| 44 | Hikawa | 3 | 0 |  | 2.77 | 4 | 0 | 0 | 0 |
| 45 | Gu | 0 | 0 | 2026 | 2.0 | 6 | 10 | 1 | 1 |
| 46 | Bugeaud | 0 | 0 |  | 0.0 | 0 | 0 | 0 | 0 |
| 47 | Siksek | 0 | 0 |  | 0.0 | 0 | 0 | 0 | 0 |

Sources per author: OpenAlex (author id chosen as the candidate with most Collatz/3x+1/2-adic works; works filtered by title/abstract), arXiv `au:` queries, Zenodo `creators.name` queries (surname match: homonyms are possible, see cautions). Kept: a title/abstract hit for the corpus rule (collatz | 3x+1 | 3n+1 | syracuse ... | terras | wirsching ...) or a "wide" hit (2-adic, 3-adic, generalized Collatz/Syracuse, ax+b, affine/piecewise-linear map, stopping time, conjugacy). Filtered by hand afterwards: 16 clear false hits (Ruddlesden-Popper nickelate physics matched "3n+1", Tao's harmonic analysis/primes, Bernstein "Fast multiplication", Goldbach/mass-gap/lonely-runner items, "return words", pseudorandom binary sequences); Tao's 13 off-topic hits are in the filtered count.

## Result
- Corpus 1166 -> 1223 papers (+57, all hop 5 = found by author query); 2025-26 additions: 40 (32 with full text). Full text added locally: 36 of 57 (Zenodo 31, arXiv 4, other OA 2); 21 abstract-only (no OA link, Zenodo record without PDF, one 404; nothing fetched around a block).
- Indexed: FTS rebuilt (`./p lit corpus --build-fts`), papers.tsv regenerated (`build_public.py`). No new citation edges (author hop adds no refs).
- Most seed authors' on-topic work was already in the corpus (the snowball covered them); the author hop mostly added 2026 Zenodo items (Said Duran, Redero, Allikvere, Gu, Ren).

## Most relevant NEW 2025-2026 items (OpenAlex W-id or doi key)
- W7250403882, W7250359861, W7250201212, W7250389572, W7251910999, doi:10.5281/zenodo.25220569 (Said Duran, 6 Zenodo notes 2026: largest/counting labelled Collatz images in dyadic blocks, merging with smaller numbers, 3 mod 24 visitors, four-step threshold). Overlap candidates: exact-clock meetings / block theorem (Sorbet78, n-838df1e130, which already called Said Duran/Garner a cousin); next prior-art sweep should read these statements. Lean-formalised repository snapshot W7214534908 (abstract only).
- W7172098832 and W7171055890 (Allikvere 2026: certificate package for a claimed x^0.9145 lower bound improving Krasikov-Lagarias x^0.84; and transcendence/periodic shadows of the Bernstein-Lagarias conjugacy, answering a López-Stoll question). Overlap candidates: predecessor-count claims in n-1f469d1c78 (top-10 prior art) and n-b15ac1377b / n-e0c3a12221 (x^0.84/x^0.90 discussion). Unrefereed. The Allikvere "Collatz Proof Route" W7155604927 is marked withdrawn by the author.
- doi:10.5281/zenodo.25225225 (Gu, 2026: every nontrivial cycle has at least 170 local minima, bounds on odd runs). Relevant to cycle lines (the cycle-audit series, e.g. n-61d608d390); unrefereed, check the statement.
- W7128306783, W7125864506, W7165119662, W7225118141, W7125825184, W7161808750, W7162772384, W7160857129, W7124258813, W7164162401, W7160936283 (Redero, 11 Zenodo items 2026: finite-certificate / component-wise dyadic descent for 3x+1, 3x+5, 5x+1 and six 3n+b maps; "anti-9 lift"; certificate length lower bound). Overlap candidates: certificate / descent lines; Redero's Hausdorff-dimension item is already cited in n-1f469d1c78 and the coefficient-count note n-92524bdc93. Several claim full proofs (UNREFEREED, AI-assisted style).
- W7233557679 and W7235844353 (Petojevic-Tamura 2026: invariant sets of Collatz-type maps have densities; explicit decay of the characteristic function of the Syracuse random variable). Abstract-only. Relevant to the coalescence/density line (already a known cousin).
- W7222813495 (Leen: mean relative maximum of Collatz trajectories; liminf (1/(N log N)) sum, trajectory-height statistics); W7223554938 (Winkler and van Tol: first-passage parity words, "stop at the drop"); doi:10.5281/zenodo.23858730 (Ren: Sturmian rational-height staircases in the 2-adic parameterisation, accelerated valuation words).
- Steiner, "A theorem on the Syracuse problem" (1978, W7249041146, zbMATH-listed): the coordinator's gap; metadata only, no open text found.

## Cautions
- Zenodo creator search matches the surname only: `Silva` hits (Silva Llanes, Vicente da Silva, Silva Catarina), `Everett, Brandon`, `Ren, Fei` are different people from the named seed authors. They are kept as on-topic Collatz items, listed under the surname query. Several (Silva Catarina, Vicente da Silva) are likely AI-assisted claims of proof; all UNREFEREED.
- Hikawa I/II, Terracol/Rozier (arXiv 2502.00948 = "Paradoxical behavior"), Said Duran 23003525/25028196, Terras, Simons, de Weger, Krasikov, Mignotte were already in the corpus; no new works found for them. No open Collatz-relevant works found for Rhin, Bugeaud, Siksek, Mazur (Zenodo/arXiv creator search empty).
- Hercher (2023, "There are no Collatz m-cycles with m <= 91") added as metadata; Kosobutskyy 2025 Jacobsthal and Aberkane Furstenberg x2-x3 (HAL) are loose fits.
