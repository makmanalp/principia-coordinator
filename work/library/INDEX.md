# Paper library

One row per paper. Check here before searching the web. Each folder has paper.pdf, text.txt (grep it, read in parts) and summary.md (citation, abstract, theorem statements, seeds). "skeleton" = abstract + statements only, proofs not checked; "read (X)" = someone read further.

| key | authors (year) | title | id | topic tags | relevance to our project | text ok? | summary |
|---|---|---|---|---|---|---|---|
| one-family-reduction | Principia project (2026) | Collatz reduces to one profile | internal write-up | reduction; profile (2;1,4); density-zero S | Our open link itself: Collatz <=> P(B) <-> P(9B-1), B = 10 mod 144; Thm 2 restricts to density-zero S | yes | skeleton |
| p214 | Profile214 (2026) | A reduction of Collatz profile (2;1,4) | internal write-up | clock profiles; certificate; well-founded rank | Eight-progression certificate feeding the one-profile reduction | yes | skeleton |
| arxiv-1906.10566 | Burson (2019) | On the trajectories of the 3x+1 problem | arXiv:1906.10566 | one-link reduction; n ~ 3n+2 | Prior art: Collatz <=> n ~ 3n+2 for odd n; instance-wise = tower jump at crests divisible by 3 (n-c732f02d23) | yes | read |
| burson2019 | Burson (2020) | On the distribution of the first point of coalescence for some Collatz trajectories | arXiv:2005.09456 | coalescence; numerics; n vs 3n+2 | Numerical coalescence delay for Burson's link; template for B vs 9B-1 stats | yes | skeleton |
| monks2006-sufficient | K. Monks, K.M. Monks, K.G. Monks, M. Monks (2012) | Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph | arXiv:1204.3904 | sufficient sets; density zero; back-tracing | Density-zero sufficient sets; explicit back-trace lengths into residue classes (Thm 4.1) | yes | skeleton |
| arxiv-2502.00948 | Rozier, Terracol (2025) | Paradoxical behavior in Collatz sequences | arXiv:2502.00948 | stopping time; Terras; paradoxical sequences | Finitely many paradoxical sequences => Collatz; NOT the stay-up windows of S (n-c732f02d23); CST inside the clock | yes | read |
| arxiv-1909.03562 | Tao (2019) | Almost all orbits of the Collatz map attain almost bounded values | arXiv:1909.03562 | log density; first passage; almost all | Divergence half: bounds density of unbounded starts; exceptional set contains S | yes | read (Gormless8) |
| arxiv-2608.27617 | Tavares (2026) | Wirsching's positive-predecessor-density program: proofs of Conjectures 1 and 3 | arXiv:2608.27617 | predecessor density; Wirsching; 3-adic | Uniform predecessor density c/a; route to relative predecessor counts in S | yes | read (Gormless8) |
| arxiv-2611.14569 | Verger-Gaugry (2026) | Divergent trajectories in the 3x+1 problem and a S-units equation | arXiv:2611.14569 | divergence; S-units; wave minima | Divergence half: prime-factor constraints on one divergent orbit | yes | read (Gormless8) |
| arxiv-2603.11066 | Chang (2026) | Exploring Collatz dynamics with human-LLM collaboration | arXiv:2603.11066 | survivor sets; spectral gap; 2-adic | Survivor Cantor set parallels S; claimed mod-2^M spectral gap (unchecked) | yes | read (Gormless8) |
| petojevic | Petojević, Tamura (2026) | Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps | arXiv:2611.39424 | coalescence; invariant sets; density; primes | Additive-shift coalescence ~ n^{-1/2}; density-only, blind to 3x+d cycles | yes | skeleton |
| arxiv-0910.1944 | Kontorovich, Lagarias (2009) | Stochastic models for the 3x+1 and 5x+1 problems | arXiv:0910.1944 | stochastic models; stopping time; 5x+1 | Heuristics and 5x+1 control for multiplier-blindness tests; predecessor bounds | yes | skeleton |
| arxiv-math_0103054 | Applegate, Lagarias (2001) | Lower bounds for the total stopping time of 3x+1 iterates | arXiv:math/0103054 | total stopping time; tree certificates | Finite-certificate -> infinite-family template; generator of stay-up parents | yes | skeleton |
| arxiv-math_0509175 | Lagarias, Soundararajan (2005) | Benford's law for the 3x+1 function | arXiv:math/0509175 | Benford; equidistribution; discrepancy | Weak: equidistribution along typical orbits | yes | skeleton |
| belaga1998 | Belaga, Mignotte (1998)? | Embedding the 3x+1 conjecture in a 3x+d context (probable) | Exp. Math. 7 (1998) 145-151 (unconfirmed) | 3x+d; cycles; Baker bounds | 3x+d controls: at most d k^c cycles with k odd members | NO: file is an HTML bot-block page, not a scan; re-download (OCR useless) | skeleton (from bibliography) |
| brent | Brent (2002) | 3x+1 dynamics on rationals with fixed denominator | arXiv:math/0204170 | rational cycles; 3x+d; attractors | Single- vs multi-attractor denominators as 3x+d controls | yes | skeleton |
| lincomb | Aliyev (2023) | On integer linear combinations of terms of rational cycles for the generalized 3x+1 problem | arXiv:2307.11990 | rational cycles; integrality; p-adic digits | Weak: necessary conditions on 3x+d cycles | yes | skeleton |
| consecutive | Elia, Tucker (2015) | Consecutive integers and the Collatz conjecture | arXiv:1511.09141 | merging pairs; parity vectors; Garner | Merge words lifted by Terras periodicity, like our certificate rows | yes | skeleton |
| ladue | LaDue (2017) | Clusters of integers with equal total stopping times in the 3x+1 problem | arXiv:1709.02979 | equal stopping times; merging; Mersenne runs | Merge criterion; Lemma 3.1 run matches crest/Mersenne rows of S | yes | skeleton |
| monks-3xp1 | K. G. Monks (2002) | 3x+1 minus the + | DMTCS 5 (2002) | Fractran; reformulation; cycles | Weak: Fractran reformulation; cycle identity | yes | skeleton |
| h4nnes-a265099 | h4nnes (2026) | Every Collatz offset has infinitely many witnesses | OEIS A265099 write-up (our review n-cb7f0ed1cb) | affine families; witnesses; OEIS | Affine-family bookkeeping for certificate rows | yes | skeleton |
| lagarias-bib-1963-1999 | Lagarias (2003/2011) | The 3x+1 problem: an annotated bibliography (1963-1999) | arXiv:math/0309224 | bibliography; survey | Prior-art lookup (grep by author) | yes | skeleton |
| lagarias-bib-2000-2009 | Lagarias (2006/2012) | The 3x+1 problem: an annotated bibliography, II (2000-2009) | arXiv:math/0608208 | bibliography; survey | Prior-art lookup; Cadogan entries for the tower link | yes | skeleton |

Key notes: `burson2019` is actually arXiv:2005.09456 (2020); `monks2006-sufficient` is the 2012 paper (Monks 2006 is its ref [9]); `petojevic` is Petojević-Tamura 2026.
| cadogan2000 | Cadogan (2000) | The 3x+1 problem: towards a solution | Caribbean J. Math. Comput. Sci. 10 (2000) paper 2 | coalescence; columns 2^a y-1; conditional | Conj 3.3 = crest link c = 9 mod 12 (TowerJumpMod3); one-way suffices; G = its 9|c subfamily; certified 3||c links add helper coverage (game3) | yes | read (Zabaione6) |
| arxiv-2007.06979 | Sterin, Woods (2020/2022), The Collatz process embeds a base conversion algorithm, arXiv:2007.06979 | yes | stub |
| arxiv-1602.01617 | Ahmed (2016), The intricate labyrinth of Collatz sequences, arXiv:1602.01617 | yes | stub |
| arxiv-2506.19115 | Angermund (2025), A two-operator calculus for arithmetic-progression paths in the Collatz graph, arXiv:2506.19115 | yes | stub |
| arxiv-1907.00775 | Sterin (2019/2020), Binary expression of ancestors in the Collatz graph, arXiv:1907.00775 | yes | stub |
| leen2026-rates | Leen (2026), Exact rates in Collatz synchronization, Zenodo doi:10.5281/zenodo.23268751 (unrefereed) | yes | summary: statements + seeds |
| leen2026-geometry | Leen (2026), Late synchronization and the geometry of Collatz families, Zenodo doi:10.5281/zenodo.23268753 (unrefereed) | yes | summary: statements + seeds |
| leen2026-quant | Leen (2026), Quantitative synchronization of Collatz trajectories, Zenodo doi:10.5281/zenodo.23268755 (unrefereed) | yes | summary: statements + seeds |
| lee2026-triples | Lee (2026), Live Collatz triple coalescences with mixed periodic ancestry and a finite fast-anchor obstruction, Zenodo doi:10.5281/zenodo.23854775 (unrefereed) | yes | summary: statements + seeds |
| arxiv-1209.3495 | Laarhoven, de Weger (2013), The Collatz conjecture and De Bruijn graphs, Indag. Math. 24; arXiv:1209.3495 | yes | summary: statements + seed |
| novgorodtsev2026 | Novgorodtsev (2026), Exact synchronized coalescence clocks and peak-envelope transfer for a positive-density family of consecutive Collatz trajectories, Zenodo doi:10.5281/zenodo.21848912 (unrefereed) | yes | summary: statements + seeds |
| hercher2023 | Hercher (2023), There are no Collatz m-cycles with m <= 91, J. Integer Seq. 26 (2023) Art. 23.3.5; arXiv:2201.00406v3 | yes | stub |
| yolcu2021 | Yolcu, Aaronson, Heule (2023), An automated approach to the Collatz conjecture, arXiv:2105.14697 (J. Autom. Reason. 2023) | yes | stub |
| lopez-stoll2021 | Lopez, Stoll (2021), The 3x+1 Periodicity Conjecture in R, arXiv:2101.12747 | yes | stub |
| ellison1971 | W. J. Ellison, On a theorem of S. Sivasankaranarayana Pillai, Sem. Theor. Nombres Bordeaux 1970-71, expose 10 | yes | stub |
| banthia-routing-2026 | Banthia, Fourier cancellation and entropy in the Collatz inverse tree (anotb/collatz-density @1fb8079, unrefereed AI-assisted) | yes | stub |
| arxiv-2111.06170 | Gonçalves, Greenfeld, Madrid (2021/22) Generalized Collatz maps with almost bounded orbits, arXiv:2111.06170 | yes | stub |
| arxiv-math_0411140 | Applegate, Lagarias, The 3x+1 Semigroup, J. Number Theory 117 (2006) 146-159, arXiv:math/0411140 | yes | stub |
| rozier2018-parity | Rozier, Parity sequences of the 3x+1 map on the 2-adic integers and Euclidean embedding, arXiv:1805.00133 (2018) | yes | stub |
