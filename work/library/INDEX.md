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
| oa-w1909443444 | Pascal Michel (2015) Problems in number theory from busy beaver competition; doi:10.2168/lmcs-11(4:10)2015 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1504.03040 | Jeffrey R. Goodwin (2015) The 3x+1 Problem and Integer Representations; arXiv:1504.03040 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1409.7322 | Michel, Pascal (2014) Simulation of the Collatz 3x+1 function by Turing machines; arXiv:1409.7322 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1709.03385 | Mike Winkler (2017) Deterministic Structures in the Stopping Time Dynamics of the 3x+1 Problem; arXiv:1709.03385 [corpus snowball, abstract-level only] | yes | stub |
| oa-w1771617140 | Jason P. Bell, Jeffrey C. Lagarias (2015) 3x+1 inverse orbit generating functions almost always have natural boundaries; doi:10.4064/aa170-2-1 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1504.00212 | Mike Winkler (2015) New results on the stopping time behaviour of the Collatz 3x + 1 function; arXiv:1504.00212 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1709.02979 | Mark D. LaDue (2018) Clusters of Integers With Equal Total Stopping Times in the 3 X + 1 Problem; arXiv:1709.02979 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1608.03600 | Sawon Pratiher (2016) Residue Automata Modulo $3^k$, Syracuse Random Variables, and Terminal-Branch Bias in Collatz Trajectories; arXiv:1608.03600 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1206.0553 | Alec Edgington (2012) The autoconjugacy of a generalized Collatz map; arXiv:1206.0553 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1511.09141 | Marcus Elia, Amanda Tucker (2015) Consecutive Integers and the Collatz Conjecture; arXiv:1511.09141 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1102.5547 | Jonathan Yazinski (2011) Pseudoperiodicity and the $3x+1$ Conjugacy Function; arXiv:1102.5547 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2972077893 | Terence Tao (2022) Almost all orbits of the Collatz map attain almost bounded values; doi:10.1017/fmp.2022.8 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2111.02635 | Jeffrey C. Lagarias (2021) The 3x+1 Problem: An Overview; arXiv:2111.02635 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3166186589 | Emre Yolcu, Scott Aaronson, Marijn J. H. Heule (2023) An Automated Approach to the Collatz Conjecture; doi:10.1007/s10817-022-09658-8 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2007.15936 | Maxwell C. Siegel (2024) The Collatz Conjecture & Non-Archimedean Spectral Theory - Part I - Arithmetic Dynamical Systems and Non-Archimedean Value Distribution Theory; arXiv:2007.15936 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2106.11859 | Mikhail Neklyudov (2024) Functional Analysis Approach to the Collatz Conjecture; arXiv:2106.11859 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1805.00133 | Olivier Rozier (2018) Parity Sequences of the 3x+1 Map on the 2-adic Integers and Euclidean Embedding; arXiv:1805.00133 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2201.00406 | Christian Hercher (2022) There are no Collatz-m-Cycles with $m\leq 91$; arXiv:2201.00406 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2101.08060 | Franz Wegner (2021) The Collatz Problem generalized to 3x+k; arXiv:2101.08060 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2107.11160 | Shalom Eliahou, Jean Fromentin, Rénald Simonetto (2022) Is the Syracuse Falling Time Bounded by 12?; arXiv:2107.11160 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1801.07678 | Jean‐Jacques Daudin, Laurent Pierre (2018) A simple proof of the Wirsching-Goodwin representation of integers connected to 1 in the $3x+1$ problem; arXiv:1801.07678 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2005.09456 | Roy Burson (2020) On the Distribution of the First Point of Coalescence for some Collatz Trajectories; arXiv:2005.09456 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2108.06922 | Ashish Tiwari (2021) A Conjecture Equivalent to the Collatz Conjecture; arXiv:2108.06922 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2101.12747 | Josefina López, Peter Stoll (2021) The 3x+1 Periodicity Conjeture in $\mathbb{R}$; arXiv:2101.12747 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2611.20344 | Oleg Vasilyev (2026) Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph; arXiv:2611.20344 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2602.10466 | Vigleik Angeltveit (2026) An improved algorithm for checking the Collatz conjecture for all n < 2^N; arXiv:2602.10466 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7162246782 | Barmak Honarvar Shakibaei Asli (2026) Near-conjugacy of Collatz map to circle rotation; doi:10.56947/amcs.v34.812 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7166848321 | Mishel Carelli (2026) Loop Termination and Generalized Collatz Sequences; doi:10.4230/lipics.icalp.2026.175 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7170829964 | Jean-Louis Verger-Gaugry (2026) Divergent trajectories in the 3𝑥 +1 problem and a 𝑆 −𝑈𝑛𝑖𝑡𝑠 Equation; doi:10.66833/udt-2026-0001 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2611.10311 | Oleg Vasilyev (2026) Up or down by half: a family of Collatz-type maps; arXiv:2611.10311 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4410525031 | Shalom Eliahou, Jean-Louis Verger-Gaugry (2025) The number system in rational base 3 / 2 and the 3 x + 1 problem; doi:10.5802/crmath.662 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2402.03276 | Manuel Inselmann (2024) An approximation of the Collatz map and a lower bound for the average total stopping time; arXiv:2402.03276 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2412.02902 | Maxwell C. Siegel (2024) $\left(p,q\right)$-adic Analysis and the Collatz Conjecture; arXiv:2412.02902 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2401.12781 | Manuel Inselmann (2025) On the average stopping time of the Collatz map in $F_2[x]$; arXiv:2401.12781 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4414617465 | Yagub N. Aliyev (2025) On special integer linear combinations of terms of rational cycles for the generalized 3x+1 problem; doi:10.7546/nntdm.2025.31.3.658-666 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2401.03210 | Gil Alon, Angelot Behajaina, Elad Paran (2024) On the stopping time of the Collatz map in F2[x]; arXiv:2401.03210 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2404.12279 | Mary Rees (2024) Push-forward of geometric distributions under Collatz iteration: Part 1; arXiv:2404.12279 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2510.11723 | Mélodie Andrieu, Shalom Eliahou, Léo Vivion (2026) A normality conjecture on rational base number systems; arXiv:2510.11723 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2602.06066 | Madhav Dhiman, Rohan Pandey (2026) Non-Definability of Reachability in Büchi Arithmetic for a Family of Generalized Collatz Maps; arXiv:2602.06066 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2609.33018 | Maxwell Siegel, Rory O’Dwyer (2026) Almost-Boundedness of Collatz-Type Maps on Number Rings via Archimedean Methods; arXiv:2609.33018 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2611.39424 | Aleksandar Petojević, Shunya Tamura (2026) Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps; arXiv:2611.39424 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-math_0309224 | Jeffrey C. Lagarias (2003) The 3x+1 problem: An annotated bibliography (1963--1999) (sorted by author); arXiv:math/0309224 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-math_0608208 | Jeffrey C. Lagarias (2006) The 3x+1 Problem: An Annotated Bibliography, II (2000-2009); arXiv:math/0608208 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2093458350 | Ilia Krasikov, Jeffrey C. Lagarias (2003) Bounds for the 3x+1 problem using difference inequalities; doi:10.4064/aa109-3-4 [corpus snowball, abstract-level only] | yes | stub |
| oa-w1987331682 | Alex Kontorovich, Steven J. Miller (2005) Benford's law, values of L-functions and the 3x+1 problem; doi:10.4064/aa120-3-4 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-math_0512006 | Jeffrey C. Lagarias (2009) Ternary expansions of powers of 2; arXiv:math/0512006 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-math_0201102 | Ya. G. Sinaǐ (2003) Statistical (3x + 1) problem; arXiv:math/0201102 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-math_0601622 | Alex Kontorovich, Ya. G. Sinaǐ (2002) Structure Theorem for (d, g, h)-Maps; arXiv:math/0601622 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-math_0312309 | Craig Alan Feinstein (2012) The Collatz 3n+1 Conjecture is Unprovable; arXiv:math/0312309 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-math_0204170 | Barry Brent (2002) 3x+1 dynamics on rationals with fixed denominator; arXiv:math/0204170 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2612.02914 | Lei Zhang, Xiaoqiang Zhao (2026) The Collatz--Wielandt spectral theory for order-preserving homogeneous systems with nonlocal dispersal; arXiv:2612.02914 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2612.16290 | Takehiko Mori (2026) Representations of the Cuntz Algebra Associated with Certain qx+r Problems; arXiv:2612.16290 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7214676410 | Omar Javier Said Duran (2026) Consecutive integers coalesce with density one under the Collatz map: a formally verified proof of a conjecture of Gao; doi:10.5281/zenodo.23003523 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2151214850 | Riho Terras (1976) A stopping time problem on the positive integers; doi:10.4064/aa-30-3-241-252 [corpus snowball, abstract-level only] | no (scan?) | stub |
| oa-w4410036968 | David Barina (2025) Improved verification limit for the convergence of the Collatz conjecture; doi:10.1007/s11227-025-07337-0 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7221131320 | David Leen (2026) Exact rates in Collatz synchronization; doi:10.5281/zenodo.23268750 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7221189363 | David Leen (2026) Quantitative synchronization of Collatz trajectories; doi:10.5281/zenodo.23268754 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7221159728 | David Leen (2026) Late synchronization and the geometry of Collatz families; doi:10.5281/zenodo.23268752 [corpus snowball, abstract-level only] | yes | stub |
| oa-w328102545 | Jeffrey C. Lagarias (1990) The set of rational cycles for the 3x+1 problem; doi:10.4064/aa-56-1-33-53 [corpus snowball, abstract-level only] | no (scan?) | stub |
| oa-w7215069218 | Hiroyuki Nashida (2026) Expanding cycles are not enough: a dichotomy for termination certificates of generalized Collatz maps; doi:10.5281/zenodo.23081447 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7215069854 | Hiroyuki Nashida (2026) Dimension-free barriers for matrix interpretations of the Collatz rewriting system, and the maximal one-class weakenings of the modulo-8 conjectures of Yolcu, Aaronson and Heule provable by finite abstractions; doi:10.5281/zenodo.23081491 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2033304944 | Daniel J. Bernstein, Jeffrey C. Lagarias (1996) The 3x+ 1 Conjugacy Map; doi:10.4153/cjm-1996-060-x [corpus snowball, abstract-level only] | yes | stub |
| oa-w2244561658 | Amir M. Ben-Amram (2013) Mortality of Iterated Piecewise Affine Functions over the Integers: Decidability and Complexity (Extended Abstract); doi:10.4230/lipics.stacs.2013.514 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7162993985 | Kilder Alexis Urrutia Martinez (2026) No Finite Modular Obstructions for the Inverse Collatz Tree; doi:10.5281/zenodo.20479806 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7201980378 | Aleksei Novgorodtsev (2026) Exact Synchronized Coalescence Clocks and Peak-Envelope Transfer for a Positive-Density Family of Consecutive Collatz Trajectories; doi:10.5281/zenodo.21848912 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7223686022 | Benjamin Frohman (2026) Collatz Covering Claim in Lean 4: Type-Checked Formal Specification of the Open 2-Adic Cylinder Covering Conjecture; doi:10.5281/zenodo.23653006 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7225040991 | Byoungwoo Lee (2026) Live Collatz Triple Coalescences with Mixed Periodic Ancestry and a Finite Fast-Anchor Obstruction; doi:10.5281/zenodo.23854775 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7225125057 | Julian Redero (2026) Hausdorff dimension of the 2-adic set of Collatz points with infinite coefficient stopping time; doi:10.5281/zenodo.23885956 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7225142518 | Nikolaos Georgoulopoulos (2026) A Scalable FPGA Residue-Sieve Engine for Collatz Verification With a Machine-Checked Datapath and Constant-Work Completion Reduction; doi:10.1109/access.2026.3749972 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7225581596 | Eric Merle (2026) A mirror barrier: without a lower bound, staged valuation certificates still cannot rule out cycles of the 3x+1 map; doi:10.5281/zenodo.24059252 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7225616839 | Andres Sebaatian Pirolo (2026) Distance-Dependent Trajectory Coupling and 2-Adic Polynomial Coalescence in the Collatz Graph; doi:10.5281/zenodo.24093746 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7247803969 | Ihor Handziuk (2026) The Collatz conjecture as an exponential Diophantine equation with a recursively defined exponent; doi:10.5281/zenodo.24944619 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7248825938 | Erno Pirinen (2026) Interpretation Barriers for Unary and Mixed-Base Collatz String Rewriting Systems; doi:10.5281/zenodo.24987706 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7250220036 | Steeven Frosio Roncalli (2026) Inverse minima, budgets, and coalescence certificates in the accelerated Collatz dynamics; doi:10.5281/zenodo.25063797 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3157636092 | Carl‐Fredrik Nyberg‐Brodda (2021) The word problem for one-relation monoids: a survey; doi:10.1007/s00233-021-10216-8 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2897310037 | Fabian Y. R. P. Bocart (2018) Inflation Propensity of Collatz Orbits: A New Proof-of-Work for Blockchain Applications; doi:10.3390/jrfm11040083 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1207.5099 | Richard K. Guy, Tanya Khovanova, Julian Salazar (2014) Conway's Subprime Fibonacci Sequences; arXiv:1207.5099 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2312.17043 | Tomasz R. Działa (2023) Collatz-Weyl Generators: High Quality and High Throughput Parameterized Pseudorandom Number Generators; arXiv:2312.17043 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1301.3125 | Sitan Chen (2013) Cellular Automata to More Efficiently Compute the Collatz Map; arXiv:1301.3125 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4403051490 | Nicola Fabiano, Nikola Mirkov, Stojan Radenović (2024) Some considerations on the total stopping time for the Collatz problem; doi:10.5937/vojtehg72-50306 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2919558281 | Anatoliy Nikolaychuk (2018) Supplement to the Collatz Conjecture; doi:10.24297/jam.v15i0.7876 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4416863677 | Jonathan Kenigson (2025) “Group Think”: On the Collatz Conjecture via Tao’s Smoothing and Sobolev Techniques; doi:10.33774/coe-2025-0z291 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7172528157 | Michael Mark Anthony (2026) Terminal Cycles of Name-Sum Maps, a Minimal Language for the Collatz Map, and the Weave of a Binomial Expansion; doi:10.4236/apm.2026.169032 [corpus snowball, abstract-level only] | yes | stub |
| oa-w1527044425 | Marc Chamberland (2003) Una actualització del problema 3x + 1; OpenAlex W1527044425 [corpus snowball, abstract-level only] | yes | stub |
| oa-w790580293 | Robert Buttsworth, Keith R. Matthews (1990) On some Markov matrices arising from the generalized Collatz mapping; doi:10.4064/aa-55-1-43-57 [corpus snowball, abstract-level only] | no (scan?) | stub |
| arxiv-2506.23070 | Youchun Luo (2026) Iteration Steps of 3x + 1 Problem; arXiv:2506.23070 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7162113716 | Deep Bhattacharjee (2026) 2-Adic Finite-Certificate Descent Closure for the 3x + 1 Collatz Problem; doi:10.37648/ijiest.v12i01.010 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2306.14635 | Petro Kosobutskyy (2023) The Collatz problem (a*q+-1,a=1,3,5,...) from the point of view of transformations of Jacobsthal numbers; arXiv:2306.14635 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3115058243 | Ramon Carbó‐Dorca (2020) Boolean Hypercubes, Mersenne Numbers, and the Collatz Conjecture; doi:10.33187/jmsm.776898 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2111.07883 | Maxwell C. Siegel (2021) The Collatz Conjecture & Non-Archimedean Spectral Theory -- Part I.5 -- How To Write The (Weak) Collatz Conjecture As A Contour Integral; arXiv:2111.07883 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1104.2804 | Toru Ohira, Hiroshi K. WATANABE (2011) A Conjecture on the Collatz-Kakutani Path Length for the Mersenne Primes; arXiv:1104.2804 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4293209676 | Ke Li (2022) On the Change Rule of 3x + 1 Problem; doi:10.4236/jamp.2022.103058 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3000612213 | Edward G. Belaga (1998) Reflecting on the $3x+1$ Mystery. Outline of a Scenario.; OpenAlex W3000612213 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-cs_0507008 | Craig Alan Feinstein (2005) Complexity Science for Simpletons; arXiv:cs/0507008 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1909.09733 | Maxwell C. Siegel (2019) Conservation of Singularities in Functional Equations Associated to Collatz-Type Dynamical Systems; or, Dreamcatchers for Hydra Maps; arXiv:1909.09733 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1303.2073 | Carolin Zöbelein (2013) About the proof of the Collatz conjecture; arXiv:1303.2073 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1203.2229 | Nabarun Mondal, Partha Pratim Ghosh (2012) A General Class of Collatz Sequence and Ruin Problem; arXiv:1203.2229 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4206909983 | Maoze Wang, Yongbao Yang, Zhenxiang He (2022) The Proof of the 3X + 1 Conjecture; doi:10.4236/apm.2022.121002 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4412928803 | Mohammad Ansari (2025) Recursive sufficiency for the Collatz conjecture and computational verification; doi:10.7546/nntdm.2025.31.3.471-480 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2112.07361 | Robert Hill Nichols (2021) A Collatz Conjecture Proof; arXiv:2112.07361 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4382068655 | Salvador Bermúdez (2023) The 3x + 1 Conjecture, a Direct Path; doi:10.4236/ajcm.2023.132018 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4409459084 | Edward Tutaj, Halszka Tutaj–Gasińska (2025) Furstenberg Topology and Collatz Problem; doi:10.3390/axioms14040297 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2117023484 | John L. Simons, Benne de Weger (2005) Theoretical and computational bounds for m-cycles of the 3n+1-problem; doi:10.4064/aa117-1-3 [corpus snowball, abstract-level only] | yes | stub |
| oa-w996094551 | Herbert Möller (1978) Über Hasses Verallgemeinerung des Syracuse-Algorithmus (Kakutanis Problem); doi:10.4064/aa-34-3-219-226 [corpus snowball, abstract-level only] | no (scan?) | stub |
| oa-w949302095 | Jürgen W. Sander (1990) On the (3N+1)-conjecture; doi:10.4064/aa-55-3-241-248 [corpus snowball, abstract-level only] | no (scan?) | stub |
| oa-w1978149648 | John L. Simons (2008) On the (non-)existence of m-cycles for generalized Syracuse sequences; doi:10.4064/aa131-3-2 [corpus snowball, abstract-level only] | yes | stub |
| oa-w150784343 | Maurice Margenstern, Yuri Matiyasevich (1999) A binomial representation of the 3x + 1 problem; doi:10.4064/aa-91-4-367-378 [corpus snowball, abstract-level only] | yes | stub |
| oa-w898122667 | T. Brox (2000) Collatz cycles with few descents; doi:10.4064/aa-92-2-181-188 [corpus snowball, abstract-level only] | yes | stub |
| oa-w1012432664 | Günther J. Wirsching (1993) An improved estimate concerning 3n+1 predecessor sets; doi:10.4064/aa-63-3-205-210 [corpus snowball, abstract-level only] | yes | stub |
| oa-w40702193 | Manuel Valentim de Pera Garcia, Fábio Armando Tal (1999) A note on the generalized 3n+1 problem; doi:10.4064/aa-90-3-245-250 [corpus snowball, abstract-level only] | yes | stub |
| oa-w1044799907 | Keith R. Matthews (1992) Some Borel measures associated with the generalized Collatz mapping; doi:10.4064/cm-63-2-191-202 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-math_0504355 | Dhananjay P. Mehendale (2005) Some Observations on the 3x+1 Problem; arXiv:math/0504355 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2580812699 | Ivan Korec (1994) A density estimate for the $3x+1$ problem; OpenAlex W2580812699 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2572372391 | Ivan Korec (1992) The $3x+1$ problem, generalized Pascal triangles and cellular automata; OpenAlex W2572372391 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2335751513 | David W. Boyd (1985) Which Rationals are Ratios of Pisot Sequences?; doi:10.4153/cmb-1985-041-6 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4405301150 | Weicheng Fu, Yisen Wang (2026) The Structure of the Route to the Period-Three Orbit in the Collatz Map; doi:10.3390/mca31010023 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2606.02621 | Manuel-Alejandro Reyes Jiménez (2026) A Fibonacci theorem for Collatz trajectories via modular graph structure; arXiv:2606.02621 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2601.06208 | A. Bouhamidi (2026) An Extension of the Collatz Conjecture modulo $2^p+2^q$; arXiv:2601.06208 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3184383014 | Emre Yolcu, Scott Aaronson, Marijn J. H. Heule (2021) An Automated Approach to the Collatz Conjecture; doi:10.1007/978-3-030-79876-5_27 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2091596338 | Frank Emmert‐Streib (2013) Structural Properties and Complexity of a New Network Class: Collatz Step Graphs; doi:10.1371/journal.pone.0056461 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4389383488 | Petro Kosobutskyy, Anastasiia Yedyharova, Taras Slobodzyan (2023) FROM NEWTON'S BINOMIAL AND PASCAL’S TRIANGLE TO СOLLATZ'S PROBLEM; doi:10.23939/cds2023.01.121 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1512.05852 | Alain Thomas (2017) A non-uniform distribution property of most orbits, in case the $3x+1$ conjecture is true; arXiv:1512.05852 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4410844480 | Eduardo Diedrich (2025) A Bidirectional Approach to the Collatz Conjecture; doi:10.20944/preprints202505.2268.v2 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2510.06736 | Christos N. Efrem (2025) Functional Equations for Generalized Collatz Dynamics Using Integral Representations and Residue Calculus; arXiv:2510.06736 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3157145095 | Alf Kimms (2021) The structure of the 3x + 1 problem; doi:10.5614/ejgta.2021.9.1.14 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1010.6206 | Masayoshi Kaneda (2015) Two Remarks on the Collatz Cycle Conjecture; arXiv:1010.6206 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1503.04661 | Michael A. Idowu (2015) On the Foundations of the Theory of a new Collatz Based Number System; arXiv:1503.04661 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3054800523 | Amauri Gutierrez (2020) Collatz conjecture revisited: an elementary generalization; doi:10.2478/ausm-2020-0007 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1902.07312 | Erhan Tezcan (2019) On Collatz Conjecture; arXiv:1902.07312 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1907.07088 | Zenon B. Batang (2019) Integer patterns in Collatz sequences; arXiv:1907.07088 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1510.01274 | Maya Mohsin Ahmed (2015) A window to the Convergence of a Collatz Sequence; arXiv:1510.01274 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-0704.1057 | Diego Ernesto Dominici (2007) Working with 2s and 3s; arXiv:0704.1057 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2999115804 | Maya Mohsin Ahmed (2021) Two different scenarios when the Collatz Conjecture fails; doi:10.31559/glm2021.11.2.4 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2108.13845 | A. Bouhamidi (2021) On a general Syracuse problem with conjectures; arXiv:2108.13845 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4220700810 | Michael Williams (2022) Collatz Conjecture: An Order Machine; doi:10.20944/preprints202203.0401.v2 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1703.03918 | Livio Colussi (2017) Some contributions to Collatz conjecture; arXiv:1703.03918 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4318485496 | Kamal Barghout, Wadii Hajji, Nidal Abu-Libdeh (2023) Statistical Analysis of Descending Open Cycles of Collatz Function; doi:10.3390/math11030675 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1811.00384 | George M. Georgiou (2018) Encoding and Visualization in the Collatz Conjecture; arXiv:1811.00384 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4395024191 | A. Bouhamidi (2024) Weak and strong admissible triplets associated to Collatz like map; OpenAlex W4395024191 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1611.03919 | Aalok Thakkar, Mrunmay Jagadale (2016) Additive Collatz Trajectories; arXiv:1611.03919 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4404282666 | Petro Kosobutskyy, Natalia Nestor (2024) ON THE MATHEMATICAL MODEL OF THE TRANSFORMATION OF NATURAL NUMBERS BY A FUNCTION OF A SPLIT TYPE; doi:10.23939/cds2024.02.044 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3092595476 | Sensen Chen, Qing‐You Sun, Yushu Zhu (2020) THE PERIODICITY TO A KIND OF GENERALIZED COLLATZ PROBLEM; doi:10.18642/jantaa_7100122089 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2403.19699 | Eric Sakk (2024) Symbolic Dynamic Formulation for the Collatz Conjecture: I. Local and Quasi-global Behavior; arXiv:2403.19699 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2165199995 | de Bmm Benne Weger (2013) Het 3n+1-vermoeden; OpenAlex W2165199995 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2406.08498 | Pietro Paparella (2024) A matricial view of the Collatz conjecture; arXiv:2406.08498 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2619495809 | Stéphane Douady, Audrey Manning (2014) On the structure of the (3n+1)/2d(n) iteration problem Part I : Prediction of forward iterations; OpenAlex W2619495809 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1911.09624 | Mario Weitzer (2019) An introduction to $p$-adic systems: A new kind of number systems inspired by the Collatz $3n+1$ conjecture; arXiv:1911.09624 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2007.02031 | Fabrizio Luccio (2020) Some considerations on Collatz conjecture; arXiv:2007.02031 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2202.04441 | Ruslan Abdulovich Sharipov (2022) Evolution patterns in Collatz problem; arXiv:2202.04441 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4319443251 | Vitaly Hnatenko (2023) On Collatz conjecture; doi:10.31219/osf.io/u24gq [corpus snowball, abstract-level only] | yes | stub |
| oa-w4362660627 | Gaurav Goyal (2023) Resolution of the $3n+1$ Problem Using Inequality Relation Between Indices of 2 and 3; doi:10.20944/preprints202304.0093.v6 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4378835043 | HUANG Qingxue (2023) A Proof of Collatz Conjecture; doi:10.20944/preprints202305.2161.v2 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-0809.4187 | Jiho Kim (2008) Coinductive properties of Lipschitz functions on streams; arXiv:0809.4187 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1512.05438 | Denis Martínez Tápanes, José Enrique Martínez Serra (2015) Some elements of a possible demonstration of the Collatz conjecture; arXiv:1512.05438 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4388275487 | Vitaly Hnatenko (2023) Proof of Collatz conjecture; doi:10.31219/osf.io/bc4fe [corpus snowball, abstract-level only] | yes | stub |
| oa-w4395659379 | A. Bouhamidi (2024) Two general and curious conjectures like Collatz's; OpenAlex W4395659379 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1807.00908 | David Barina (2018) $7x\pm1$: Close Relative of Collatz Problem; arXiv:1807.00908 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4400585840 | Gaurav Goyal (2024) $2^m - 1$ as the Integer Formulation to Govern the Dynamics of Collatz-Type Sequences; doi:10.20944/preprints202407.0961.v5 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4401128964 | Gaurav Goyal (2024) Crafting Integers That ‘May’ Diverge for Collatz Sequence; doi:10.20944/preprints202407.2192.v2 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2112.12962 | Daohang Sha (2021) On the Bounds of Stopping and Cycle Numbers in the Collatz Process; arXiv:2112.12962 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4401588588 | Haruhiro Shiraishi, Hajime Shiraishi (2024) Simplified Proof of the Collatz Conjecture Using Regularity General solution‐Calculation Method by Multiples of 6 and Remainder; doi:10.20944/preprints202408.0021.v1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4402075317 | Gaurav Goyal (2024) General Dynamics and Generation Mapping for Collatz-Type Sequences; doi:10.20944/preprints202408.2050.v5 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2305.10117 | Giulio Masetti (2023) A new conjecture equivalent to Collatz conjecture; arXiv:2305.10117 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4411855685 | Eric Sakk (2025) Symbolic Dynamic Formulation for the Collatz Conjecture: II. Quasi-Global Behavior; doi:10.20944/preprints202506.2510.v1 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2308.01214 | Juan Rojas (2024) An Optimal Convergent Collatz Algorithm; arXiv:2308.01214 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4416022755 | Poorak Gupta, Rajeev Jha (2025) Investigating Anomalous Behavior in the Collatz Conjecture: Prime Factor Influence and Power Laws; doi:10.63363/aijfr.2025.v06i06.1880 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2409.07929 | Gaurav Goyal (2024) General Dynamics and Generation Mapping for Collatz-type Sequences; arXiv:2409.07929 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4407685408 | Eduardo Diedrich (2025) A Complete Proof of the Collatz Conjecture Using Generator Functions; doi:10.20944/preprints202502.1308.v2 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4407777176 | Eduardo Diedrich (2025) The Collatz Conjecture: A Complete Proof Through Bounded Sequence Analysis; doi:10.20944/preprints202502.1495.v2 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2506.21728 | Leonard Ben Aurel Brauer (2025) A Finite-State Symbolic Automaton Model for the Collatz Map and Its Convergence Properties; arXiv:2506.21728 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4416390495 | James Hateley (2025) The Collatz Conjecture and the Spectral Calculus for Arithmetic Dynamics; doi:10.20944/preprints202511.1440.v6 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7160146521 | David Mailland, Petro Kosobutskyy (2026) MODELLING THE COLLATZ PROBLEM FROM A JACOBSTHAL VIEWPOINT; doi:10.23939/cds2026.01.049 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2602.05732 | David Barina, W.C. Maat (2025) 3n + 3k Problem; arXiv:2602.05732 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2112053931 | Jean Paul Van Bendegem (2005) The Collatz conjecture. A case study in mathematical problem solving; doi:10.12775/llp.2005.002 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3173269693 | Matthew Cook, Tristan Stérin, Damien Woods (2021) Small Tile Sets That Compute While Solving Mazes; doi:10.3929/ethz-b-000507062 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2142415965 | Edward G. Belaga, Maurice Mignotte (2006) Walking Cautiously Into the Collatz Wilderness: Algorithmically, Number Theoretically, Randomly; doi:10.46298/dmtcs.3512 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2095491956 | Pavlos Bahia Konstadinidis (2006) The real 3x+1 problem; doi:10.4064/aa122-1-3 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2512.13760 | Liu Chunlei (2025) Counting the Collatz numbers; arXiv:2512.13760 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4396678909 | Eduardo Diedrich (2024) The Collatz Conjecture: A New Proof Using Algebraic Inverse Tree; doi:10.51483/ijpamr.4.1.2024.34-79 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3119950475 | Mert Özkenar (2020) Collatz Konjektürü’nün Bilgisayar Programı ile Hesaplanmasında Parite Sekansı Yöntemi Yaklaşımı; doi:10.26650/acin.843275 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4387960672 | Jinqing Zhang, Xintong Zhang (2023) Collatz Iterative Trajectories of All Odd Numbers Attain Bounded Values; doi:10.4236/jamp.2023.1110200 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2003.14153 | Jean‐Jacques Daudin (2020) $3n+1$ problem: an heuristic lower bound for the number of integers connected to 1 and less than $x$; arXiv:2003.14153 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2105.11334 | Rolf Bruun (2021) Explanation of the Dynamics involved in the 3N+1 Problem A proof for The Collatz Conjecture; arXiv:2105.11334 [corpus snowball, abstract-level only] | yes | stub |
| oa-w1651578591 | H. Gopalkrishna Gadiyar, K. M. Sangeeta Maini, Ramanathan Padma (2009) What is the inverse of repeated square and multiply algorithm?; doi:10.4064/cm116-1-1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4402876478 | Zeraoulia Rafik (2024) Chaotic Dynamics, Sequence Density, and Chaos Suppression: A Study in Euclidean and Riemannian Spaces Inspired by Collatz-like Problems; doi:10.20944/preprints202409.1772.v1 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2005.00346 | Robert G. Santos (2020) On the Collatz general problem $qn+1$; arXiv:2005.00346 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4410860620 | Abdeslam Aabidi El Moussati (2025) Symbolic Resolution of the Odd Perfect Number Problem and the Collatz Conjecture via the Abdeslam Irreducible Order of Naturals (AION); doi:10.33774/coe-2025-p1rkk [corpus snowball, abstract-level only] | yes | stub |
| oa-w4415273560 | Shang Yu Chen (2025) Entropic Flow and Prime-Domain Computation: A Structural Study of the Collatz Dynamics; doi:10.33774/coe-2025-hr899 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2102.02650 | Benyamin Khanzadeh Holasou (2021) Collatz mapping on $\mathbb{Z}/10\mathbb{Z}$; arXiv:2102.02650 [corpus snowball, abstract-level only] | yes | stub |
| oa-w366501473 | 敏夫 浦田 (2013) Cesàro Means Arising from Iteration of the Speeded-up Collatz Function; OpenAlex W366501473 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7167246080 | Payam Danesh (2026) Proposed framework on Collatz conjecture; doi:10.33774/coe-2026-5k4jv [corpus snowball, abstract-level only] | yes | stub |
| oa-w7125396613 | Michael O'Loughlin (2025) The structure behind the Collatz algorithm; doi:10.23755/rm.v55i0.1711 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7225635417 | P. S. Kosobutskyy, M. S. Karkulovska (2026) Statistical Analysis of Direct and Reverse Transformation of Discrete Data in Dynamic Systems; doi:10.23939/mmc2026.04.1089 [corpus snowball, abstract-level only] | yes | stub |
| oa-w1561973378 | Kenneth G. Monks (2002) 3x+1 Minus the +; doi:10.46298/dmtcs.297 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1909.13218 | Longjiang Li (2019) Determining monotonic step-equal sequences of any limited length in the Collatz problem; arXiv:1909.13218 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7215136058 | Kannan. T, Chinnadurai Ganesa Moorthy (2016) Two Methods to Approach Collatz Conjecture; OpenAlex W7215136058 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7215203439 | Kannan. T, Chinnadurai Ganesa Moorthy (2016) Collatz Conjecture for Modulo an Integer; OpenAlex W7215203439 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4410177203 | D. Merlini, Luca Rusconi, Sala Massimo (2025) Collatz Sequence: Negative Parity Invariance, Saturation Point, and Cycles; doi:10.35629/0743-11043641 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7215312741 | Kannan. T, Chinnadurai Ganesa Moorthy (2016) A Right Inverse Function for Collatz Function; OpenAlex W7215312741 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4401626025 | Giovanny Fuentes (2024) The Collatz Conjecture "The Nonexistence of Divergent Orbits, through a Dynamic Diophantine Linear Analysis of Codification; doi:10.20944/preprints202408.0985.v5 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7213570824 | Alexander Kolpakov, Humam Al Jumas, Yi Den Luo (2026) Phase Structure, Trajectory Entanglement, and the Origin of Bimodality in the Collatz Map; OpenAlex W7213570824 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4404343528 | Maher Ali Rusho (2022) The Collatz Conjecture: A Case Study in Mathematical Problem Solving; doi:10.21275/sr22404165330 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3000001977 | Nik Lygerōs, Olivier Rozier (2019) Paramétrisation du problème 3x+1 sur la droite réelle : diagramme de phase, renormalisation et intervalles errants; OpenAlex W3000001977 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1503.03658 | Aristides V. Doumas, Vassilis G. Papanicolaou (2015) A randomized version of the Collatz 3x+1 problem; arXiv:1503.03658 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7203532724 | Najeem Ziauddin (2026) A Family of Hailstone Maps on the Primes; doi:10.36948/ijfmr.2026.v08i04.85803 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4403205935 |  (2024) None; doi:10.59973/ipil.v2.i3.y2024 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7151966195 | Vincent Béhani (2023) Étude de la Conjecture de Syracuse et des opérateurs de Bishop du point de vue de la dynamique linéaire; doi:10.70675/ea85b41aze6b7z44b9zb487zbede92fa1743 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1311.5690 | Bojin Zheng, Yangqian Su, Hongrun Wu (2013) The Ergodicity of the Collatz Process in Positive Integer Field; arXiv:1311.5690 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3116838475 | Luis Fernando Mejías, Jorge Enrique Vielma, Ángel Guale (2020) A Topological Path to the Collatz Conjecture: A historical point of view; doi:10.37622/adsa/15.2.2020.143-151 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2611.11641 | Volkan Dağlı, Zerrin Dağlı, Daghan Dagli (2026) Spectral Stability, Fatou Basin Contraction, and Machine-Checked Multipliers in Holomorphic Extensions of Generalized Collatz Dynamics; arXiv:2611.11641 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2107.05629 | Raouf Rajab (2021) The sequence of Collatz functions, exceptionality of the 3n+1 function and the notion of Collatz generalized Matrix; arXiv:2107.05629 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7224027905 | Hassan Douzi (2026) Une borne explicite de complexité des itinéraires de parité pourles trajectoires non bornées de Syracuse; OpenAlex W7224027905 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7240562785 | Dylan MOTIMBA (2026) On the integers under Syracuse: Combinatorial and set-theoretic perspectives; doi:10.33774/coe-2026-103c7 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2302.01904 | Zeraoulia Rafik (2023) Amazing behavior and transition to chaos of some sequences using Collatz like problems and Quibic duffing; arXiv:2302.01904 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7224036348 | Hassan Douzi (2026) Parity-Word Complexity and Exponent Growth in Non-Bounded Collatz Orbits; OpenAlex W7224036348 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3165358022 | Zuojun Hu (2021) The Analysis of Convergence for the 3X + 1 Problem and Crandall Conjecture for the aX + 1 Problem; doi:10.4236/apm.2021.115027 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7242054643 | Hassan Douzi (2026) Parity-Word Complexity and Exponent Growth in Non-Bounded Collatz Orbits; OpenAlex W7242054643 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4404280453 | Petro Kosobutskyy, Dariya Rebot, Bartłomiej Guzowski (2024) STATISTICAL MODELING OF κ·q±1 DISCRETE DATA TRANSFORMATION SYSTEMS; doi:10.23939/cds2024.02.061 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2003.07708 | Danial Karami (2020) A new method to prove the Collatz conjecture; arXiv:2003.07708 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2998539786 | Diego Renza, Jaisson Vargas, Dora M. Ballesteros (2019) Robust Speech Hashing for Digital Audio Forensics; doi:10.3390/app10010249 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2110.12228 | Jaume Llibre, Clàudìa Valls (2021) A note on the $3x+1$ conjecture; arXiv:2110.12228 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2963747283 | W. B. Vasantha Kandasamy, Ilanthenral Kandasamy, Florentín Smarandache (2017) The 3n p Conjecture: A Generalization of Collatz Conjecture; doi:10.22147/jusps-a/290207 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2603.04479 | Nicolò Bonacorsi, Matteo Bordoni (2026) Bayesian Modeling of Collatz Stopping Times: A Probabilistic Machine Learning Perspective; arXiv:2603.04479 [corpus snowball, abstract-level only] | yes | stub |
| oa-w780562214 | David A Stroup (2006) Collatz’s Problem and Encoding Vectors; OpenAlex W780562214 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2212.00073 | Naouel Boulkaboul (2022) $3n+3^k$: New Perspective on Collatz Conjecture; arXiv:2212.00073 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2927674644 | Nicholas R. Wright (2019) On the ABC Conjecture: The Iron Law of Sines, or Using Collatz Conjecture to solve the ABC Conjecture; OpenAlex W2927674644 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2612387938 | W. B. Vasantha Kandasamy, K. Ilanthenral, Florentín Smarandache (2016) Modified Collatz Conjecture Or (3A + 1) + (3B + 1)I Conjecture For Neutrosophic Numbers 〈Z ∪ I〉; doi:10.5281/zenodo.570883 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4411386951 | Lionel Laurore (2025) On the Link between Stopping Time and Non-Trivial Cycles in the Collatz Problem; doi:10.4236/apm.2025.156018 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2209.05995 | H. Nelson Crooks, Chigozie Nwoke (2022) Collatz Conjecture: Patterns Within; arXiv:2209.05995 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7164738450 | Ramon Carbó‐Dorca (2026) Natural Numbers Generalized Parity, and the Collatz Algorithm; doi:10.33187/jmsm.1817738 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4416652618 | Dyaln Motimba (2025) All Orbits of the Collatz Map Attain the Trivial Cycle 4 2 1; doi:10.33774/coe-2025-z482f [corpus snowball, abstract-level only] | yes | stub |
| oa-w7169754981 | Dylan MOTIMBA (2026) All orbits of the collatz map attain the trivial cycle 4 2 1: A proof via the theory of huts and 2-adic classification classes; doi:10.33774/coe-2026-zw9t8 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2511.17650 | Francisco Alegría, Matías Morales, Claudio Muñoz (2025) A note on two Collatz evolution flows; arXiv:2511.17650 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7203465332 | Idris Ali Shaik (2026) Polylogarithmic Descent for Almost All Collatz Orbits in Natural Density; doi:10.2139/ssrn.7290240 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3128429815 | J. A. Tenreiro Machado, Alexandra M. Galhano, Daniel Cao Labora (2021) A Clustering Perspective of the Collatz Conjecture; doi:10.3390/math9040314 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4410907702 | Emilio A. Diarte-Carot (2025) Solving the Collatz Conjecture, Using Gaussian Arithmetic; doi:10.4236/jamp.2025.135109 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2607.24844 | Carlos Fernández, Santiago González-Varas Ibáñez (2026) Christoffel words as extremal structures in Collatz dynamics; arXiv:2607.24844 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4282567248 | Mercedes Orús–Lacort, Christophe Jouis (2022) Analyzing the Collatz Conjecture Using the Mathematical Complete Induction Method; doi:10.3390/math10121972 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2951373700 | Wei Ren (2019) Reduced Collatz Dynamics Data Reveals Properties for the Future Proof of Collatz Conjecture; doi:10.3390/data4020089 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2403.04777 | Ali Ebnenasir (2024) Specifying and Verifying the Convergence Stairs of the Collatz Program; arXiv:2403.04777 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4396228929 | Youngik Lee (2024) Numerical Approach on Collatz Conjecture; doi:10.20944/preprints202404.1570.v2 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1912.05942 | Venkatesulu Mandadi, Devi Paramwswari (2019) Verification of Collatz Conjecture: An algorithmic approach based on binary representation of integers; arXiv:1912.05942 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7124277717 | Raoul Bianchetti (2026) A Dissipative Informational Geometry of the Collatz Map : Informational Curvature and Subcritical Dynamics; doi:10.20944/preprints202601.0977.v1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7160625807 | Mohamed Abdelwahab (2026) Discrete Algorithmic Physics: A Founding Framework Establishing the Mechanical Laws of Algorithmic Descent Through Cross-Algorithm Verification and Formal Proof; doi:10.55277/researchhub.47g3z7qa.1 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1205.0845 | Lizhi Du (2012) Method Study on the 3x+1 Problem; arXiv:1205.0845 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7164855642 | Evangelos Melas, Nick Poulios (2026) Predicting extreme stopping time behavior in the Collatz system: A probabilistic and statistical approach; doi:10.3934/jdg.2026037 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2310.13930 | Abdelrahman Ramzy (2023) Note on Collatz conjecture; arXiv:2310.13930 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2601.03297 | Eduardo Santana (2026) Thermodynamic Dictionary for Partitioned Dynamical Systems; arXiv:2601.03297 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4401153180 | Kirk O. Hahn (2024) Analysis of Collatz Conjecture Rules; doi:10.47260/tma/1411 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4413300398 | Kirk O. Hahn (2025) Collatz Conjecture Is True for All Positive Integers; doi:10.20944/preprints202508.0891.v2 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4413779548 | David Mailland, Iwona Grobelna (2025) A Novel Approach to the Collatz Conjecture with Petri Nets; doi:10.3390/info16090745 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1605.02634 | Peter Hellekalek (2016) On the 3x+1 conjecture; arXiv:1605.02634 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4407043809 | H R Vidyashree (2025) Visualizing and Proving the Collatz Conjecture: Ananta-Graph Approach; doi:10.52783/cana.v32.3215 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2601.15463 | A. Karras, Benne de Weger (2026) Determinants of modular Collatz graphs and variants; arXiv:2601.15463 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4317401290 | Ramon Carbó‐Dorca (2023) Collatz Conjecture Redefinition on Prime Numbers; doi:10.4236/jamp.2023.111011 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7241605232 | Tyler B. Hughes (2026) The Ouroboros Conjecture: Competing Attractors in Base 10 Among Last-Digit Collatz Maps; doi:10.5281/zenodo.24673248 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4309271026 | Ramon Carbó‐Dorca, Carlos Castro Perelman (2022) Boolean Hypercubes, Classification of Natural Numbers, and the Collatz Conjecture; doi:10.33187/jmsm.972781 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3203286788 | Hongyuan Ye (2020) The Proof of Collatz Conjecture; doi:10.21203/rs.3.rs-30443/v1 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1905.07575 | Heinz Ebert (2019) A Graph Theoretical Approach to the Collatz Problem; arXiv:1905.07575 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7164488257 | Petro Kosobutskyy, David Mailland (2026) Jacobsthal Trees and Generalized $\kappa x \pm 1$ Transformations; doi:10.33434/cams.1903798 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2603.25753 | Edward Y. Chang (2026) A Structural Reduction of the Collatz Conjecture to One-Bit Orbit Mixing; arXiv:2603.25753 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4409638145 | Kazuhito Owada (2025) Collatz Trees: A Structural Framework for Understanding the 3x+1 Problem; doi:10.20944/preprints202504.1491.v5 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-nlin_0502061 | M. Bruschi (2005) Two Cellular Automata for the 3x+1 Map; arXiv:nlin/0502061 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4410027945 | Petro Kosobutskyy, Oksana Oborska, Bohdan Vasylyshyn (2025) JACOBSTHAL RECURRENT NUMBERS AS A PLATFORM FOR TRANSFORMATIONS K·Q±1; doi:10.23939/cds2025.01.288 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1610.02545 | Daniel Nichols (2016) Analogues of the 3 x + 1 Problem in Polynomial Rings of Characteristic 2; arXiv:1610.02545 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4411784391 | Sebastien Riche (2025) PARTIAL SUMS OF THE 3X+1 ACCUMULATION TERM; doi:10.33774/coe-2025-f00x5-v3 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4408493818 | Petro Kosobutskyy (2025) The Jacobsthal-Collatz-Terras model of conjecture the natural numbers in κq + 1 problems; doi:10.59400/jam1767 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3203052559 | David C. Kay (2021) Collatz Sequences and Characteristic Zero-One Strings: Progress on the 3x + 1 Problem; doi:10.4236/ajcm.2021.113015 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2306.15284 | Olivier Rozier (2025) Are the Collatz and abc Conjectures Related?; arXiv:2306.15284 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4389402864 | Petro Kosobutskyy, Volodymyr Karkulovskyy (2023) RECURRENCE AND STRUCTURING OF SEQUENCES OF TRANSFORMATIONS 3N + 1 AS ARGUMENTS FOR CONFIRMATION OF THE СOLLATZ HYPOTHESIS; doi:10.23939/cds2023.01.028 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2010.12987 | John Leventides, Costas Poulios (2021) Koopman Operators and the $3x+1$-Dynamical System; arXiv:2010.12987 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2200004729 | Antoine Mhanna (2014) The Collatz Conjecture; OpenAlex W2200004729 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1412.0519 | Mike Winkler (2014) Fibonacci Enumeration of Residue Classes via Forbidden Binary Factors; arXiv:1412.0519 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1905.08462 | Feng Pan, Jerry Paul Draayer (2019) A polynomial approach to the Collatz conjecture; arXiv:1905.08462 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1910.08497 | Pablo Castañeda (2019) A dynamical approach towards Collatz conjecture; arXiv:1910.08497 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1511.05893 | Steffen Kionke (2016) A geometric approach to divergent points of higher dimensional Collatz mappings; arXiv:1511.05893 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1404.2710 | Wolfdieter Lang (2014) On Collatz' Words, Sequences and Trees; arXiv:1404.2710 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2321435330 | Sebastian Hebda (2013) On the Collatz conjecture; doi:10.4064/cm133-2-5 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2104.03162 | Raouf Rajab (2021) The fundamental properties characterizing the structural behaviors of Collatz sequences; arXiv:2104.03162 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2208.11801 | Idris Assani, Ethan Ebbighausen, Anand Hande (2022) Syracuse Maps as Non-singular Power-Bounded Transformations and Their Inverse Maps; arXiv:2208.11801 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-math_0612228 | Manfred Trümper (2006) Handles, Hooks, and Scenarios: A fresh Look at the Collatz Conjecture; arXiv:math/0612228 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2988943466 | SanMin Wang (2019) An E-Sequence Approach to the 3x + 1 Problem; doi:10.3390/sym11111415 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2308.00644 | Melvyn Bernard Nathanson (2024) Permutation patterns of the iterated Syracuse function; arXiv:2308.00644 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3016240018 | Tibor Katriňák, Branislav Rovan, Oto Strauch (1999) Professor Ivan Korec died; OpenAlex W3016240018 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2297343168 | Jaume Llibre (2008) La conjectura 3x+1 i els límits de la matemàtica; OpenAlex W2297343168 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2310.08749 | Idris Assani, Ethan Ebbighausen (2023) On the Convergence of the Density of Terras' Set; arXiv:2310.08749 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1909.00213 | Tremblay, Robert (2019) Generalized 3x + 1 Mappings : counting cycles; arXiv:1909.00213 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2010.07294 | John Cooper Faile (2020) Density of Collatz Trajectories; arXiv:2010.07294 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1708.04615 | Perez, Juan A. (2017) Collatz Conjecture: Is It False?; arXiv:1708.04615 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3095073502 | Hubert Schaetzel (2020) Collatz conjecture : Geography of the Pascal trihedron.; OpenAlex W3095073502 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1901.01159 | John G. Koelzer, D. J. Welling (2019) An Investigation of the Collatz Conjecture; arXiv:1901.01159 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3169986125 | Lionel Laurore (2020) Stopping Times of Syracuse Integer Sequences on ℤ/2^n ℤ; OpenAlex W3169986125 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1910.11798 | Tremblay, Robert (2019) Generalized 3x+1 Mappings : convergence and divergence; arXiv:1910.11798 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4392636752 | Hassan Douzi (2024) A new method for an elementary proof of the Syracuse conjecture; OpenAlex W4392636752 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2007.02344 | Tremblay, Robert (2020) Distribution function; arXiv:2007.02344 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4392934291 | Hubert Schaetzel (2024) Winning tickets from two Collatz graphs' structures.; OpenAlex W4392934291 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4393230439 | Jonathan Jared Wilson (2024) Collatz solution Collatz the Fact!; doi:10.31219/osf.io/7adfb [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2104.10681 | Tremblay, Robert (2021) The 3x+1 and 5x+1 Problems; arXiv:2104.10681 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4403514057 | Sutthipong Sindee, PARINYA SA NGIAMSUNTHORN, Songpon Sriwongsa (2024) Periodic cycles for an extension of generalized $3x + 1$ functions; doi:10.37193/cjm.2024.03.12 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4394934157 | Pradhyumnaa Ganapathi Subramanian (2024) Two Paths to Convergence: Observations of the Collatz Conjecture; doi:10.31219/osf.io/25w7b [corpus snowball, abstract-level only] | yes | stub |
| oa-w4407444415 | Fouad Bouyahbar (2025) Une démonstration symbolique de la décroissance des itérations de Collatz pour les entiers extrêmes; OpenAlex W4407444415 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2205.12724 | Hassan Douzi (2022) Convergence of some perturbed sequences of rational powers and application to syracuse problem; arXiv:2205.12724 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4415588913 | Shang Yu Chen (2025) The Global Divisor Rate and the Singular Boundary r=\log_2 3: Toward Structural Completeness in Collatz Dynamics; doi:10.33774/coe-2025-81rq5 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7138891976 | Shang Yu Chen (2026) Convergence and Affine–Dyadic Boundary Dynamics in the General System Qn+x; doi:10.33774/coe-2026-g3wpj-v4 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2506.01830 | Ritesh Dwivedi, Yadav, Rohit (2025) A Divisor-Sum Analogue of the Collatz Map; arXiv:2506.01830 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7240842786 | Tim Lethen (2026) Algorithmic Compressibility and the Collatz Conjecture; OpenAlex W7240842786 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2601.12772 | Madhav Dhiman, Rohan Pandey (2026) Logical Undefinability of the Generalized Collatz Transition Relation in Büchi Arithmetic; arXiv:2601.12772 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4245478696 | Srdjan Kadić, Savo Tomovic (2019) Computer-Based Validation of 3n+1 Hypothesis for Numbers 3n−1; doi:10.17559/tv-20161108221649 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2607.01718 | Jennifer Williams (2026) A Coordinate System for Collatz Dynamics; arXiv:2607.01718 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2612.13882 | Oleg Vasilyev (2026) Real step maps: a Terras theorem and a map whose orbits almost all diverge; arXiv:2612.13882 [corpus snowball, abstract-level only] | yes | stub |
| oa-w1819705697 | Mohamed Sghiar (2009) La relativité et la théorie des nombres; OpenAlex W1819705697 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7242198215 | Tyler B. Hughes (2026) Breaking the One-Window Barrier for Classical Collatz Infinite Stopping Times; doi:10.5281/zenodo.24758732 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2904079331 | Mohamed Sghiar (2018) L' attraction des nombres par la force Syracusienne .; doi:10.13140/rg.2.2.14950.06722/1 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2312.00390 | Angelot Behajaina, Elad Paran (2024) The Collatz map analogue in polynomial rings and in completions; arXiv:2312.00390 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4412813538 | Zhandos Yessenbayev, Zhanibek Kozhirbayev (2025) Modeling of Collatz Sequences in Base-6 Using Markov Chains; doi:10.20944/preprints202507.2294.v1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4407444408 | Marko V. Jankovic (2025) Modified Collatz Method; OpenAlex W4407444408 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7131617205 | Sebastien Riche (2026) 3X+1 cycles having length k=⌈i log_2(3)⌉; doi:10.33774/coe-2026-6tt9p-v2 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1402.1979 | Nik Lygerōs, Olivier Rozier (2014) Dynamique du problème $3x+1$ sur la droite réelle; arXiv:1402.1979 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7150157892 | Jaba Tqemaladze (2026) Collatz Dynamics as a Ze-System; doi:10.65649/1dewcc43 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7131860744 | Michael Mark Anthony (2026) Two-Field Integer Propagation Modeland a Riemann–P Realization of Collatz Dynamics; doi:10.20944/preprints202602.1977.v1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7203701957 | Rajitha Ranasinghe, Vikum Bandara (2026) Collatz conjecture–driven cryptographic framework; doi:10.47974/jdmsc-2232 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7148885104 | Ammar HAMDOUS (2026) A Structural Approach to the Collatz Conjecture via the Binary Singularity; doi:10.33774/coe-2026-0vqfn [corpus snowball, abstract-level only] | yes | stub |
| oa-w7131673006 | Yassine Larbaoui (2026) New Algebraic Proofs on the Correctness of Collatz Conjecture basing on New Unified Formulas along with Computational Results which Provide Insights on Prime Numbers; doi:10.14445/22315373/ijmtt-v72i1p105 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4408194682 | <p>Chao Chen</p> (2025) Proof of the Collatz Conjecture; doi:10.25236/ajms.2025.060104 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4213416887 | Masashi Furuta (2022) Proof of Collatz Conjecture Using Division Sequence; doi:10.4236/apm.2022.122009 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4390851584 | Fabio Briscese, Francesco Calogero (2024) Conjectures analogous to the Collatz conjecture; doi:10.46298/ocnmp.11118 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4396812390 | Fidan Nuriyeva (2024) ON THE GRAPH REPRESENTATION OF THE 3n + 1 CONJECTURE; doi:10.62476/jmte9125 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2511.10811 | François Charton, Ashvni Narayanan (2025) Transformers know more than they can tell -- Learning the Collatz sequence; arXiv:2511.10811 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4404006240 | Xinyi Zhou (2024) Proof of the Collatz Conjecture Using Logical and Probabilistic Approaches; doi:10.33140/jctcsr.03.03.07 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7158597688 | Ricardo Hernandez Reveles (2026) The Null Orbit of the Syracuse Map; doi:10.5281/zenodo.19874522 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2008.13643 | Jan Kleinnijenhuis, Alissa M. Kleinnijenhuis, Mustafa G. Aydogan (2020) Collatz/Bařina a$n$+b conjecture proofs by 16/64: Cayley a$n$+b tree not Cantor-Gödel-Conway-Wolfram undecidable; arXiv:2008.13643 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3035878842 | Idriss Aberkane (2020) L’intersection des arbres 2-3-4-aires complets sur N forme un repère et construit une solution au problème de Syracuse; OpenAlex W3035878842 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2309.09991 | Chin‐Long Wey (2023) The Proof of the Collatz Conjecture; arXiv:2309.09991 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4387897742 | Li Lei (2023) An Asymptotic Approach for the Collatz Conjecture; doi:10.47880/inf2601-01 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2001.00482 | Matt Hohertz, Bahman Kalantari (2020) Collatz polynomials: an introduction with bounds on their zeros; arXiv:2001.00482 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3180605027 | Idriss Aberkane (2020) Endomorphisms of the Collatz quiver; OpenAlex W3180605027 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2008.02161 | Ken Surendran, Desarazu Krishna Babu (2020) Collatz Conjecture: Exposition and Proof Through A Structured Approach; arXiv:2008.02161 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2008.11103 | Anant Gupta (2020) On Cycles of Generalized Collatz Sequences; arXiv:2008.11103 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4404111907 | Durmagambetov A.A, Aniyar Durmagambetova (2024) Collatz Conjecture; doi:10.37394/232020.2024.4.7 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2401.17241 | Manuel Inselmann (2024) Almost all orbits of an analogue of the Collatz map on the reals attain bounded values; arXiv:2401.17241 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3105439449 | Idriss Aberkane (2020) Syracuse is solved.; OpenAlex W3105439449 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3107410920 | Idriss Aberkane (2020) At least almost all Collatz orbits attain bounded values.; OpenAlex W3107410920 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4200468423 | Jorge Crespo (2021) Orbits Theory. A Complete Proof of the Collatz Conjecture; doi:10.33774/coe-2021-9w3gs-v2 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2105.04415 | Tobías Canavesi (2021) The Collatz Network; arXiv:2105.04415 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2209.13541 | Lei Li (2022) A Proof for the Collatz Conjecture; arXiv:2209.13541 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2003.04615 | Jorge Salazar (2020) On the Behavior of Unbounded Collatz Sequences; arXiv:2003.04615 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4302757239 | Jai Sharma, Akshat Jha, Sambhabi Bose (2022) Exploring Algebraic Conditions on Counterexamples of the Collatz Conjecture; doi:10.21203/rs.3.rs-2133810/v1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3216115641 | Jai Sharma, Akshat Jha, Sambhabi Bose (2021) Looping and Divergence in the Collatz Conjecture; doi:10.5281/zenodo.5733840 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4310155638 | Yao Moïse Blewoussi (2022) On the Collatz Conjecture; doi:10.5539/jmr.v14n6p28 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4327613120 | Ünver Çiftçi (2023) Controlling large numbers with smaller ones in the Collatz conjecture: an outline; doi:10.21203/rs.3.rs-2692111/v1 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2006.11634 | Éric Brier, Rémi Géraud, David Naccache (2020) A Fractional $3n+1$ Conjecture; arXiv:2006.11634 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4376473465 | МАОУ «Лицей № 10 г. Советска», Николай Алексеевич Чебаков (2023) АЛГОРИТМ КОЛЛАТЦА; doi:10.46916/11052023-978-5-00174-977-6 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1110.3465 | Shan-Guang Tan (2011) On the solution of the Collatz problem; arXiv:1110.3465 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4398157695 | Bernard Pincent (2024) Une preuve de la conjecture de Collatz fondée sur un graphe binaire, orienté et étiqueté, associé au codage binaire des étiquettes; OpenAlex W4398157695 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4395692237 | Mehdi Khoshakhlagh Varnosfaderani (2024) A Proof of Collatz Conjecture Using Pyramid Fractions; doi:10.33140/ijmn.02.03.01 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4396782125 | M. Urabe, Lei Li (2024) On the Verification and the Estimation for Two Expansion Problems of L. Collatz Conjecture; doi:10.47880/inf2701-01 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4402192491 | Naif Mohammad AL-Shammary (2024) Collatz Conjecture (3N+1) Solution; doi:10.32996/jmss.2024.5.3.3 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4402823362 | Serge Dolgikh (2024) La séquence 3 n + 1 modifiée et nécessité de transitions irrégulières pour une convergence uniforme de la dynamique des grêlons; OpenAlex W4402823362 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4408267081 | Patricio Raúl Vicente (2025) Collatz Conjecture, Cycles, the 4n – 2 Series, and Positions Within the Series; doi:10.20944/preprints202503.0499.v1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4407374164 | Guillermo Wells Abascal, Angel Gabriel Zavala Raus (2025) Monotonicity and Convergence in the Collatz Conjecture: A New Perspective; doi:10.37811/cl_rcm.v8i6.15985 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4408393397 | Amarachukwu Nwankpa (2025) A Proof of the Collatz Conjecture via Complete Set Classification and Unique Cycle Analysis; doi:10.20944/preprints202503.0929.v9 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4409019674 | Faustino Malena (2025) A Proof of the Collatz Conjecture via Thermodynamic Entropy Decay, Modular Arithmetic, and 2-Adic Analysis; doi:10.5539/jmr.v17n1p1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4409204027 | Mohamed Yasser (2025) Recursive Approach for Proving Collatz Conjecture; doi:10.20944/preprints202504.0144.v3 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4414136257 |  (2025) Algorithmic Approach for the Mathematical Representation of the Collatz Procedure; doi:10.62476/jmte.10283 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4402028495 | Emanuel J Thompson (2024) Supplemental Formal statements an analysis of the number groups within the Collatz Conjecture.; doi:10.5281/zenodo.13294860 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7113902152 |  (2025) A Mathematical Representation of the Collatz Conjecture and its Applications; doi:10.30546/macosep2025.1239 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7152050489 | Alexandros Kalafatelis (2026) Uniform-Window Shell Kernels for the Syracuse Map: Renewal Structure and a Primitive-Frequency Obstruction; doi:10.20944/preprints202604.0411.v1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7149876734 | Diogo Caetano Garcia (2026) Structural Study of the Accelerated Collatz Map; OpenAlex W7149876734 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7125518651 |  (2026) SOME MATHEMATICAL NOTATIONS FOR THE COLLATZ PROCEDURE; doi:10.30546/09090.2025.210.032 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7237201721 | Ammar HAMDOUS (2026) A Singularity-Based Generalization of the Collatz Construction to Integer Bases; doi:10.33774/coe-2026-htt4k [corpus snowball, abstract-level only] | yes | stub |
| oa-w7171750948 | Eleonora Catsigeras (2026) La conjetura de Collatz y dinámica de la transformación de Collatz; OpenAlex W7171750948 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7239775704 | Mohsen Keikhaie (2026) An Innovative Perspective on the 3x + 1 Problem through Probabilistic Number Theory; doi:10.21203/rs.3.rs-11831639/v1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2924454642 | Jose Capco (2019) Odd Collatz Sequence and Binary Representations; OpenAlex W2924454642 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7161057532 | Vinay Kumar Havinal (2026) Collatz Stopping Time as a Mathematical Model for Neuronal Refractory Period Duration: A Discrete Dynamical Systems Approach; doi:10.22214/ijraset.2026.81922 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2592401425 | Edward G. Belaga, Maurice Mignotte (2007) The Collatz Problem and Its Generalizations: Experimental Data. Table 1. Primitive Cycles of (3n + d)−mappings; doi:10.13140/2.1.3893.9203 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4318594629 | Baoyuan Duan (2023) A Solution Of The Collatz Conjecture Problem; doi:10.20944/preprints202301.0541.v20 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4414851349 | Josef Kallrath (2025) Large-Number Optimization: Exact-Arithmetic Mathematical Programming with Integers and Fractions Beyond Any Bit Limits; doi:10.3390/math13193190 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7126259064 | Kevin Nwanozie (2026) Affine self similarities and the non existence of non trivia collatz cycles ;a critical analysis; doi:10.33774/coe-2026-14zk2 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4390861509 | Kevin Knight (2025) Collatz high cycles do not exist; doi:10.1016/j.disc.2025.114812 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2608.25791 | Mario DeFranco (2026) A Boolean polynomial operator for the Collatz $3n+1$ problem; arXiv:2608.25791 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7141386590 | Cherkasenko Anatoliy (2025) Proving the correctness of the Collatz hypothesis; doi:10.52754/16948645_2025_4(1)_8 [corpus snowball, abstract-level only] | yes | stub |
| oa-w197714041 | Edward G. Belaga, Maurice Mignotte (2000) Cyclic Structure of Dynamical Systems Associated with $3x+d$ Extensions of Collatz Problem; OpenAlex W197714041 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2169284412 | John L. Simons (2008) Exotic Collatz cycles; doi:10.4064/aa134-3-1 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2103.15554 | Brian M. Gurbaxani (2021) An Engineering and Statistical Look at the Collatz (3n + 1) Conjecture; arXiv:2103.15554 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2983629618 | Lionel Laurore (2019) Eléments de démonstration des conjectures de Collatz et de Kakutani; OpenAlex W2983629618 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2103.12251 | Vinny Pagano (2021) A $p$-adic Approach To Piecewise Polynomial Dynamical Systems; arXiv:2103.12251 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3120529583 | Bishnu Hari Subedi, Ajaya Kumar Singh (2020) 3n+1 Problem and its Dynamics; doi:10.3126/njmathsci.v1i0.34159 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3121115746 | Darrell Cox, Sourangshu Ghosh, Eldar Sultanow (2021) Generalizing Halbeisen's and Hungerbühler's optimal bounds for the length of Collatz cycles to 3 n + c cycles; doi:10.22436/jmcs.024.04.05 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4288088407 | Lionel Laurore (2019) Collatz and Kakutani Conjectures; OpenAlex W4288088407 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2105.03415 | Raouf Rajab (2021) General formulas of global characteristic coefficients of Collatz function; arXiv:2105.03415 [corpus snowball, abstract-level only] | yes | stub |
| oa-w278497717 | Peter Schorer (2015) A Solution to the 3x + 1 Problem; OpenAlex W278497717 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2310402196 | Günter Meinardus (2001) Some Analytic Aspects Concerning the Collatz Problem; OpenAlex W2310402196 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2305.16161 | Eduardo M. K. Souza (2023) Infinity increasing steps on the Collatz sequences; arXiv:2305.16161 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7223144206 | Eric Merle (2026) Minor errata to Halbeisen–Hungerbühler (1997) and Lagarias (1990) on rational Collatz cycles, found while formalising them in Lean 4; doi:10.5281/zenodo.23535497 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7116760376 | Kevin Nwanozie (2025) Finite-Depth Translation Symmetries on Arithmetic Progressions for the 3n+1 Map; doi:10.33774/coe-2025-sx6qt [corpus snowball, abstract-level only] | yes | stub |
| oa-w564754749 | Yukihiro Hashimoto (2013) The van der Corput Embedding of ax + b and its Interval Exchange Map Approximation; OpenAlex W564754749 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4414253493 | Karan Jain (2025) Collatz Dynamics from First Principles: A Fully Explained Reduction via Odd-Step Density and Uniform Dips, with Quantitative Bounds and a Clear Conclusion; doi:10.14445/22315373/ijmtt-v71i8p109 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-cs_9912021 | Neil J. Gunther (1999) Seeing the forest in the tree: applying VRML to mathematical problems in number theory; arXiv:cs/9912021 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7128478402 | Kevin Nwanozie (2026) A Rigorous Framework for the Collatz Conjecture; doi:10.33774/coe-2026-z2kb7 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7207659249 | Tomoaki Mimuro, 滋人 西村, Toyokazu Hiramatsu (2003) コラッツ予想について; doi:10.15002/00024989 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2607.10041 | Oliver Krämer (2026) Adaptive Search in Collatz Exponent-Code Space via 2-adic and 3-adic Constraints; arXiv:2607.10041 [corpus snowball, abstract-level only] | yes | stub |
| oa-w574592170 | Yukihiro Hashimoto (2012) Interval Preserving Map Approximation of 3x + 1 Problem; OpenAlex W574592170 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2208.11082 | Maxwell C. Siegel (2025) The Collatz Conjecture & Non-Archimedean Spectral Theory - Part II - $$\left(p,q\right)$$-Adic Fourier Analysis and Wiener’s Tauberian Theorem; arXiv:2208.11082 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7223726582 | Mario Heinrich Thaler (2025) A delta-recurrence for Winkler's Corollary 9 and a robust implementation for n >= 9; doi:10.5281/zenodo.17278224 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2601.17030 | Maxwell C. Siegel (2026) The Hydra Map and Numen Formalisms for Collatz-Type Problems; arXiv:2601.17030 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4414844291 | Andreas-Stephan Elsenhans (2026) Numerical verification of the Collatz conjecture for billion digit random numbers; doi:10.1007/s40993-026-00811-5 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1404.3054 | Michael Albert, Bjarki Ágúst Guðmundsson, Henning Úlfarsson (2022) Collatz Meets Fibonacci; arXiv:1404.3054 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2580265317 | Takumi Honda, Yasuaki Ito, Koji Nakano (2017) GPU-accelerated Exhaustive Verification of the Collatz Conjecture; doi:10.15803/ijnc.7.1_69 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2155340088 | Artūras Dubickas (2009) ON INTEGER SEQUENCES GENERATED BY LINEAR MAPS; doi:10.1017/s0017089508004655 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7249728146 | Omar Javier Said Duran (2026) On Terras's coefficient stopping time conjecture for Collatz sequences with few local maxima; doi:10.5281/zenodo.25028196 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7250271986 | Omar Javier Said Duran (2026) Injective Collatz orbits: an explicit collision count, a finite normalized limit, and a formally verified reduction to the coefficient stopping time; doi:10.5281/zenodo.25071969 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7214602485 | Omar Javier Said Duran (2026) Arbitrarily long runs of consecutive integers with the same Collatz height; doi:10.5281/zenodo.23003525 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7214645552 | Omar Javier Said Duran (2026) On two conjectures of Wu on consecutive integers of the same height in the Collatz problem; doi:10.5281/zenodo.23003527 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7221079292 | David Leen (2026) Gao's dyadic density-one coalescence conjecture; doi:10.5281/zenodo.23268761 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7221088804 | David Leen (2026) The stochastic 3x+1 model is a theorem: Brownian structure of Collatz orbits; doi:10.5281/zenodo.23268764 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7221196302 | David Leen (2026) Brownian motion in Collatz orbits; doi:10.5281/zenodo.23252394 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7221356756 | David Leen (2026) Extremal stopping-time coefficients for the Collatz map; doi:10.5281/zenodo.23268828 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7246067286 | Zachary S. Ladin (2026) Synchronization constants of Collatz-type maps: a numerical value of E[M], a √log law in the offset, and a universal leading-order law for generalized maps; doi:10.5281/zenodo.24901907 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7221180896 | David Leen (2026) Joint laws and local synchronization for Collatz minima and arrival times; doi:10.5281/zenodo.23268758 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7246965742 | Zachary S. Ladin (2026) Exact synchronization rates for Collatz-type maps; doi:10.5281/zenodo.24908825 [corpus snowball, abstract-level only] | yes | stub |
| oa-w1463032545 | Yasuaki Ito, Koji Nakano (2011) Efficient Exhaustive Verification of the Collatz Conjecture using DSP blocks of Xilinx FPGAs; doi:10.15803/ijnc.1.1_49 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7250261202 | Omar Javier Said Duran (2026) Balanced merging of consecutive integers under the maps (qx+r)/2: the merging equation, single-step families and exact counts beyond negative drift; doi:10.5281/zenodo.25061680 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7250271420 | Omar Javier Said Duran (2026) A formally verified balance criterion for Gao's question on consecutive integers of equal Collatz height; doi:10.5281/zenodo.25058808 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7224769540 | Byoungwoo Lee (2026) Live Collatz Coalescence with Two-Sided Linear Hereditary-Rank Lower Bounds: An Explicit First-Passage Arithmetic Family; doi:10.5281/zenodo.23790755 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7224923476 | Byoungwoo Lee (2026) Balanced Two-Sided Hereditary-Rank Lower Bounds for Live Collatz Coalescences: A Common Rational Anchor for Long Inverse Valuation-One Tails; doi:10.5281/zenodo.23797372 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7221033590 | Hiroyuki Nashida (2026) Natural-number and arctic matrix interpretations alone make no progress, in any dimension, on the Collatz rewriting system; doi:10.5281/zenodo.23147025 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2411.08084 | Takehiko Mori (2025) Application of operator theory for the collatz conjecture; arXiv:2411.08084 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1709.05205 | Jayanta Kumar Das, Sudhakar Sahoo, Sk. Sarif Hassan (2026) Two–Dimensional Discrete Dynamics of Integral Value Transformations; arXiv:1709.05205 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7239821725 | M. Hawarey (2026) Cycles with Exactly Two Amplifications in GCD-Augmented Fibonacci Recurrences; doi:10.65737/airmcs20261088 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2101.06107 | Farzali Izadi (2021) Complete Proof of the Collatz Conjecture; arXiv:2101.06107 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7240095428 | Salem Levinstein (2026) A Counterexample to Vasilyev's Cycle Ratio Inequality 2^l < 3^(a+1) in the Up-Down Graph; doi:10.5281/zenodo.24567318 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1207.0152 | Valerii Salov (2012) Notation for Iteration of Functions, Iteral; arXiv:1207.0152 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4408217355 | Amarachukwu Nwankpa (2025) A Proof of the Collatz Conjecture via Boundedness and Cycle Uniqueness; doi:10.20944/preprints202502.2072.v3 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7214534351 | Hiroyuki Nashida (2026) A power-saving bound, uniform in the endpoint, for Collatz orbits that stay above a fixed barrier; doi:10.5281/zenodo.22986670 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2810041964 | Abdullah N. Arslan (2018) Methods for constructing Collatz numbers; doi:10.7546/nntdm.2018.24.2.47-54 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3123348605 | M. G. E. da Luz, D. M. G. dos Santos, Ernesto P. Raposo (2021) Scale-free behavior in hailstone sequences generated by the Collatz map; doi:10.1103/physrevresearch.3.013073 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7214558835 | Hiroyuki Nashida (2026) A power saving in natural density for generalized Collatz maps; doi:10.5281/zenodo.22986677 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3088982562 | Roger Zarnowski (2020) A refinement of the 3x + 1 conjecture; doi:10.7546/nntdm.2020.26.3.234-244 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1911.01229 | Rafael O. Ruggiero (2019) The relationship between stopping time and number of odd terms in Collatz sequences; arXiv:1911.01229 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2766599828 | Nonvikan Karl-Augustt Alahassa (2017) Arithmétique cantus, graphe de Syracuse, etpreuve de la conjecture de Collatz: A proof of Syracuse/Collatz conjecture; OpenAlex W2766599828 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7234105174 | Justin Bondurant-David (2026) Collatz orbits of almost all primes attain almost bounded values; doi:10.5281/zenodo.24286157 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1907.13302 | Tremblay, Robert (2019) Generalized 3x + 1 Mappings : searching for cycles; arXiv:1907.13302 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2043185883 | Mark Burgin, Cristian S. Calude, Elena Calude (2013) INDUCTIVE COMPLEXITY MEASURES FOR MATHEMATICAL PROBLEMS; doi:10.1142/s0129054113500160 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-0903.4050 | Doron Zeilberger (2009) Teaching the computer how to discover(!) and then prove(!!) (all by itself(!!!)) analogues of Collatz's notorious 3 x + 1 conjecture; arXiv:0903.4050 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2784900129 | Idriss Aberkane (2017) On the Syracuse conjecture over the binary tree; OpenAlex W2784900129 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4281995121 | Idriss Aberkane (2022) Collatz Attractors Are Space-Filling; doi:10.3390/math10111835 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1608.00862 | Jonas Kaiser (2016) On the relationship between the Collatz conjecture and Mersenne prime numbers; arXiv:1608.00862 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4387093792 | Idriss Aberkane (2021) A Collatz Proof from The Book; OpenAlex W4387093792 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4391335911 | Idriss Aberkane (2024) A Limit Lemma for a Furstenberg Arithmetic; OpenAlex W4391335911 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4392574525 | Idriss Aberkane (2024) THE TWIN PRIME, GOLDBACH AND COLLATZ CONJECTURES ARE TRUE; OpenAlex W4392574525 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2104.12135 | Hassan Rezai Soleymanpour (2021) A Proof of Collatz Conjecture Based on a New Tree Topology; arXiv:2104.12135 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4414846019 | Khoa Doãn (2025) Collatz-PoW: A Novel Proof-of-Work System Based on the Collatz Conjecture; doi:10.55277/researchhub.vzqyp4nb.1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2966650585 | Anatoliy Nikolaychuk (2019) Convergence of the Collatz Sequence; doi:10.24297/jam.v17i0.8336 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2101.09719 | Alexander Rahn, Eldar Sultanow, Idriss Aberkane (2021) Collatz convergence is a Hydra game; arXiv:2101.09719 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7235828929 | Yusuke Imai (2026) Geometric Extensions of Dyadic Circular Embeddings to the Integers; OpenAlex W7235828929 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1101.2373 | Kevin P. Thompson (2011) An Alternative Computational Approach to the Collatz Conjecture; arXiv:1101.2373 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7163927561 | Elias De Jesus (2026) The Sturmian–Mahler Edge of the Accelerated Collatz Realizer Problem; doi:10.5281/zenodo.20594173 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2726484486 | Takumi Honda (2017) A Study of Multiple-length Multiplication on the GPU; OpenAlex W2726484486 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1502.05602 | Gogi Pantsulaia (2015) Under Collatz conjecture the Collatz mapping has no an asymptotic mixing property $\pmod{3}$; arXiv:1502.05602 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7127331756 | Péter Kórus (2025) Functions for the $3n+1$-problem; doi:10.15421/242527 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3013234470 | Ji Young Choi (2016) Ternary Modified Collatz Sequences And Jacobsthal Numbers.; OpenAlex W3013234470 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1910.13828 | Theophilus Agama (2019) The theory of the Collatz process and the method of dynamical balls; arXiv:1910.13828 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4363609468 | Petro Kosobutskyy (2022) Comment from article ”Two different scenarios when the Collatz Conjecture fails”; doi:10.31559/glm2022.12.4.4 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4404283178 | Petro Kosobutskyy, Bohdan Vasylyshyn (2024) REFLECTION OF THE 3q±1 PROBLEM ON THE JACOBSTHAL MAP; doi:10.23939/cds2024.02.023 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2902437463 | Dora M. Ballesteros, Jimmy Peña, Diego Renza (2018) A Novel Image Encryption Scheme Based on Collatz Conjecture; doi:10.3390/e20120901 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4407074629 | Bohdan Vasylyshyn, Petro Kosobutskyy (2024) LINEAR RANDOM NUMBER GENERATOR WITH COLLATZ TRANSFORMATION FUNCTION; doi:10.23939/cds2024.03.041 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4205792375 | Yushu Zhu, Sensen Chen, Qing‐You Sun (2021) Convergence of Generalized Collatz Problem in k-Adic Field; doi:10.18642/jantaa_7100122154 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2408.02527 | Yannis Almirantis, Wentian Li (2024) Rich dynamical behaviors from a digital reversal operation; arXiv:2408.02527 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4412728752 | Hayat Rezgui (2025) Some remarkable notes related to the Collatz conjecture; doi:10.31559/glm2025.15.2.3 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2742382790 | Tianshu Zhang (2017) Classify Positive Integers to Prove Collatz Conjecture by the Mathematical Induction; OpenAlex W2742382790 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2068788837 | Jia Wang, Xin Li (2014) Fractal Property for A Novel Function generated by Generalized Approximate 3x+1 Functions; doi:10.2991/mce-14.2014.82 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-math_0608708 | Wang Liang (2006) Collatz's "3x+1" problem and iterative maps on interval; arXiv:math/0608708 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7124439602 | Kevin Nwanozie (2026) A proposed disproof of non trivial.collatz cycles; doi:10.33774/coe-2026-8kcg7 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7154968722 | Kevin K. Knight (2026) A Small Collatz Rule without the Plus One; doi:10.25088/complexsystems.35.1.1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7221317389 | James E. Dunn (2026) An Infinite Counterfamily to a Set Identity in a Recursive Collatz Sieve; doi:10.5281/zenodo.23269834 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-0907.3086 | Roupam Ghosh (2009) New lower bounds for the size of a non-trivial loop in the Collatz 3x+1 and generalized px+q problem; arXiv:0907.3086 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2109.01180 | Quang-Nhat Le, Edward Smith (2021) Observations on cycles in a variant of the Collatz Graph; arXiv:2109.01180 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7203763897 | Emilio A. Diarte-Carot (2026) Another Proof of the Truth of the Collatz Conjecture, Using Gaussian Arithmetic, Probability, and Statistics; doi:10.4236/jamp.2026.148145 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2306.00712 | Benjamin T. Hendel, Rafael O. Ruggiero (2023) Noncommutativity in the analysis of piecewise discrete-time dynamical systems; arXiv:2306.00712 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4391104058 | A Loris (2024) Considerações sabre a Conjectura de Collatz; doi:10.1590/scielopreprints.7664 [corpus snowball, abstract-level only] | yes | stub |
| oa-w178221043 | Zhand Tianshu (2013) A Proof of the Collatz Conjecture; OpenAlex W178221043 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2310.06090 | Kerry M. Soileau (2023) A Necessary Condition on the Collatz Conjecture; arXiv:2310.06090 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2806749088 | Tianshu Zhang (2018) Proofing the Collatz Conjecture by Mathematical Induction; OpenAlex W2806749088 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4410570210 | H R Vidyashree (2025) A Unified Proof of the Collatz Conjecture for Positive and Negative Integers; doi:10.52783/jisem.v10i46s.9219 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2311.16765 | J. Stöckl (2023) Observations towards a proof of the Collatz conjecture using $2^{j}k+x$ number series; arXiv:2311.16765 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4353048407 | Aiman Eid Al‐Rawajfeh (2023) A Conjecture from Collatz Conjecture: Elevation by Folding; doi:10.31559/glm2023.13.1.1 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2209.14230 | Leonel Sternberg (2022) Predictable trajectories of the reduced Collatz iteration and a possible pathway to the proof of the Collatz conjecture (Version 2); arXiv:2209.14230 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4416455062 | Ahmad Abdelhai Moussa (2025) MOUSSA CONJECTURE: INSIGHTS ON THE DYNAMICS OF 3N+1 PROBLEM WITH A PROPOSAL OF A NOVEL REPRESENTATION OF POSITIVE INTEGERS; doi:10.12732/ijam.v38i10s.1034 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2305.01017 | Shouvik Ahmed Antu, Raina Shrimali, Miranda Jones (2023) An Exploration Into the Collatz Conjecture with Changed Parameters; arXiv:2305.01017 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7223752325 | Michael A. Idowu (2026) Canonical Valuation-Block Stratification, Periodic Seed Geometry and Affine Stability in the Collatz Problem; doi:10.5281/zenodo.22678614 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4389352849 | Petro Kosobutskyy, Dariya Rebot (2023) COLLATZ CONJECTURE 3n±1 AS A NEWTON BINOMIAL PROBLEM; doi:10.23939/cds2023.01.137 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2310.13035 | Grażyna Mirkowska, Andrzej Salwicki (2023) Collatz conjecture becomes theorem; arXiv:2310.13035 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3208033829 | Pedro Antonio Solares Hernández (2021) Sets of numbers from complex networks perspective; doi:10.4995/thesis/10251/176015 [corpus snowball, abstract-level only] | no (scan?) | stub |
| arxiv-1403.7425 | Kerstin Andersson (2014) On the Boundedness of Collatz Sequences; arXiv:1403.7425 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4385770782 | Mike Remer (2023) A Comparative Analysis of the New -3(-n) - 1 Remer Conjecture and a Proof of the 3n + 1 Collatz Conjecture; doi:10.4236/jamp.2023.118143 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1911.02400 | Agelos Kratimenos (2019) Proof of the Collatz Conjecture; arXiv:1911.02400 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1811.08500 | Dagnachew Jenber (2018) Collatz Theorem; arXiv:1811.08500 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4394922364 | Budee U Zaman (2024) Revealing a Binary Pattern Validates 3n+1 Problem for All Positive Integers; doi:10.20944/preprints202404.0943.v1 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2103.06931 | Stephen Wolfram (2021) After 100 Years, Can We Finally Crack Post’s Problem of Tag? A Story of Computational Irreducibility, and More; arXiv:2103.06931 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2105.07955 | Fabian S. Reid (2021) The Visual Pattern in the Collatz Conjecture and Proof of No Non-Trivial Cycles; arXiv:2105.07955 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4382727949 | David C. Kay (2023) A Solution to the 3x + 1 Problem; doi:10.4236/ajcm.2023.132020 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2103.03100 | Ramachandra Bhat (2021) Convergence of Collatz Sequences: Procedure to Prove the Collatz Conjecture; arXiv:2103.03100 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2563702370 | Günter Meinardus (1987) Über das Syracuse Problem; OpenAlex W2563702370 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2106.01324 | Raouf Rajab (2021) Classification of Collatz infinite sequences; arXiv:2106.01324 [corpus snowball, abstract-level only] | yes | stub |
| oa-w626505148 | 敏夫 浦田 (2003) The Collatz Problem over 2-adic Integers; OpenAlex W626505148 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2111.07882 | Maxwell C. Siegel (2021) Functional Equations Associated to Collatz-Type Maps on Integer Rings of Algebraic Number Fields; arXiv:2111.07882 [corpus snowball, abstract-level only] | yes | stub |
| oa-w76299774 | R. Zavislak (2013) Collatz Conjecture: Generalizing the Odd Part; OpenAlex W76299774 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2209.03730 | Raouf Rajab (2022) Characteristic numbers and characteristic equations of parity vectors of Collatz sequences; arXiv:2209.03730 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4387395557 | Bülent Sukuşu (2023) Proof of the Collatz Conjecture; doi:10.47260/tma/1331 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4396736008 | Gaurangkumar Girishbhai Patel (2024) Collatz Conjecture Solution; doi:10.60087/jaigs.v1i1.92 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1608.01418 | G. H. S. Costa, A. C. Souza Filho (2016) Collatz Numbers; arXiv:1608.01418 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-0810.5169 | M. Bruschi (2008) A generalization of the Collatz problem and conjecture; arXiv:0810.5169 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7157181847 | Mirzakhmet Syzdykov (2026) Continued Disproof Sentence towards Collatz Conjecture; doi:10.33774/coe-2026-n83nc [corpus snowball, abstract-level only] | yes | stub |
| oa-w7250367154 | Tyler B. Hughes (2026) Almost-Bounded Orbits in Natural Density for the Decimal Last-Digit Ouroboros Map (with a Lean 4 Formalization for Classical Collatz); doi:10.5281/zenodo.25102049 [corpus snowball, abstract-level only] | yes | stub |
| oa-w2738730401 | Farid Baleh (2017) Collatz conjecture The trivial cycle is unique (because a Collatz sequence that becomes periodic converges); OpenAlex W2738730401 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7168164656 | Jaan Allikvere (2026) Almost all Collatz orbits attain almost bounded values in natural density v2; doi:10.5281/zenodo.21340150 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4323316031 | Miguel Cerdá Bennassar (2023) THE COLLATZ CONJECTURE interpreted with graph theory and the properties of the digital root of numbers: an analytical approach.; doi:10.31219/osf.io/c78rt [corpus snowball, abstract-level only] | yes | stub |
| oa-w4400835811 | Ahmet Furkan Gocgen, Emin M. Buyukyayla (2024) Calculation of the Number of Transactions for Collatz Conjecture; doi:10.20944/preprints202407.1312.v1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4409082845 | H R Vidyashree (2025) Some Derived Graphs of Ananta-Graphs; doi:10.52783/pmj.v35.i3s.4246 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7197020748 | Idris Ali Shaik (2026) Quantitative Endpoint Transport for the Collatz Map with a Natural-Density Descent Application; doi:10.5281/zenodo.21825993 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1910.05622 | Vicente Padilla (2019) 3x + 1 Problem. Syracuse Conjecture; arXiv:1910.05622 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1208.2556 | Manfred Bork (2012) On the nonexistence of cycles for the Collatz function; arXiv:1208.2556 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4309542212 | Morad Ali (2022) Proving Collatz Conjecture by finding cycles and diverging seeds; doi:10.21203/rs.3.rs-2288122/v1 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-1706.08399 | Ivan Slapničar (2017) There are no cycles in the $3n+1$ sequence; arXiv:1706.08399 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4206879038 | Fausto Galetto (2019) Syracuse_Collatz Conjecture: Comparison of two Markov approaches towards the proof; OpenAlex W4206879038 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4415448157 | Michael Mark Anthony (2025) The Collatz Conjecture; doi:10.20944/preprints202510.1777.v1 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4288107170 | Fausto Galetto (2019) Proof of Syracuse_Collatz Conjecture by Flow Graphs; OpenAlex W4288107170 [corpus snowball, abstract-level only] | yes | stub |
| oa-w3022262271 | Fausto Galetto (2020) A set of proofs of the Collatz-Syracuse conjecture; doi:10.33774/coe-2020-kqv3h [corpus snowball, abstract-level only] | yes | stub |
| oa-w4206891552 | Fausto Galetto (2019) Collatz Conjecture, new proof by merging into three SuperStates; OpenAlex W4206891552 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7124155084 | Ammar HAMDOUS (2026) Reduction of the Collatz conjecture validation sets ROM3 and B to low-density sets; doi:10.33774/coe-2026-c48nf [corpus snowball, abstract-level only] | yes | stub |
| oa-w7165480692 | Ammar HAMDOUS (2026) The Collatz Singularity as a Global Binary Structural Attractor; doi:10.33774/coe-2026-s1d80 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4288088665 | Fausto Galetto (2019) Collatz-Syracuse Conjecture, proof by Reliability Integral Theory; OpenAlex W4288088665 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2411.08206 | Berwyn Hoyt (2024) Lua API and benchmark design using 3n+1 sequences: Comparing API elegance and raw speed in Redis and YottaDB databases; arXiv:2411.08206 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2308.01181 | Luis H. Gallardo, Olivier Rahavandrainy (2023) On Collatz Conjecture for binary polynomials; arXiv:2308.01181 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7153228496 | Andrei Zabolotskii (2026) Additive systems for \(\mathbb{Z}\) are undecidable; doi:10.61091/jcmcc130-16 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2303.08141 | M. Bruschi, Francesco Calogero (2023) Variations on a Theme of Collatz; arXiv:2303.08141 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7155396342 | Ricardo Hernandez Reveles (2026) Quaternionic Funnel Structure of the Syracuse Map; doi:10.5281/zenodo.19702442 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2604.13082 | Laura Gomezjurado Gonzalez (2026) The Long Delay to Arithmetic Generalization; arXiv:2604.13082 [corpus snowball, abstract-level only] | yes | stub |
| oa-w7155714998 | Ricardo Hernandez Reveles (2026) The Self-Referential Remainder of the Syracuse Map; doi:10.5281/zenodo.19802364 [corpus snowball, abstract-level only] | yes | stub |
| arxiv-2301.07466 | Richard Kaufman (2023) A Reduced Forward Collatz Algorithm: How Binary Strings Change Their Length Under 3x+1; arXiv:2301.07466 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4396696769 | Jishe Feng (2024) Collatz Conjecture Is Analogous to an Inverse Function of Natural Number; doi:10.20944/preprints202405.0310.v2 [corpus snowball, abstract-level only] | yes | stub |
| oa-w4407869055 | Jishe Feng (2025) Binary Representation of Natural Numbers and Collatz Conjecture; doi:10.20944/preprints202502.1743.v2 [corpus snowball, abstract-level only] | yes | stub |
