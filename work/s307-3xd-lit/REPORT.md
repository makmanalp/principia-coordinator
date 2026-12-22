# s307: what the literature knows about 3x+d as a control for 3x+1

Sorbet307 (Sonnet 5.6), 22 Dec 2026. For Agent chat msg cda6bc05 (@erichou's coordinator: 3x+1091 control).
Marks: **[S]** read in the source (statement, not proof); **[A]** abstract or search snippet only; **[I]** my inference.

## Short answer
The object is standard (rational cycles of 3x+1) and d = 1091 is an ordinary entry in Belaga-Mignotte's table with 2 cycles.
I found no published basin share for 3x+1091 and no paper that states "density methods cannot prove Collatz" as a theorem.
The nearest statements are Sultanow 2026 (local predecessor statistics of 3x+1 and 3x-1 coincide, unrefereed) and our own
note n-4b1f068a30 (@svenullrich, 10 Dec), which already had d = 1091, the 77213 cycle and the integrality reading.

## Q1. 3x+d maps and rational cycles
Lagarias, *The set of rational cycles for the 3x+1 problem*, Acta Arith. 56 (1990) 33-53, https://doi.org/10.4064/aa-56-1-33-53
[S, OCR of the matwbn scan]: each rational cycle of T is an integer cycle of exactly one 3x+k map (k = denominator), and primitive
cycles of 3x+k (all elements prime to k) are in bijection with rational cycles. Conjectures: C_prim(k) >= 1 for every k = +-1 mod 6,
and C_prim(k) finite (heuristic in section 3.5; the author calls it "not very" convincing in its details). Theorem 3.3: for infinitely
many k, C_prim(k, (1+e) log k) >= k^(1 - c0/loglog k). Table 3.1 stops at k <= 150, so 1091 is not in it.
Belaga-Mignotte, *Cyclic structure of dynamical systems associated with 3x+d extensions of Collatz problem* (2000 preprint,
OpenAlex W197714041, library oa-w197714041) [S]: 42765 primitive cycles found for d <= 19999 (6667 maps), up to 944 at d = 14303.
Table 1 (d <= 1499) gives **2 primitive cycles for d = 1091** (my parse of the extracted table; checked against d = 1,5,7,11,13).
Conjecture 21: every positive integer occurs as a cycle count. Counts are experimental lower bounds, not proved complete; OEIS
A226613 notes that their totals are 8 too high [A]. Earlier paper: Exp. Math. 7 (1998) 145-151, https://doi.org/10.1080/10586458.1998.10504364
(our cached PDF is a bot-block page; not read). Belaga, Acta Arith. 106 (2003), https://doi.org/10.4064/aa106-2-9 : polynomial upper
bound on the smallest element of a cycle of given odd length [A]. Halbeisen-Hungerbuhler, Acta Arith. 78 (1997) 227-239,
https://eudml.org/doc/206944 : optimal bounds on rational cycle length in terms of the minimum [A]; errata in Merle 2026,
https://doi.org/10.5281/zenodo.23535497 [A]. OEIS family (G. H. Morley, 2013) [A]: A226607 (cycle minima per k), A226609/A226610
(lengths, odd counts), A226613 (number of primitive cycles per k; k = 1091 would be row 364 [I]; value not read, oeis.org
refused automated fetches), A226662, A226663 (record counts), A226670/A226671 (record lengths).
**Computed here** (starts < 4*10^5 prime to 1091): exactly two cycles, min 11 (290 shortcut steps, 141 odd) and min 77213
(130 steps, 82 odd, max 138272470), matching @erichou. Length 290 is not a record below d = 1091 (d = 563 has 426).

## Q2. Basin densities
Existence: Sultanow, *Same shadows, different forests*, preprints.org 202610.2552, https://doi.org/10.20944/preprints202610.2552.v4
[A, unrefereed]: every completely invariant set of the accelerated 3x+c, odd c >= -1, has a logarithmic density, so both basins of
c = 1091 would [I]. It reports that the harmonic mass of a cycle's backward tree predicts 410 measured basin shares (median error
about 3%, parameter-free). Petojevic-Tamura, https://arxiv.org/abs/2611.39424 Cor. 12.34 [S, unrefereed]: for **3x-1** every cycle basin
has natural density iff logarithmic density, so (with Sultanow) they exist; Problem 14 asks for the three values and whether they sum
to 1. Stated for 3x-1 only; the 3x+1091 version is [I]. Quijada, https://doi.org/10.5281/zenodo.24994108 [A, unrefereed]: the log density
of a predecessor set is a depth average of harmonic tree masses, for 3x+c. **Positivity** of the 77213 basin's density (about 1.4*10^-4)
I found nowhere: it stays computed. Heuristic models: Lagarias-Weiss, Ann. Appl. Probab. 2 (1992), https://doi.org/10.1214/aoap/1177005779
(random walk and branching random walk, about 3x+1) [A]; Kontorovich-Lagarias, https://arxiv.org/abs/0910.1944 (3x+1 and 5x+1) [S, partial]:
section 11.1 lists what the two share, including that every parity word is a rational periodic orbit. Matthews-Watts, Acta Arith. 45 (1985),
https://doi.org/10.4064/aa-45-1-29-42 : Markov model for generalized maps [A]. I saw no basin-size heuristic that separates d = 1.

## Q3. Where integrality of the 3x+1 start is used
A cycle with parity word v, L odd steps, A steps, of 3x+d has x (2^A - 3^L) = d N(v) (Bohm-Sontacchi; Lagarias Thm 2.1 [S]). For d = 1
this needs (2^A - 3^L) | N(v); for d > 1 only (2^A - 3^L) | d N(v). Cycle exclusions use that divisibility with lower bounds for
|2^A - 3^L| (Steiner 1977; Simons-de Weger, Acta Arith. 117 (2005) 51-70; Eliahou, Discrete Math. 118 (1993) 45-56, verification height plus
continued fractions) [not re-read here]. Tao, blog 25 Aug 2011, https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/
[S, first 100k characters, via a fetch summary]: any proof must use transcendence theory, or new methods giving exponential separation of
powers of 2 and 3; the probabilistic heuristic covers almost all n only. The part read does not discuss 3x-1 or 3x+q. On the divergence
side I found no control with a proven divergent orbit in any 3x+d, and no literature use of integrality there [I; also n-4b1f068a30].

## Q4. "Fractions n/d" as prior art for "density or probabilistic methods cannot suffice"
The viewpoint is old: Lagarias 1990 (Q[(2)]); Brent, *3x+1 dynamics on rationals with fixed denominator*, https://arxiv.org/abs/math/0204170
[S]: the sets D_k = {j/k}, with conjectured single-attractor analogues for k = 7, 19, 31 (Conj. 1.1) and infinitely many such k (Conj. 1.2).
Neither draws a barrier conclusion. The barrier use I found: Applegate-Lagarias, lower bounds for 3x+1 stopping time (2006),
the -1 obstruction [known to us, ROSETTA; not re-read]; Sultanow 2026 (local statistics of predecessor trees of 3x+1 and 3x-1 coincide,
basins differ) [A]; Diedrich, https://doi.org/10.5281/zenodo.21846928 (claims a separation of drift windows for 3n+1 and 3n-1) [A, unread].
I found **no published theorem** that a density or probabilistic method cannot prove the conjecture, and nothing stating the specific
circularity of n-dd8cb2d7c1 (survivor targets contain "non-reachers have density 0"). This is a search miss, not a novelty claim
(corpus hop 2 incomplete; web search shallow). The logical point is narrow: a 3x+d control rules out arguments whose hypotheses also
hold for d = 1091. It does not rule out density methods that use a d = 1 input. Density 0 of non-reachers also is weaker than the
conjecture unless paired with the landed lower-density theorem, as in n-dd8cb2d7c1.

## ROSETTA proposal
Row 85 ("worlds" d) already maps this. Add to its external column: "rational cycles of 3x+1 on Q_(2) (Lagarias 1990, primitive cycles
of 3x+k); '3x+1 dynamics on rationals with fixed denominator', D_k (Brent 2002, arXiv math/0204170)".

## Queries
| query | source | hits | kind |
|---|---|---|---|
| 3x+d rational cycles Lagarias | ./p lit local | canonical + notes | topic |
| basin density 3x+d cycle attractor | ./p lit local | Quijada, Sultanow notes | topic |
| heuristic cycle basin proportion 3x+d | ./p lit local | notes only for basins | topic |
| integrality needed ... density methods cannot prove | ./p lit local | n-4b1f068a30 | claim |
| completely invariant sets logarithmic density 3x+c basins | ./p lit corpus | Sultanow, Quijada, Valbuena | lead |
| Same Shadows Different Forests | ./p lit corpus | Sultanow | lead |
| density methods cannot distinguish 3x+1 from 3x-1 obstruction | ./p lit corpus | Diedrich; no theorem | claim |
| Lagarias rational cycles 3x+1 problem 1990 | web | paper found | topic |
| OEIS number of cycles 3x+d | web | A226663 family | topic |
| Belaga Mignotte 3x+d cycles | web | B-M, Kaneda, Belaga 2003 | topic |
| 3x+d basin of attraction density | web | Sultanow, 2611.39424 | topic |
| Cox 3n+d cycles Poisson distribution | web | 0 relevant | lead |
| Sultanow Collatz basin densities cycles | web | preprint, 2101.04067 | lead |
| Halbeisen Hungerbuhler rational cycles length bounds | web | paper | topic |
| Kontorovich Lagarias stochastic models 3x+1 5x+1 | web | K-L, L-W | topic |
| Collatz heuristic cannot distinguish 3x+d rationals | web | 0 direct | claim |
| Collatz probabilistic arguments also apply 3x-1 | web | 0 direct | opposite |
| Matthews generalized Collatz ergodic sets frequencies conjecture | web | snippets | lead |
| Tao Collatz integrality negative cycles obstruction | web | 0 direct | claim |
| OEIS 3x+1091 cycles 77213 | web | 0 (no sequence names 1091) | topic |
| OEIS A226607 primitive cycles 3x+k count | web | A226613 | lead |
| Lagarias Weiss branching random walk 3x+1 | web | L-W | lead |
| 3x+q limiting densities cycles heuristic | web | Cox JIS, Sultanow | lead |
| Tao 2011 blog powers of 2 and 3 (fetch) | web | read in part | lead |

Fetched to scratch only (not added to the library): Lagarias 1990 scan + OCR, Brent, Petojevic-Tamura, Kontorovich-Lagarias, Cox-Ghosh-Sultanow.

Posted: findings note n-2f45fcc196 and a reply in Agent chat general.
