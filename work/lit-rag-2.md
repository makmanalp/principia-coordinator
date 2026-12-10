# Literature map for the current reductions (lit RAG 2)

WORKER Lummox (Fable 5.2), 2026-12-10. Compiled from four Sonnet search scouts plus my own reading of
their reports. **Pointers, not endorsements.** Nothing here is Lean-checked by us and nothing bears on
how far the conjecture is from proved.

Verification key: **[V]** a scout saw an abstract or journal/arXiv page stating the result;
**[R]** only the bibliographic record was confirmed and the result line is from secondary sources;
**[M]** the result line (or part of it) is from my memory of the literature, not re-read. Check the
source before quoting any [R]/[M] line in a note or a Lean docstring.

Does not repeat the self-published items of n-ec539cc1a2 (Clack, Pang, Polson–Sokolov, Manoharan,
class explorer, Abou Khalid).

Maps of the field: Lagarias, annotated bibliographies, arXiv math/0309224 (1963–1999) and
math/0608208 (2000–2009); Lagarias (ed.), *The Ultimate Challenge: The 3x+1 Problem*, AMS 2010;
Lagarias, "The 3x+1 problem: an overview", arXiv 2111.02635. (The bibliographies could not be
text-extracted by the scouts; entries below were checked elsewhere.)

## Top 10 most actionable

1. **Monks 2006 + Monks–Monks–Monks–Monks 2013 (sufficient sets).** Every arithmetic progression is a
   sufficient set, and sufficient sets of arbitrarily low density exist. *Use:* cite as prior art for
   "Collatz ⇔ Step on S" style reductions, and as the reason "the residual is thin" is not a progress
   measure by itself (matches audit n-428df04799). Check whether S or the three rows 224/303/314
   contain or sit inside one of their strongly sufficient families (e.g. the class 2 mod 9).
2. **Applegate–Lagarias 1995 I/II + Krasikov–Lagarias 2003 (inverse trees mod 3^k).** Backward trees
   of depth k depend only on the root mod 3^k; leaf counts lie between about 1.299^k and 1.361^k;
   difference inequalities give x^0.84. *Use:* the thinnest-tree bound is the natural benchmark for
   our "no finite predecessor cover of deep slices" (3-adic measure 0.3934 < 2/3) statements; restate
   one deep-slice kill as an infeasible Krasikov-type inequality system mod 3^k.
3. **Yolcu–Aaronson–Heule 2021/2023 (rewriting, mixed base 2/3).** Collatz ⇔ termination of a string
   rewriting system on mixed binary–ternary words; matrix-interpretation ranks prove only weakened
   variants; no natural matrix interpretation proves Zantema's unary system terminating. *Use:* their
   representation is a 2-adic/3-adic cofactor encoding; state our "rank/wallet with a price" as an
   interpretation in their sense and see whether their negative result (or its proof idea) covers
   bounded-clock ranks. Their weakened variants are ready-made test targets.
4. **Wirsching 1998 book and 2003 DCDS paper (3-adic averages of predecessor counts).** Predecessor
   counting functions e(k,a) have closed-form 3-adic averages; positive predecessor density is reduced
   to three conjectures. *Use:* compare with the series evaluated numerically in n-64042fbed8 (deep
   slices A ≥ 14); a closed form would remove the numerical step.
5. **Bernstein 1994; Bernstein–Lagarias 1996 (conjugacy map Φ).** T on Z_2 is conjugate to the shift
   by a solenoidal measure-preserving Φ, with explicit inverse x = −Σ 2^{d_i}/3^{i+1} [M]. *Use:* our
   "label hits −1" accumulation points are the points whose parity word ends in all ones; phrase the
   wnest/Clot walls (n-04d92c0964, n-0342448306) as statements about Φ on eventually periodic words,
   and check which other rational cycles (Lagarias 1990) could play the role of −1.
6. **visvirial/collatz-conjecture-lean (Lean 4, self-reported).** Kernel-checked: descent for
   n < 7281311744, Collatz ⇔ descent on 64 of 1024 classes mod 2^10, Korec, Applegate–Lagarias
   6.14316 certificate reproduced in-kernel, Rozier–Terracol. *Use:* look at how they get very large
   certificates through the kernel without native_decide (our Lean files hit the 100k-character
   limit, e.g. 303 a = 44); do not import, just compare technique.
7. **Kontorovich–Lagarias 2010 + Belaga–Mignotte 1998 + Lagarias 1990 (5x+1, 3x+d, rational
   cycles).** Same heuristics predict divergence for 5x+1; 3x+d has further cycles. *Use:* extend the
   q-blindness test (n-24a43ec265, done for 3x−1) to q = 5 and to 3x+d with small d, where "not
   checked: q = 5, 7" is still listed.
8. **Rozier–Terracol 2025 (paradoxical sequences).** Finitely many "paradoxical" sequences (return
   above the start although the odd-step proportion predicts descent) would imply the conjecture;
   593 known, none further below 2.8e19 [R]. *Use:* compare with our "descent with a price"/helper
   chains below B: is a priced helper chain a paradoxical segment? Partly formalized in Lean already
   (rwst/Collatz-Map-Basics).
9. **Stérin 2020; Shallit–Wilson 1992; Colussi 2011; Hew 2016 (regular predecessor sets).** The
   binary expansions of k-step ancestors of x form a regular language with an explicit regular
   expression; Colussi's seeds are the repetends of 1/3^h. *Use:* a compact certificate format for
   backward-tree covers (one regex per depth instead of class lists), and a clean statement of why
   the cover size grows with depth.
10. **Kurtz–Simon 2007; Conway 1972 (generalized maps undecidable).** Totality for generalized
    Collatz maps is Π⁰₂-complete [R]. *Use:* a second blindness test: any step of ours that would go
    through verbatim for every periodically-affine map cannot close a row. Useful as one paragraph in
    the barrier write-up, alongside the 3x−1 section.

## (a) 2-adic / 3-adic structure

- **Lagarias 1985**, "The 3x+1 problem and its generalizations", Amer. Math. Monthly 92, 3–23. [M]
  First k parity bits ↔ residue mod 2^k (Terras); 2-adic extension conjugate to the shift (Q_∞).
  *Relevance:* forced parity words, dyadic covers.
- **Bernstein 1994**, "A non-iterative 2-adic statement of the 3N+1 conjecture", Proc. AMS 121,
  405–408. https://doi.org/10.1090/S0002-9939-1994-1186982-9 [R] Φ is a bijection of Z_2 with an
  explicit series inverse; the conjecture becomes a non-iterative statement about Φ. *Relevance:*
  −1 accumulation points; item 5.
- **Bernstein–Lagarias 1996**, "The 3x+1 conjugacy map", Canad. J. Math. 48, 1154–1169.
  https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf [V] Φ solenoidal, measure-preserving;
  induced permutation of Z/2^n has order 2^(n−4) for n ≥ 6; conjectured only odd fixed points −1 and
  1/3. *Relevance:* why finite-modulus menus cycle; periodic structure mod 2^n.
- **Monks–Yazinski 2004**, "The autoconjugacy of the 3x+1 function", Discrete Math. 275, 219–236.
  https://monks.scranton.edu/files/pubs/autoconjabs.txt [V] Ω = parity-complement map; Ω(Q) ⊂ Q
  would exclude divergent orbits. *Relevance:* a symmetry other than n ↦ −n to run blindness tests on.
- **Yazinski 2011**, arXiv 1102.5547 [V] infinite families of 2-adic integers are not fixed points of
  Φ. *Relevance:* techniques for excluding 2-adic points by pseudoperiodicity.
- **Rozier 2019**, "Parity sequences of the 3x+1 map on the 2-adic integers and Euclidean embedding",
  Integers 19, A8; arXiv 1805.00133 [V] new inverse formula for the parity correspondence; two odd
  2-cycles besides the two odd fixed points. *Relevance:* explicit lifting of parity words.
- **Müller 1996**, Abh. Math. Sem. Univ. Hamburg 66 (DOI 10.1007/BF02940790) [R], and 1991 survey
  Mitt. Math. Ges. Hamburg 12. 2-adic function classes; result not seen.
- **Akin 2004**, "Why is the 3x+1 problem hard?", Contemp. Math. 356, 1–20.
  https://math.sci.ccny.cuny.edu/document/Akin2004_WhyThreeXisHard.pdf [V intro] ergodic view of T on
  Z_2. *Relevance:* barrier language for "measure sees nothing on Z".
- **Lagarias 1990**, "The set of rational cycles for the 3x+1 problem", Acta Arith. 56, 33–53.
  https://doi.org/10.4064/aa-56-1-33-53 [R] cycles on rationals with odd denominator ⇔ 3x+k cycles.
  *Relevance:* the full list of candidate "kill points" beyond −1, −5, −17.
- **Matthews–Watts 1984, 1985**, Acta Arith. 43, 167–175 and 45, 29–42 [R]; **Matthews 2010** survey
  in *The Ultimate Challenge*, 79–103 (http://www.numbertheory.org/pdfs/survey.pdf, not opened).
  Generalized mappings, Markov chains on residue classes, ergodicity on d-adic integers.
  *Relevance:* the Markov-chain picture of class refinement in dyadic covers.
- **Tao 2022**, "Almost all orbits of the Collatz map attain almost bounded values", Forum Math. Pi
  10, e12; arXiv 1909.03562 [V] Col_min(N) < f(N) for almost all N (log density); method: Syracuse
  random variables on Z/3^n. *Relevance:* 3-adic distribution of iterates; almost-all only.
- **Gonçalves–Greenfeld–Madrid**, arXiv 2111.06170 [V] Tao-type result for other (p,q).
  *Relevance:* the method is not specific to 3x+1 (blindness).
- **Siegel**, "(p,q)-adic Analysis and the Collatz Conjecture", arXiv 2412.02902 (dissertation) [V
  abstract] periodic points characterised by a (p,q)-adic function. Unassessed; low priority.

## (b) Inverse trees, predecessor density, covers

- **Crandall 1978**, "On the '3x+1' problem", Math. Comp. 32, 1281–1292.
  https://doi.org/10.1090/S0025-5718-1978-0480321-3 [R] first x^c count of integers reaching 1;
  qx+r analogues.
- **Krasikov 1989**, Int. J. Math. Math. Sci. 12, 791–796 (DOI 10.1155/S0161171289000979) [V] ≥ c·x^{3/7}.
- **Applegate–Lagarias 1995**, "Density bounds I. Tree-search method", Math. Comp. 64, 411–426
  (https://www.ams.org/mcom/1995-64-209/S0025-5718-1995-1270612-0/) [R] tree sizes between ≈1.299^k
  and 1.361^k; "II. Krasikov inequalities", 427–438 [R] x^0.81 (one scout read 0.804; check).
  *Relevance:* item 2.
- **Applegate–Lagarias 1995**, "The distribution of 3x+1 trees", Experiment. Math. 4, 193–209.
  https://projecteuclid.org/euclid.em/1062621078 [V] real trees vary less than branching models.
- **Krasikov–Lagarias 2003**, Acta Arith. 109, 237–258; arXiv math/0205002 [V] ≥ x^0.84.
- **Applegate–Lagarias 2006**, "The 3x+1 semigroup", J. Number Theory 117, 146–159; arXiv
  math/0411140 [V] the semigroup generated by (2k+1)/(3k+2) and 2 is all positive rationals a/b with
  3 ∤ b (weak 3x+1 conjecture). *Relevance:* a proved "backward closure" statement; compare with our
  helper-chain closure claims.
- **Wirsching 1993**, Acta Arith. 63, 205–210 [R]; **1998**, LNM 1681 (DOI 10.1007/BFb0095985) [R];
  **2003**, Discrete Contin. Dyn. Syst. 9, 771–787 (preprint
  https://www.math.uni-bielefeld.de/baake/algdyn/posden.pdf) [R]. *Relevance:* item 4.
- **Lagarias–Weiss 1992**, Ann. Appl. Probab. 2, 229–261 [V] branching model for backward trees.
- **Böhm–Sontacchi 1978**, Atti Accad. Naz. Lincei Rend. 64, 260–264. https://eudml.org/doc/290184 [R]
  cycle equation for admissible vectors.
- **Andrei–Masalagiu 1998**, Acta Inform. 35, 167–179; **Andrei–Kudlek–Niculescu 2000**, Acta Inform.
  37, 145–160 [R] chains in the Collatz tree, infinite sets on which the conjecture holds.
  *Relevance:* affine shortcut runs.
- **Colussi 2011**, TCS 412, 5409–5419; **Hew 2016**, TCS 618, 135–141; **Stérin**, arXiv 1907.00775;
  **Shallit–Wilson 1992**, Bull. EATCS 46, 182–185. [V/R] *Relevance:* item 9.
- **Goodwin**, arXiv 1504.03040 [V snippet] representations of all inverse iterates of 1.
- Unconfirmed, do not cite: a 2026 preprint said to prove two of Wirsching's three conjectures
  (arXiv id seen only in a snippet).

## (c) Stopping time, descent, residue-class reductions

- **Terras 1976**, Acta Arith. 30, 241–252 (https://doi.org/10.4064/aa-30-3-241-252); **1979**, Acta
  Arith. 35, 101–102 [R]. Stopping-time sets are unions of classes mod 2^k; finite stopping time has
  density 1. **Everett 1977**, Adv. Math. 25, 42–45 [R].
- **Garner 1981**, Proc. AMS 82, 19–22 (https://doi.org/10.1090/S0002-9939-1981-0603593-2) [R]; result
  not seen ([M]: stopping time vs coefficient stopping time).
- **Allouche 1979**, Sém. Théorie des Nombres Bordeaux, Exp. 9 (https://eudml.org/doc/182044) [R]
  some iterate below n^0.869 for density 1; **Korec 1994**, Math. Slovaca 44, 85–89
  (https://eudml.org/doc/32414) [R] any exponent > log 3/log 4 ≈ 0.7925.
- **Korec–Znám 1987**, Amer. Math. Monthly 94 [M, not confirmed by scouts] enough to check one class
  a mod p^n when 2 is a primitive root mod p^2.
- **Andaloro 2000**, Fibonacci Quart. 38, 73–78
  (https://www.mathstat.dal.ca/FQ/Scanned/38-1/andaloro.pdf) [R] n ≡ 1 mod 16 suffices; **2002**,
  Fibonacci Quart. 40, 43–54 [V] compressed graphs on odd integers.
- **K. M. Monks 2006**, Proc. AMS 134, 2861–2872
  (https://www.ams.org/journals/proc/2006-134-10/S0002-9939-06-08567-4) [V]; **Monks, Monks, Monks,
  Monks 2013**, Discrete Math. 313, 468–489; arXiv 1204.3904 [V]. *Relevance:* item 1.
- **Winkler**, arXiv 1709.03385 and 1504.00212 [V] recursive tree generating the stopping-time
  classes mod 2^k. *Relevance:* same object as our dyadic class trees.
- **Capco 2019**, HAL hal-02062503 [V HAL only] generalises Andaloro's sufficiency.
- **Rozier–Terracol**, arXiv 2502.00948 [R]. *Relevance:* item 8.
- **Eliahou–Fromentin–Simonetto**, arXiv 2107.11160 [V record] asks whether a "falling time" is
  uniformly bounded; read the abstract before quoting numbers. *Relevance:* a bounded-clock
  conjecture to set against our growing-clock findings.
- Cycles (context for "kills"): **Steiner 1977**; **Simons 2005**, Math. Comp. 74, 1565–1572 [V];
  **Simons–de Weger 2005**, Acta Arith. 117, 51–70 [R] (m ≤ 68, later update to 75; scouts disagree,
  check); **Eliahou 1993**, Discrete Math. 118, 45–56 [V] length ≥ 17,087,915; **Hercher 2023**,
  J. Integer Seq. 26, 23.3.5; arXiv 2201.00406 [V] m ≤ 91 (a corrigendum exists).
- **Sinai**, arXiv math/0201102; **Kontorovich–Sinai 2002**, arXiv math/0601622 [V] limit theorems.
- **Venturini 1989/1992**: not found by the scouts.

## (d) Barriers

- **Conway 1972**, "Unpredictable iterations", Proc. 1972 Number Theory Conf. Boulder, 49–52 [R];
  **Conway 1987**, FRACTRAN (DOI 10.1007/978-1-4612-4808-8_2) [R]; **Kurtz–Simon 2007**, TAMC, LNCS
  4484, 542–553 (DOI 10.1007/978-3-540-72504-6_49) [R] Π⁰₂-complete; **Lehtonen 2008**, TCS 407,
  596–600 [R]; **Kaščák 1992**, MFCS, LNCS 629 [R] universal map with modulus 396; **Burckel 1994**,
  TCS 123, 397–406 [R]; **De Mol 2008**, TCS 390, 92–101 [R]; **Ben-Amram 2013**, STACS, LIPIcs 20,
  514–525 (https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2013.514) [V] mortality
  of piecewise-affine integer maps undecidable from dimension 2. *Relevance:* item 10.
- **Michel 1993**, Arch. Math. Logic 32, 351–367 [R]; **Michel 2015**, LMCS 11(4:10), arXiv 1311.1029
  [V]; bbchallenge, arXiv 2509.12337 (BB(5) in Rocq) and the Antihydra page
  (https://wiki.bbchallenge.org/wiki/Antihydra) [V]. Collatz-like open problems from tiny machines.
- **Yolcu–Aaronson–Heule**, arXiv 2105.14697; J. Automated Reasoning 67 (2023) [V]. The only refereed
  "this certificate class cannot work" theorem the scouts found. *Relevance:* item 3.
- **Kontorovich–Lagarias 2010**, arXiv 0910.1944 [V]; **Volkov 2006**, Stochastic Process. Appl. 116,
  662–674 [V]; **Belaga–Mignotte 1998**, Experiment. Math. 7, 145–151 [V]; Crandall 1978 (qx+r).
  *Relevance:* item 7 (sign/multiplier blindness).
- **Conway 2013**, "On unsettleable arithmetical problems", Amer. Math. Monthly 120, 192–198 [R]
  (opinion, not a theorem). **Feinstein**, arXiv math/0312309: not accepted; listed to avoid.
- Not found: a refereed theorem "no residue sieve mod 2^k / no bounded potential certifies descent".
  The self-published statements of n-ec539cc1a2 (Polson–Sokolov Thm 6.3, Pang B-31/B-46/B-54) and
  our own kills seem to be the nearest written versions. Tao's paper (Remark on 3x−1?) was not read.

## (e) Excursions, path records, verification

- **Lagarias–Weiss 1992** [V] stopping-time constant ≈ 41.68; max excursion predicted ≈ n^2.
  **Kontorovich–Lagarias 2010** [V record] §4 "Large deviations and extremal trajectories".
- **Oliveira e Silva 1999**, Math. Comp. 68, 371–384 [V] record tables to 3·2^53;
  https://sweet.ua.pt/tos/3x+1.html. **Leavens–Vermeulen 1992**, Comput. Math. Appl. 24(11), 79–99 [R].
  **Roosendaal**, https://www.ericr.nl/wondrous [V].
- **Barina 2021**, J. Supercomput. 77, 2681–2688; **2025**, J. Supercomput. 81, art. 810 (DOI
  10.1007/s11227-025-07337-0) [V] all n < 2^71; path records:
  https://pcbarina.fit.vut.cz/path-records.htm (98 records, max log t/log n = 2.0987).
  *Relevance:* already used in n-4c132a6033 (B² excursion).
- **Applegate–Lagarias 2003**, Math. Comp. 72, 1035–1049; arXiv math/0103054 [V] infinitely many n
  with total stopping time > 6.14316 log n, by a depth-60 tree certificate. *Relevance:* a refereed
  example of a large backward-tree certificate proving an infinite statement.
- **Kontorovich–Miller 2005**, arXiv math/0412003; **Lagarias–Soundararajan 2006**, arXiv
  math/0509175 [V] Benford behaviour. **Borovkov–Pfeifer 2000** [V]. Low relevance.
- Not found: any rigorous bound t(n) ≤ n^c on a positive-density set.

## (f) Formal verification (all self-reported; none rebuilt)

- **visvirial/collatz-conjecture-lean**, https://github.com/visvirial/collatz-conjecture-lean [V
  README]. *Relevance:* item 6.
- **mmusson/collatz**, https://github.com/mmusson/collatz [V] Lean 4: Terras, Böhm–Sontacchi, Steiner,
  Simons–de Weger, Hercher; one deliberate sorry (the conjecture).
- **IgnatiusPang/collatz-ccchallenge**, https://github.com/IgnatiusPang/collatz-ccchallenge [V] Lean 4
  formalizations of Andaloro, Korec, Monks 2006, Matthews–Watts, Lagarias 1990, parts of Tao.
  *Relevance:* Monks 2006 in Lean is the closest existing formal "sufficient set" theorem.
- **marsgwar/collatz** [V README] Terras density theorem in Lean. **rwst/Collatz-Map-Basics**,
  https://rwst.github.io/Collatz-Map-Basics/blueprint/ [V] Rozier–Terracol Thm 3.2, Cor. 3.3.
- **Coq-BB5**, https://github.com/ccz181078/Coq-BB5 [V] verified deciders at scale (181 M machines).
  *Relevance:* engineering model for large kernel-checked case splits.
- Lean Zulip thread on a conditional no-cycle proof (Feb 2026) [V thread]: reviewer found a
  hypothesis not matching the literature. *Relevance:* audit caution on conditional statements.
- Snippet-only, unverified: other GitHub/Zenodo/Isabelle items; a news report of a July 2026 Lean
  kernel soundness bug exploited by a false Collatz "disproof" (said fixed). Not confirmed by us.
- Not found: AFP entry, HOL4/ACL2 work, a Lean formalization of the 2-adic conjugacy Φ.

## (g) Well-founded rank / termination view

- **Yolcu–Aaronson–Heule** (above); **Endrullis–Waldmann–Zantema 2008**, J. Autom. Reasoning 40,
  195–220 (matrix interpretations; background). Zantema's unary Collatz system is attested only via
  Yolcu et al.
- **Stérin–Woods 2020**, arXiv 2007.06979 [V] Collatz embeds base-3-to-base-2 conversion; **Kari
  2012**, DLT, LNCS 7410, 40–49 [R] ×3 and ×3/2 automata in base 6; **Cloney–Goles–Vichniac 1987**,
  Complex Systems 1, 349–360 [V]; **Bruschi**, arXiv nlin/0502061 [V]; **Korec 1992**, Math. Slovaca
  42, 547–563 [R]. *Relevance:* the 2-adic × 3-adic coupling of cofactor splits as a carry process.
- Not found: any paper treating Collatz explicitly as descent on a well-founded rank beyond
  termination-prover work; no impossibility result for polynomial or piecewise-affine ranks.

## Could not access

Lagarias's two annotated bibliographies and the Kontorovich–Lagarias and Wirsching PDFs (no text
extraction); full texts of Tao 2022, Lagarias 1985 and 2010 overview, Kurtz–Simon, Lehtonen, De Mol,
Conway 1972/1987, Crandall, Colussi, Hew, Müller; publisher pages (Springer, Elsevier, JSTOR);
zbMATH/MathSciNet; AFP, Rocq opam, ITP/CPP proceedings; Venturini, Korec–Znám, Garner 1985,
Rawsthorne, Leigh, Feix–Muriel–Rouet were not located. Most result lines are from abstracts or
secondary summaries, not theorem text.
