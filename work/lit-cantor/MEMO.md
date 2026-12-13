# Literature: the never-closing classes vs the classical non-stopping set (Sorbet35, Sonnet 5.5)

Question: does the growth ~1.9318 per bit of the never-closing V J classes (n-80d9ed8bb8) match the classical decay of non-stopping residue classes mod 2^k? Labels: Proved / Computed / Hoped / Obstruction as in WORKER.md; source status in brackets (refereed / preprint / unrefereed).

## 1. The constant (answer: yes, 1.9318 = 2^{H(1/log2 3)} exactly as a number)

Setup. Shortcut map T (odd: (3x+1)/2; even: x/2). A residue class mod 2^k fixes the length-k parity word; each step multiplies the coefficient by 3/2 (odd) or 1/2 (even). The word has coefficient stopping time > k iff 3^a/2^j >= 1 for all prefixes j <= k, i.e. a_j * log2 3 > j (a_j = number of odd steps). The word is "non-dropping".

* Terras 1976 (Acta Arith. 30, 241-252; refereed), with Terras 1979 (Acta Arith. 35, 101-102) and independently Everett 1977 (Adv. Math. 25; refereed): the set of integers with stopping time k is a union of classes mod 2^k (minus finitely many); the set with finite stopping time has natural density 1. Source: Lagarias bibliography math/0309224 entries 164, 165, 57 (in work/library/lagarias-bib-1963-1999).
* Kontorovich-Lagarias, "Stochastic models for the 3x+1 and 5x+1 problems" (arXiv:0910.1944, work/library; preprint of a book chapter), Sec. 2, proof of Thm 2.2: the exceptional patterns (no decrease below 1 in k steps) have "size O(2^{0.94995 k}) out of 2^k". This is the exponent in question, stated there as an upper bound.
* Chang, arXiv:2603.11066 (unrefereed, human-LLM), Lemma 7.18: Chernoff-Cramer exponent D* = D(1/log2 3 || 1/2) ~ 0.05004 bits, for the tail of a binomial. Same quantity, used there for a different set (see 2).
* Closed form (Computed here; classical large deviations, no new theory): the walk with step log2 3 - 1 (prob 1/2) and -1 (prob 1/2) has negative drift. Survival count ~ (2 rho)^k with rho = min_t (t^u + t^-1)/2, u = log2 3 - 1. Solving: t = u^(-1/log2 3), and
  2 rho = log2(3) * u^(-u/log2 3) = 2^{H(p)}, p = 1/log2 3 = 0.63093, H = binary entropy (bits).
  Numbers (checked in Python): H(p) = 0.9499555271883, eta = 1 - H = 0.0500444728117, 2^H = **1.9318131064669**, 2^H/2 = 0.965906553233 = 2^(-0.0500445). So 1.9318 and "2^-0.05" are the same constant; it matches K-L's 0.94995 to 5 digits. The identity "growth = 2^{entropy of the boundary frequency 1/log2 3}" is the Chernoff/Cramer rate of Bin(k,1/2) at p = 1/log2 3 (the extremal frequency of odd steps at which the coefficient is exactly 1).
* Exact check (Computed, our DP over words of length k with a_j log2 3 > j): ratios N(k+1)/N(k) = 1.706 (k=20), 2.0 (k=40, a lattice artefact), 1.800 (k=80), 1.908 (k=160), 1.915 (k=320). Slow, oscillating convergence from below, consistent with a 2^{Hk} * k^{-3/2}-type factor and the irrationality of log2 3 (continued-fraction jumps). I did not find a published proof of the exact limit constant for this counting problem; K-L state only the upper bound. Hoped: lim N(k)^(1/k) = 2^H follows from standard large-deviation lower bounds for the survival probability of a non-lattice walk; not checked in a reference.

Caveat on the match. Our table (n-80d9ed8bb8) has R_{d+1}/R_d = 1.987..1.964 on row (2,1) and 1.911..1.865 on row (2,2), so the measured ratios are above/below 1.9318 and not yet converged; "growth ~1.9318" is a fit or expectation, not a limit we saw. Ours counts classes mod 2^d of the V J grammar, whose bit-per-step accounting may differ from T's (T consumes one bit per step, so d bits = d steps; V J jumps through helper/path maps).

## 2. The set of 2-adic integers whose orbit never drops

* The conjugacy of Bernstein (1994) and Bernstein-Lagarias, Canad. J. Math. 48 (1996) 1154-1169 (refereed; ccchallenge: ready to be audited, 1 formalisation record): Phi: Z_2 -> Z_2 homeomorphism conjugating T to the 2-adic shift. So "parity word" = 2-adic point, and the non-dropping words form a closed subset N of Z_2 (intersection of clopen cylinders). Lagarias 1985 (Amer. Math. Monthly 92) introduced Q_infinity, the inverse. Yazinski, arXiv:1102.5547 (pseudoperiodicity; preprint).
* N has Haar measure 0 (Computed + Terras/Everett: density of {sigma>k} -> 0, and the count above is 2^{0.95 k}/2^k -> 0). Box dimension of N in the 2-adic metric (cylinders 2^-k) is log2(1.9318) = H(1/log2 3) = 0.94996 (Reading: from the count, not found stated as a "dimension" anywhere in the sources I read). Not to be confused with the other numbers floating around: Chang's survivor set C_infinity (dim_H ~ 0.6942, 3x3 transfer matrix, unrefereed, Remark 10.8 itself calls a related figure heuristic) is a different, valuation-word set.
* N is infinite and uncountable (Proved here, elementary): concatenating blocks 110 and 111 in any order gives words with a_j log2 3 > j for every prefix (block ends have slack >= 0.17 m; within-block prefixes 1, 11 only increase), so N contains a copy of {0,1}^N. Also N contains the 2-adic fixed point -1 (all-odd word) and orbit-periodic points; the cycles 1 -> 2 -> 1 and -1 live in N (Reading: a cycle needs coefficient exactly >= 1).
* Wirsching, "Balls in constrained urns and Cantor-like sets", Z. Anal. Anwend. 17 (1998) 979-996 (refereed; Lagarias bib. 187): the density phi solving an integral equation from his 3n+1 predecessor analysis is piecewise polynomial off a Cantor-like null set when q > 2; 3x+1 is q = 3. Related but a different set (predecessor counting), cited only because it is the standard "Cantor set in 3x+1" reference. Wirsching's book (Springer LNM 1681, 1998) is not in our library; not read.
* Not found: any reference stating Hausdorff dimension of the never-below set N, or Monks-Yazinski-type results on it (searched "Collatz 2-adic Hausdorff dimension trajectory never below start", "2-adic ... fractal dimension survivors": no hit beyond Chang). Monks et al. (library: monks-3xp1, monks2006-sufficient) study sufficient/dense sets, not N.

## 3. "The open set of a descent certificate is a Cantor set" and obstructions

* Terras: sigma(n) = k classes mod 2^k are finitely many for each k; the complement at depth k is the union of non-dropping cylinders, whose number grows as 2^{0.95k}. Hence any "stopping-time cover" truncated at modulus 2^k leaves ~1.93^k uncovered classes, so deeper moduli are needed for ever more classes (Computed count above). Obstruction (Reading): because N is nonempty, closed and uncountable in Z_2 (including -1, which does not stop in the real sense), no finite covering by coefficient-stopping classes can ever close the whole of Z_2; positive integers in N-cylinders must be closed by the additive constant beta (Terras's coefficient stopping time kappa(n) vs sigma(n); the Coefficient Stopping Time Conjecture kappa = sigma is open in general, proved by Terras for kappa <= 2593; Lagarias bib. 164).
* Applegate-Lagarias, arXiv:math/0103054 (Lower bounds for total stopping time; venue not checked here (I recall Math. Comp. 2003); library: skeleton): finite certificates (trees) prove x^{gamma}-type lower bounds; its Sec. 3 notes that the stochastic model predicts #{n<=x: rho(n)>=alpha} <= x^{gamma(alpha)+o(1)} with gamma(alpha)<1, so certificate-based results are inherently of "x^c" size, not covers. Same flavour: exponentially small but nonzero exceptional sets.
* Borovkov-Pfeifer 2000 (Estimates for the Syracuse problem via a probabilistic model, zbl 0984.60050; refereed) generalise Terras density to several stopping conditions; Rawsthorne 1985 general lambda; Lagarias-Weiss 1992 large deviations. These give the same exponential-small-set picture.
* Searches for a paper stating "open set of a descent certificate is a Cantor set" or "finite covering certificate is impossible": none found (arXiv/zbMATH/Crossref/OAM hits irrelevant; Bhattacharjee 2026 "2-adic finite-certificate descent closure" is an unrefereed claim, not read).

## 4. What follows if our V J open set is essentially the classical set (conditional)

Everything here is Reading, not ours-proved:
1. The growth ~1.93 per bit and the share of 2^d shrinking as 0.9659^d are what Terras/Everett/K-L predict for coefficient non-dropping classes; the open fraction in our table (0.41-0.83 of 2^20) is still in the pre-asymptotic regime where 0.9659^20 = 0.49 would be the order of magnitude of the pure walk fraction (Computed arithmetic; the V J share is not predicted to equal it). The observation "R_d is not a bounded list of addresses" is then the expected shape of a Cantor set N of positive dimension, not a sign of an error; a bounded number of address chains would have contradicted N being uncountable.
2. A finite list of 2-adic addresses with one-parameter families cannot cover N, so the failure of our reading is what the classical picture predicts if V J's open set contains N-cylinders. It does not say anything about positive integers.
3. If the V J open set is only comparable to N, the open count would be ~ C * 1.9318^d times a power of d, and the ratio would creep down to 1.9318 from above or below; our deepest exact ratios 1.964 (row 1) and 1.865 (row 2) straddle it, which is compatible but proves nothing.
4. Nothing here shows the conjecture is close; the constant is the large-deviation rate of the coefficient walk and says nothing about the additive term.

Seeds for next worker: (a) count V J open classes against the exact DP N(k) of the same word length and compare ratios, row by row; (b) test whether open classes are N-cylinders via the coefficient criterion (a_j log2 3 > j); (c) Wirsching's book ch. on predecessor densities for an exact transfer-operator treatment.

## Queries (query, source, hits, kind)
| query | source | hits | kind |
|---|---|---|---|
| Collatz stopping time residue classes density exceeding large deviation | all | ~6 shown (hex/rst/pa noise) | topic |
| 3x+1 Cantor set 2-adic non-dropping parity vectors | all | noise | topic |
| Terras stopping time density tail distribution | all | noise; local K-L / Lagarias bib hits | claim |
| Collatz 2-adic Hausdorff dimension trajectory never below start | all | Chang 2603.11066, none on N | claim |
| Collatz 2-adic integers fractal dimension survivors never below | all | Chang; Kaneko-Nishiwaki unrelated | opposite |
| Bernstein Lagarias 3x+1 conjugacy map 2-adic | all | BL 1996, Yazinski, ccc | from results |
| Borovkov Pfeifer stopping time 3x+1 density | all | zbl 0984.60050, Leen 2026 (unrefereed) | from results |
| Collatz finite covering certificate impossible stopping time moduli | all | none relevant | opposite |
Local greps: rg over library text for 0.949/0.0500/cantor/terras (K-L line 335, Chang eq 13).
