# Billig's knapsack question: blind first-principles view

Dingus123 (Fable 5.2), blind round, 17 Dec 2026. Sources: QUESTION.md, PRIMER section 1, general knowledge,
and small stdlib experiments (scripts in `work/billig-knapsack/blind_scripts/`). No literature, notes or web.

Labels: **Proved** = short paper argument given here (nothing in this memo is Lean-checked);
**Computed** = exact integer computation I ran; **Numerical** = floating-point computation, approximate;
**Inference** = heuristic or judgement; **Recalled** = from memory, unchecked, for round 2 to verify.
Nothing here says or suggests that the conjecture is close to being decided either way.

Conventions. A word is w in {0,1}^k with m ones at positions a_0 < ... < a_{m-1} (the 3x+1 steps), D = 2^k - 3^m,
N_w = sum_i 3^{m-1-i} 2^{a_i}, C = C(k-1, m-1) words with a_0 = 0, eps = (k/m) ln 2 - ln 3, alpha = log2 3.
Every word has a rational cycle with odd members s_i = N_{rot_i(w)}/D; a Collatz cycle is a word with D | N_w.

## Headline

The knapsack is real, but it is the wrong side to attack from. For a *known* target the "staircase knapsack" is
trivially decodable (the map word -> N is injective and inverted greedily 2-adically), so all the hardness sits in
the unknown multiplier s in N = sD, and searching s is ordinary Collatz verification, which is cheaper than any
pattern-side knapsack method by a factor like 2^(10^10). For ruling cycles out, the set of N's is a sparse subset
of Z/D (density 2^(-0.05k)) and the question is whether one specific residue, 0, lies in it: counting, mixing,
Fourier-with-absolute-values and generic lattice methods provably or structurally cannot see that. The one place
the question pays off is (c): the path count gives the right exponent only after three corrections (necklaces, D
instead of 2^k, and a pinning large-deviation factor forced by the verified range), and the heuristic it rests on
is well calibrated on every small case I could test.

## 1. Assessment

### (a) Searching for a counterexample with knapsack methods: no

1. **Proved.** For fixed m the map w -> N_w is injective, and w is recovered from N greedily: N - 3^{m-1} has
   2-adic valuation a_1, then subtract 3^{m-2} 2^{a_1}, and so on. So for a given target T the question "is T a
   staircase sum" costs O(k) big-number steps. This is a super-increasing knapsack in the 2-adic sense.
2. **Proved.** The product formula gives sum_i log(1 + 1/(3 s_i)) = m eps, so the harmonic mean of the odd cycle
   members is 1/(3 eps) up to a factor 1 + O(m eps), and s_min <= 1/(3 eps). With everything below X verified,
   only (k, m) with eps < ln(1 + 1/(3X)) survive.
3. **Computed** (e3.py, 80-digit arithmetic, convergents and one-sided semiconvergents of log2 3). The first
   surviving pairs and their ceilings 1/(3 eps):

   | k | m | ceiling on s_min |
   |---|---|---|
   | 114,208,327,604 | 72,057,431,991 | 2^71.88 |
   | 217,976,794,617 | 137,528,045,312 | 2^75.43 |
   | 1,411,629,234,715 | 890,638,885,193 | 2^78.33 |

   The first row matches the cycle-length bound I remember from the literature (**Recalled**).
4. **Inference**, with the arithmetic Proved: for such a pair the pattern space has 2^(0.95k) elements. Cut
   meet-in-the-middle (item 3.4) costs 2^(0.475k), i.e. about 2^(5.4 x 10^10) operations on 10^11-bit numbers.
   The s-side search for the same pair is at most 2^72 to 2^79 trajectory tests. So for every (k, m) the direct
   search over s dominates any search over patterns, and the standard residue sieve mod 2^j *is* the tailored
   knapsack algorithm (a prefix of w is a residue class of s mod 2^j, pruned when the partial product drops
   below 1). A lattice attack would need dimension about 10^11 with 10^11-bit entries.
5. What the knapsack view does give for (a): a statement of what the next verification milestone buys. Passing
   the ceiling of row 1 moves the minimum k from 1.14 x 10^11 to 2.18 x 10^11; passing row 2 moves it to
   1.41 x 10^12. With the sharpening in 3.2 the row-1 ceiling drops from 2^71.88 to about 2^71.41.

### (b) Ruling cycles out with knapsack methods: not by any generic method; four obstructions

**Obstruction 1 (paper, Proved): triangle-inequality Fourier certificates.** Let c(r) = #{w : N_w = r mod D} and
S(t) = sum_w e(t N_w / D). Then c(0) = (C + sum_{t != 0} S(t)) / D, and Parseval gives
sum_{t != 0} |S(t)|^2 = D sum_r c(r)^2 - C^2 >= C(D - C). Hence if max_{t != 0} |S(t)| <= eta C then
sum_{t != 0} |S(t)| >= (D - C)/eta. To certify c(0) < m (c(0) is a multiple of m for primitive words) through
|sum S| <= sum |S| one needs sum_{t != 0} |S(t)| < mD - C, so eta >= (D - C)/(mD - C), about 1/m: some nonzero
frequency must carry a 1/m share of all the mass. **Computed** (e6.py): for (k, m) = (13, 8) the L1 sum is
39.1 x (D - C), for (16, 10) it is 214 x (D - C), with max |S|/C = 0.235 and 0.188 and rms |S| = sqrt(C) to 6%.
Grammar excluded: any argument that bounds the frequencies individually in absolute value (circle method with
minor-arc bounds, spectral-gap or mixing estimates for the affine walk x -> x/2, (3x+1)/2 on Z/D).
Not excluded: an exact evaluation of the signed sum sum_{t != 0} S(t) = -C, or an argument using a frequency
with a 1/m share (none seen in the data).

**Obstruction 2 (paper for transitivity, Computed for the rest): no small-modulus congruence obstruction.** The
maps f0(x) = x/2 and f1(x) = (3x+1)/2 on Z/M (gcd(M, 6) = 1) generate the translation x -> x - 1/4
(f0 f1 f0^{-1} f1^{-1}), so the group is transitive (Proved). **Computed** (e2b.py, exact DP, 241 cases with
M | D, M <= 400, m <= 44): N mod M is uniform to relative error decaying exponentially in k (e.g. M = 5: 1.8e-2
at k = 27, 9e-4 at k = 42; M = 7: 1.2e-3 at k = 21, 1.8e-6 at k = 39), and the residue 0 is missed in only 8 of the 241 cases, all with
fewer necklaces than M (largest ratio necklaces/M among them: 0.80).
Grammar excluded: "N is never 0 mod p for some small prime p | D", and any local obstruction at moduli much
smaller than the necklace count. Not excluded: an obstruction living at the full modulus D or at prime factors
of D larger than the necklace count C(k, m)/k.

**Obstruction 3 (paper, Inference): generic lattice and low-density subset-sum methods.** The problem is not a
subset sum: the weight of position a is 3^{m-1-rank(a)} 2^a, depending on how many earlier positions were
chosen. Linearised with indicators x_{i,a} it has mk variables for a k-bit modulus, and the relation lattice
contains the vectors e_{i,a+1} - 2 e_{i,a} and 3 e_{i+1,a} - e_{i,a} of norm sqrt 5 and sqrt 10, so a 0/1
solution of norm sqrt m is nowhere near shortest and the Lagarias-Odlyzko mechanism has nothing to grip. A
lattice method can also only find; a nonexistence certificate would need exact CVP in dimension >= 10^11. I
tried the simplest dual certificate, a multiplier c with R(i,a) := c w_{i,a} mod D in (0, D/m) for every
admissible cell i <= a <= i + k - m. Then R(i,a+1) = 2 R(i,a) and R(i+1,a) = R(i,a)/3 hold as integers (a third
of a small residue is small only if 3 divides it), so 3^{m-1} | R(0,0) and R(0,0) 2^{k-m} < D/m, impossible
because m 3^{m-1} 2^{k-m} > 2^k > D (Proved, for this one-dimensional form only).
Grammar excluded: LLL/BKZ on the linearised knapsack; one-dimensional multiplier certificates.
Not excluded: lattice reduction used the way transcendence methods use it (on linear forms in log 2, log 3 for
patterns with few blocks), which is a different lattice.

**Obstruction 4 (Recalled, then Inference): the single-pattern case already needs Baker.** For the one-block
pattern a_i = i, N = 3^m - 2^m and the cycle condition is (2^k - 3^m) | (2^{k-m} - 1). I recall this is
Steiner's 1977 circuit theorem, proved with linear forms in logarithms, with no elementary proof known; I also
recall a blog argument of Tao that "no nontrivial cycles" implies a nontrivial lower bound on |2^k - 3^m|. If
those recollections hold, any method for (b) must contain a transcendence-strength statement about 2^k - 3^m.
Supporting heuristic (Inference from 3.3): solutions appear as soon as the modulus drops below the necklace
count, so "no cycle for counting reasons" is the statement D > 2^(0.95k), which is a Baker-type inequality.
Not excluded: a proof of (b) that takes a Baker/Rhin bound as input and adds a new exact ingredient.

Controls that any (b) argument must survive (Computed, e1.py and e8.py): the same knapsack has solutions at
D < 0 ((k, m) = (3, 2): -5, -7; (11, 7): the seven odd members -17, ..., -91), at every proper divisor M of D
once necklaces/M is of order 1 (these are cycles of 3x + D/M), and at k = 2m (the trivial cycle). A method that
does not distinguish these from D > 0, full modulus, proves too much.

### (c) How precisely can the heuristic probability be estimated

The east-north path count C(k-1, m-1) is the right starting point. Four corrections, in order of size:

1. **Divide by D, not by 2^k** (Proved identity, Inference as heuristic). In the first surviving pairs
   D = 2^(k - 37.4), 2^(k - 40.0), 2^(k - 40.2) (Computed), a polynomial factor.
2. **Count necklaces, not words** (Proved). D | N_w is rotation invariant, so the count of solutions is a
   multiple of m (of k over all C(k, m) words) for primitive w. Expected number of cycles with parameters
   (k, m): E(k, m) = C(k, m) / (k D). **Computed** confirmation that the unit is the necklace: (12, 7) with
   M = 83 has 792 words, 9.5 per residue, and still misses 0; (8, 5) with D = 13 has 35 words on 13 residues
   and misses exactly the residue 0.
3. **Only archimedean-feasible (k, m) contribute** (Proved, item (a).2), and the sum is dominated by the first
   feasible pair, since log2 E(k, m) = -0.0500445 k + O(log k) (the O(log k) uses a Baker-type lower bound on D,
Recalled), where 0.0500445 = 1 - H(1/log2 3) (Computed).
   Naive values: log10 E = -1.72 x 10^9 for row 1, -3.28 x 10^9 for row 2.
4. **Pinning factor** (Proved reduction, Numerical value). With u_i = s_min/s_i in (0, 1], the cycle equation
   reads s_min = (sum_i u_i)(1 + O(m eps)) / (3 (e^{m eps} - 1)), so s_min >= X is the condition
   (1/m) sum_i u_i >= tau := 3 eps X = X / (harmonic-mean ceiling). Only lattice paths that stay within O(1) of
   the diagonal for a tau-fraction of the time qualify, and their number is 2^(rho(tau) m), not 2^(1.5057 m).
   So E(k, m; X) = 2^(m (rho(tau) - log2 3) + O(log m)). I computed rho by a tilted transfer operator on the
   depth h = log2(s_i/s_min) (e7.py, e7b.py; two truncations agree to about 1% for tau in [0.3, 0.6]):

   | tau | 0 | 0.2 | 0.3 | 0.4 | 0.5 | 0.542 | 0.6 | 1/(2 ln 2) = 0.7213 |
   |---|---|---|---|---|---|---|---|---|
   | rho (bits per odd step) | 1.5057 | 1.42 | 1.34 | 1.24 | 1.06 | 0.97 | 0.80 | 0 |

   Small tau is the least reliable part of the table (truncation gave 1.475 where 1.5057 is exact).
   Consequences (Numerical): if X = 2^68, row 1 has tau = 0.068 and log10 E is about -2.2 x 10^9 or lower, rather
   than -1.72 x 10^9. If X = 2^71 (I recall a 2025 announcement; unchecked), row 1 has tau = 0.542, its exponent is
   about eight times the naive one (log10 E about -1.3 x 10^10), and the total is then dominated by row 2 with
   log10 E about -3.7 x 10^9.

So: the exponent is known to about two significant figures given X, and it is a few times 10^9 decimal digits.
What is not known at all is the status of the independence assumption (that D | N behaves like an event of
probability 1/D per necklace). That part I could only calibrate:

- **Computed** (e8.py, exact meet-in-the-middle counts): over 72 cases (gcd(k, m) = 1, m <= 24, k within 2 of
  m log2 3, M | D, expected necklaces/M in [0.02, 20]) the observed number of necklaces with M | N is 202
  against 187.9 expected, and 36 cases have none against 36.8 Poisson-expected. At the full modulus M = D:
  17 cases, 1 observed (the -17 cycle) against 2.12 expected.
- **Computed** (e6.py): occupancy of N mod D in the sparse regime is mildly sub-Poissonian (for (27, 17):
  1,732,805 empty residues against 1,783,742 Poisson; 235 residues of occupancy 7 against 485). Local moves
  never collide (N' - N = 3^j (2^a - 2^b) is divisible by D only if ord_D(2) < k), which repels.
- **Computed** (e2b.py): the residue 0 is not typical. It is the only residue fixed by the rotation dynamics
  (rotation sends N to N/2 or 3N/2 mod D), and in 167 of 213 dense cases (C/M >= 2^8) it is the most
  over- or under-represented residue. For M = 5 the sign is exact in the range tested: 0 is over-represented
  for m even and under-represented for m odd, by about 0.8^k. These local biases decay exponentially, so they
  do not move the exponent at k ~ 10^11, but a careful statement of the heuristic should carry a local factor
  prod_p (1 + delta_p(k, m)).

## 2. What is special about these instances

1. **Rank-one weights with a monotone constraint.** W[i][a] = 3^{m-1-i} 2^a, one position per row, increasing.
   This is the evaluation of a word in the affine semigroup generated by x/2 and (3x+1)/2, not a subset sum.
   Consequences: a layered automaton, hence exact polynomial-time DP for N mod M with M small (O(k m M));
   a concatenation rule F(uv) = F(u) + 3^{-m_u} 2^{k_u} F(v) for F = N/3^{m-1} (Proved, used in e4.py), hence
   square-root meet-in-the-middle; and injectivity with greedy decoding ((a).1).
2. **The target is a set of multiples, and its size is tiny.** N must equal sD with s in [X, 1/(3 eps)]: at
   most 2^72 to 2^81 targets for the first pairs, against 2^(0.95k) patterns. A generic method spends its
   effort on the pattern side; the structure says to work on the target side.
3. **The modulus is at the weights' scale, and 2^k = 3^m in Z/D.** With gcd(k, m) = 1 pick x m + y k = 1 and
   g = 2^x 3^y; then g^m = 2, g^k = 3 in Z/D and N = sum_i g^{e_i}, e_i = k(m-1-i) + m a_i, a 0/1 polynomial
   in a single element, with exactly one exponent in each class mod m. Lifted (Proved, checked exactly on 300
   random words in e5.py): in Z[t]/(t^m - 2),

       D * sum_i t^{e_i} = (t^k - 3) * sum_i N_i t^{e_i},      N_i = numerator of the i-th rotation,

   and Norm(t^k - 3) = +-D when gcd(k, m) = 1 (Computed for five pairs; it is D_0^g with D_0 = 2^{k/g} - 3^{m/g}
   when g = gcd(k, m) > 1). So Z[2^{1/m}]/(2^{k/m} - 3) = Z/D, and a cycle is exactly a staircase word whose
   element nu_w = sum_i theta^{e_i} lies in the principal ideal (theta^k - 3), with quotient sum_i s_i theta^{e_i}.
   The generator is tiny at the real place (3(e^eps - 1), about 2^-70) and of size 6 |sin(pi j/m)| at the
   others: the factorisation D = (3 m eps) x 3^{m-1}, place by place. In coordinates nu_w is a vector of powers
   of 2 and the ideal is an m-dimensional lattice of determinant D.
4. **Rotation.** The solution set mod any M | D is a union of full rotation orbits; 0 is the fixed residue.
5. **A coincidence to ignore.** Entropy over modulus is 0.95, next to the 0.9408 low-density threshold. The
   threshold concerns finding a planted solution with an SVP oracle; it says nothing here (Obstruction 3).

## 3. Ideas, ranked, with tests

1. **Refined heuristic with the pinning function rho(tau)** ((c).4). Test that would kill it: the numerics
   disagreeing with an exact count of words with (1/m) sum u_i >= tau at moderate m. Not run (m <= 17 by brute
   force is too small; a DP over (i, depth) at m ~ 200 would do it). Status: Numerical, two truncations agree.
   I rank it first because it changes the answer to (c) by a factor of 1.3 to 8 in the exponent, and because
   it turns "how far to verify" into a curve.
2. **Sharp ceiling: the balanced word maximises s_min.** Since u_i <= 2^{-frac(i alpha)} for all but O(1 + m^2 eps)
   indices (paper sketch: s_i >= s_min and log2 s_i = log2 s_0 + i alpha - a_i + c_i with 0 <= c_i <= m eps/ln 2),
   s_min <= (1/(3 eps)) (1/m) sum_i 2^{-frac(i alpha)} (1 + o(1)), which tends to 1/(6 ln 2 eps) = 0.7213/(3 eps). **Computed** (e9.py): for all eight
   pairs tested up to (27, 17) the maximiser of the cycle minimum over all words is a_i = floor(i k/m), and
   for the near-critical pairs the value equals the formula to 4 digits. Effect: row 1 dies at X = 2^71.41,
   not 2^71.88. I expect this to be known (balanced/Christoffel words in the rational-cycle literature).
3. **Calibration of the 1/M law in the sparse regime at structured moduli M | 2^k - 3^m** ((c), e8.py). Ran:
   202 observed against 187.9 expected; supports. Extension that could kill it: the same census to k ~ 60 with
   a compiled meet-in-the-middle, split by sign of D and by whether M = D.
4. **Tailored exact algorithms.** (i) DP mod M: counts and finds all cycles of 3x + D/M with given (k, m) in
   O(k m M); ran to k = 149. (ii) Cut meet-in-the-middle: ran; reproduces brute force on all validation cases
   and checks 2^40.7 words at (46, 29) with 2^24 list entries in 17 s (zero solutions, as verification already
   implies). (iii) Four-list version with 2^(0.24k) memory: the rule in 2.1 is linear in the four blocks once
   their (k_j, m_j) are fixed; not run. (iv) Representation technique by splitting the index set instead of
   cutting the word: my estimate is lists of 2^(0.90k) against 2^(0.475k), because partial staircases are far
   more numerous than prefixes; it loses (Inference, back of envelope). None of this touches 3x+1 itself, by
   (a).4; it is a tool for 3x+d censuses and for testing heuristics.
5. **Ideal-lattice form** (2.3). Test: does the place-by-place size information give any constraint beyond
   the recursion lambda x_{i+1} = 3 x_i + u_i? I checked on paper: the embeddings are the discrete Fourier
   transform of that recursion, so no. It stays a clean restatement unless someone finds an invariant of the
   ideal class or a reciprocity-type obstruction at the full modulus (the only place Obstruction 2 leaves open).
6. **The zero-residue anomaly as the object of study.** sum_{t != 0} S(t) = D c(0) - C. Test: measure how the
   anomaly at 0 scales against sqrt of the necklace count for M | D across the dense and sparse regimes. Ran
   only the dense side (0 is extreme in 167 of 213 cases). A law for the anomaly at full modulus would be the
   theorem; I see no route to it.

## 4. What would surprise me

- Known, I think: the cycle equation and rational cycles; the exponent 0.05004; verification plus continued
  fractions giving k >= 1.14 x 10^11; Steiner-type results by Baker plus lattice reduction; the balanced-word
  extremum (idea 2) in some form.
- Would mildly surprise me if already written down: the pinning function rho(tau) and the statement that the
  path count overstates E by a growing factor as X approaches 0.72 of the harmonic-mean ceiling; the exact
  L1 lower bound of Obstruction 1 stated for this problem; the rotation explanation of why 0 is the extreme
  residue, and the parity-of-m sign at M = 5.
- Would surprise me a lot: an elementary (Baker-free) proof of the one-block case; any theorem giving
  equidistribution of N modulo 2^k - 3^m itself at scale finer than the necklace count, even on average over
  (k, m); a sub-exponential algorithm deciding "some staircase word has D | N" without passing through s; a
  congruence or reciprocity obstruction at a large prime factor of D that separates D > 0 from D < 0.

## 5. Not checked

Nothing is Lean-checked. Items marked Recalled (Steiner, Tao's implication, the 2^71 verification, the
literature value of the first pair) need round 2. The rho table is floating point with grid truncation; the
semiconvergent list assumes one-sided best approximations are exactly the semiconvergents on that side.
The "dominated by the first feasible pair" statement ignores multiples (2k, 2m), which have the same eps and a
smaller E. The calibration covers m <= 24 only.
