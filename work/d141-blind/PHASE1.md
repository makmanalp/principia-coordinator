# Dingus141, blind phase 1 (written before reading PRIMER sections 2-4, CONTROLS, notes, dossiers)

Read so far: AGENTS.md, WORKER.md intro + section 6, PRIMER section 1 only. Everything below is from first
principles and memory of the literature. Labels: Paper = pencil argument, not Lean, not yet machine-replayed;
Hoped = guess. Nothing here says the conjecture is near; each item is a mechanism to test, with a cheap kill.

Notation: T shortcut map; x_i = T^i(x); parity word w(x) = (x_i mod 2); K = number of odd steps among N steps,
T^N(x) = (3^K x + c_w)/2^N; L = log2(3) = 1.585; theta = 1/L = 0.6309.

First observation used below (Paper, trivial): 4b-1 -> 6b-1 -> 9b-1 and 4b -> 2b -> b. So the project's step
Q(P,b): P(b) <-> P(9b-1) is the statement "the consecutive integers 4b-1 and 4b have the same fate". Height one is
a coalescence-of-neighbours problem.

---------------------------------------------------------------------------------------------------------------
## C1. The pair chain: two arms as one autonomous Markov chain (probability / random affine recursions)

Core idea.
- Follow x and y at EQUAL clocks. As long as the relation is y_i = 3^j x_i + e (j in Z, e in Z), the next relation
  is determined by (j, e) and the parity of x_i alone:
  e even: (j, e) -> (j, e/2) [x even] or (j, (3e+1-3^j)/2) [x odd];
  e odd:  (j, e) -> (j+1, (3e+1)/2) [x even] or (j-1, (e-3^(j-1))/2) [x odd]   (j >= 1; mirror for j <= 0).
  For x uniform mod 2^n the parities of x_0..x_(n-1) are iid fair bits (Terras), so (j_i, e_i) is an honest Markov
  chain driven by fair coins, with x eliminated. A merge is absorption (hit y = 3x+1 with x odd, or the mirror).
- Shape of the chain: u = e/3^j obeys u -> u/2 or (3u-1)/2 (+O(3^-j)), a Kesten recursion with E log(mult) < 0 and
  tail index exactly 1 (since (1/2)(1/2)^1 + (1/2)(3/2)^1 = 1); j is a lazy symmetric walk on Z, so null recurrent.
- Hoped theorem: absorption has probability 1 from every start, hence for a set of b of natural density 1 the two
  arms b and 9b-1 (start (2,-1)), and any x, x+1 (start (0,1)), are joined at equal clocks, unconditionally; and the
  surviving residue classes mod 2^i number about c 2^i / sqrt(i) (local-time law of the j-walk).
  Corollary shape (Paper sketch): equal-clock joins are the only joins that hold on a whole residue class
  (2^i 3^k = 2^i' 3^k' forces i = i', k = k'); a join at unequal clocks pins b to one value and, by a linear form
  in log 2, log 3, needs sum 1/x_m over the odd iterates to be >= 1/poly(clock), i.e. it happens only after an arm
  has fallen to size polynomial in the clock ("on the trunk"). So on the survivor set Q is as hard as descent.

First cheap kill.
- Simulate: random 3000-bit x, run both arms 3000 steps, record first equal-clock merge time. If the survival curve
  flattens at a positive constant, C1's density-one claim is dead. If it decays like i^(-1/2), alive.
- Exact check: for i <= 20 enumerate x mod 2^i, compare merged fraction with the chain's absorption probability.

What it buys.
- An unconditional density-one statement for the project's own open step (Q holds for almost every caller), with
  an explicit decay law for the residual; a clean description of the residual as excursions of a null-recurrent
  walk (dimension-1, measure-0 closed subset of Z_2), which explains why residue-class certificates never finish;
  and a sharp statement of what the residual needs (descent of an arm), instead of more joins.
- It does not prove Q at any single survivor. Density one says nothing about a named Live b.

---------------------------------------------------------------------------------------------------------------
## C2. Repetition rigidity: periodic stretches of the parity word force size (combinatorics on words + 2-adic)

Core idea.
- Lemma R (Paper, one line): if the parity word of an integer orbit has period N on a stretch of length N + M
  starting at time i (w_(i+m) = w_(i+N+m) for 0 <= m < M), then 2^M divides x_(i+N) - x_i. Reason: the first M
  parities determine the residue mod 2^M. So either x_(i+N) = x_i (a cycle) or max(x_i, x_(i+N)) > 2^M.
- Hence a prefix U V^s of the parity word of n needs (s-1)|V| <= log2 max(x_|U|, x_(|U|+|V|)) <= |U| log2(3/2)
  + log2(n) + O(1): the "Diophantine exponent" (Adamczewski-Bugeaud) of an aperiodic integer parity word is at
  most log2 3, and at most 1 + gamma if the orbit grows like 2^(gamma i).
- Hoped consequences: (a) no positive integer (and no rational with odd denominator) has an eventually Sturmian
  parity sequence (all shifts of a Sturmian word begin with arbitrarily long squares, Berthe-Holton-Zamboni), nor
  any word of Dio exponent > log2 3; this is a piece of Lagarias's Periodicity Conjecture. (b) Growth/complexity
  tradeoff: a divergent orbit with growth rate gamma has subword complexity p(m) >= (1/gamma - 1 - o(1)) m; a
  subexponentially divergent orbit needs superlinear complexity (words with p(m) <= Cm always stammer).

First cheap kill.
- Brute force Lemma R on all orbits below 2^20 (max over i, N of M - log2 max(x_i, x_(i+N)) must be <= 0).
- Check the word-combinatorics inputs against explicit Sturmian words (Fibonacci, slope theta): initial squares in
  every shift. If a shift has no long initial square the Sturmian corollary needs the U V^s form instead.
- Novelty: this smells like folklore ("an integer cannot shadow a rational cycle for long"); the word-complexity
  corollaries may or may not be written down. Check Rozier, Monks-Yazinski, Bernstein-Lagarias.

What it buys.
- Structural rigidity for divergent orbits: the "cheapest" conceivable divergent orbits (balanced / Sturmian words
  of slope theta, automatic words with large repetitions) are excluded outright; any divergent orbit is forced
  toward the pseudo-random end, where 3-adic mixing arguments (Tao) are the natural tool. A structure/randomness
  split with the structured end closed.

---------------------------------------------------------------------------------------------------------------
## C3. Confinement ladder: an orbit cannot idle in a narrow multiplicative window (Bugeaud-Dubickas / FLP analogue)

Core idea.
- If x_0..x_t all lie in [X, 3X) then the parity is forced: x in [X, 2X) must be odd, x in [2X, 3X) must be even.
  In the coordinate h = log2(x/X) this is the rotation by log2(3/2) on a circle of length log2 3 (plus a drift
  below t/X), so the parity word is the Sturmian word of slope theta = log_3 2 (balanced, Paper).
- Sturmian words repeat with the periods q_k = 1, 2, 5, 12, 41, 53, 306, 665, ... (convergents of log2 3) on
  stretches of length about q_(k+1); Lemma R then gives a nonzero difference x_(i+q) - x_i divisible by 2^M with
  M > log2(2X), contradiction. Hoped theorem: a non-periodic orbit segment inside [X, 3X) has length
  t <= C log2 X with small explicit C (the random model predicts (1+o(1)) log2 X; trivial bound is 2X).
- Cycle version (Hoped): a cycle with max/min < 3 has a Christoffel parity word; its conjugate by the smaller
  period differs in 2 adjacent letters, so some difference of two cycle elements is divisible by 2^(N-2); then
  min >= 2^(N-2)/3 and the product formula gives 0 < 2^N - 3^K < 4K. Any effective bound |2^N - 3^K| > 4K (Pade
  / Rhin suffices, no general Baker) leaves a finite check. Ladder: windows [X, RX) with R > 3 have a "choice
  zone" of relative width log2(R/3)/log2 3, entropy h(R) -> 0 as R -> 3; rung R = 3+epsilon is the next target.
  This is the Collatz analogue of "fractional parts of xi (3/2)^n in a short interval force a Sturmian expansion"
  (Bugeaud-Dubickas 2005, Flatto-Lagarias-Pollington 1995, Mahler Z-numbers).

First cheap kill.
- Brute force: for every start below 2^22, the longest run of consecutive iterates inside a window [X, 3X);
  compare with log2 X. If some run exceeds, say, 6 log2 X the constant claim is wrong; if a non-cycle run exceeds
  the bound proved on paper the argument has a hole.
- Check the forced word really is Sturmian(theta) on the longest runs found.

What it buys.
- A new elementary "no idling" law: time spent consecutively at one scale is O(log of the scale); a Baker-free
  route to "no cycle of oscillation ratio < 3"; and a ladder whose top rung (R -> infinity) is no nontrivial
  cycle. It does not touch divergent orbits directly (they are not confined), except through C2.

---------------------------------------------------------------------------------------------------------------
## C4. Cycles as vanishing path-sums in the subgroup <2,3> mod D, D = 2^N - 3^K (sum-product / Tao-for-cycles)

Core idea.
- A cycle with parity word w needs D | c_w, c_w = sum_m 3^(K-1-m) 2^(a_m): a sum of K elements of the
  multiplicative subgroup G = <2,3> of (Z/D)* taken along a monotone lattice path, with the relation 2^N = 3^K in G.
- Modulo D the 3x+D map is purely multiplicative (c -> c/2 or 3c/2), so the K rotations of w give one G-orbit;
  heuristically #{w : D | c_w} ~ binom(N,K)/D ~ 2^(-0.05 N), which sums. Tao's Syracuse analysis is the same
  problem modulo 3^n; here the modulus is the two-term S-unit sum itself.
- Hoped: a Bourgain-type non-concentration bound for path sums over G (enough that 0 is not hit more than
  binom(N,K) D^(-1+epsilon) times) would give "no cycle of length N for a density-one set of N".

First cheap kill.
- For all (N,K) with N <= 24 and D > 0: histogram c_w mod D over all words; compare the count at residue 0 and the
  maximum bin with binom(N,K)/D. If residue 0 is systematically over-hit (beyond the forced K-fold rotation
  multiplicity), or the sums live in a few cosets, the non-concentration hope is dead in this form.

What it buys.
- An almost-all statement in the cycle-length aspect (new kind of partial result: all existing cycle bounds are
  lower bounds on length via Baker and the verified range). Hard; Bourgain-grade input needed. Lowest odds here.

---------------------------------------------------------------------------------------------------------------
## C5. Linearisation at infinity (a Boettcher coordinate) and the three-place picture (2-adic, 3-adic, real)

Core idea.
- For any orbit, lambda_i = x_i 2^i / 3^(k_i) = n prod_{odd steps m < k_i} (1 + 1/(3 x_m)) increases; it converges
  iff sum 1/x_m < infinity, in particular on any geometrically divergent orbit. Then lambda(Tn) = (3/2 or 1/2)
  lambda(n) and x_i = lambda 3^k / 2^i - F_i with F_i = sum_j 2^(b_j)/3^(j+1) > 0 the "future excess". The same
  series converges 2-adically to -x_i. So a divergent orbit is a real number lambda whose multiplicative orbit is
  shadowed by integers, the past gaps giving the 3-adic digits, the future gaps the 2-adic digits.
- Hoped: an FLP-style theorem for the mixed products lambda 3^k / 2^i ("the excess F_i cannot stay in a short
  interval"), which would exclude fast, regular divergent orbits (bounded F), complementary to C2 (slow ones).

First cheap kill.
- Decide on paper whether "F_i in a short interval for all i" already forces a balanced gap word; if yes C5 reduces
  to C2/C3 and is not a separate mechanism. If no, look for a 2-adic integer orbit with bounded real F as a model.

What it buys.
- A handle on fast divergent orbits (odd density well above theta), the regime C2 says least about.

---------------------------------------------------------------------------------------------------------------
## Provisional ranking before any test
C3 and C2 (one mechanism, two faces) look provable and concrete; C1 looks true and directly about the project's
step, novelty unknown; C5 probably collapses into C2/C3; C4 is the long shot.
