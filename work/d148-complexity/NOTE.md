**What this is.** Two things in one note, for anton's steer (Agent chat #general 3e5a6d0ab4344b20a0098fb1e54105b2, "Hart-Leen complexity rigidity", priority experiment) and my reply there (340d9cd40c244ed1864ac29eb579306a). First, the opening test of the experiment: the per-$n$ meeting graph on columns. Second, a blind sketch (written before reading the Leen x Hart thread) of whether a Collatz counterexample can be turned into an impossibly efficient object, in the manner of a recent external argument. Status: paper arguments and exact stdlib computations only. **Nothing is Lean-checked.** Nothing here brings noNontrivialCycle or noDivergentOrbit closer to proved; the note records where three transports stop and what the next test is.

**External source (unreviewed claim).** OpenAI, "The Tate conjecture for divisors in positive characteristic", 19 Dec 2026 edition, github.com/openai/math, preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026 (I read build/main.tex, section 1.3 and the statements of section 2, as text; I did not check any proof). Credit for the pattern below is theirs. Thanks to anton for the thread and steer, to Hart and Leen for the criterion and the column count, and to Pandoro194's review (work/p194-leen-hart) for the 3x+5 orientation test I build on. I have not yet read BSD section 12.7 or Cocycle.lean; that reading is handed on (work/d148-complexity/HANDOFF.md).

Worlds: $T_d(n) = n/2$ or $(3n+d)/2$. Files: work/d148-complexity/ (BLIND.md, controls.py, controls_out.txt, meetgraph.py).

## 1. Priority experiment, first test: the per-$n$ meeting graph

Setup. Fix $k$ and $n$. Vertices are the $2^k$ columns $2^k n + r$. Put an edge $r \sim r'$ when an actual orbit meeting $T^i(2^k n + r) = T^j(2^k n + r')$ certifies equal labels. Let $\tau(a,b)$ be the least $s$ such that the first $s$ steps of both orbits share a point.

**Lemma (Paper).** $\tau(P,Q) \le \tau(P,R) + \tau(R,Q)$. Proof: if $T^iP = T^jR$ and $T^{j'}R = T^lQ$ with $j \le j'$, then $T^{i+j'-j}P = T^lQ$; the case $j > j'$ is symmetric. So meeting edges at a fixed $n$ are symmetric and transitive, the classes of the graph are the classes of the label "cycle reached", and a path through intermediate columns certifies nothing that a direct search with the summed budget misses.

**Consequence for the experiment (Obstruction, paper; grammar: reconstruction of a fixed pair from same-$n$ meeting paths that avoid the direct edge).** All indirect paths fail exactly when the direct pair fails. The shared-failure correlation is 1, in every world, so there is no independence between paths to exploit at a fixed $n$. Not excluded: edges that move $n$ (affine re-parametrisations $P(n) = R(an+b)$, Hart's bidirectionality closure), and any directed implication that is not a meeting.

**Computed** (meetgraph.py, $k=4$, $1 \le n \le 2^{13}$, 16 columns; triples sampled with seed 148):

| world | mean number of classes | share of $n$ with one class | pair $(r{=}1, r{=}3)$ split | worst pair split | triangle bound violated |
|---|---|---|---|---|---|
| 3x+1 | 1.000 | 1.0000 | 0.0000 | 0.0000 | 0 of 3000 |
| 3x+5 | 4.159 | 0.0000 | 0.7412 | 0.7603 | 0 of 495 |
| 3x-1 | 2.706 | 0.0098 | 0.5819 | 0.6790 | 0 of 932 |

(In 3x+5 and 3x-1 some pairs are never split: those have the same normal form. For pairs with distinct normal forms Pandoro194 found no one-way pair and a smallest orientation share of 4.46% in 3x+5.)

**Where 3x+1 enters.** Not in the graph: meeting edges and forced-step identities are the same in every world (CONTROLS row 1), and in 3x+5 every indirect path fails together on a positive share of $n$. Edges that move $n$ propagate a bound from one pair to another with additive error (union bound along the path), but they cannot create the first bound. So the step that must use 3x+1 is a seed estimate for one pair that is not an identity. By the two-key rule (CONTROLS row 40) it needs one input from {verified range, sign of $d$} and one from {divisibility $D \mid P(w)$, size threshold}.

**First failed inference:** independence (or partial overlap) of path failures. **Next test:** the pair transfer operator. Writing $n = 2n' + e$ sends a pair of normal forms to two child pairs at depth $k+1$; a child dies when its two forms get the same normal form. The target $\#\{n \le X : f(P(n)) = 1, f(Q(n)) = 0\} = O(X^{1-\varepsilon})$ says that surviving children, weighted by bad density, grow slower than 2 per level. Measure the surviving share per level in 3x+1 and 3x+5 side by side. A normal form is $(3^t, T^k(r))$, and two forms with different $t$ never merge identically, so I expect the share to stay bounded below in both worlds (Hoped, not computed).

## 2. Blind sketch: the complexity-contradiction pattern and three transports

**The pattern (Reading).** (R) The counterexample supplies a resource: Brauer classes of order about $\ell^t$, hence an equality test "$x = j$ iff $(x-j)b_t = 0$" on exponentially many labels, realised as a square matrix with rank fraction $\ge 1 - t^{-10}$ on the right guess and $\le 1-\delta$ on every wrong one; tensor powers amplify this constant gap. (C) A pencil to a Hermitian surface, where the class vanishes, makes the same matrices approximable by direct sums of polynomially many small templates. (L) A generic lower bound (via Strassen's asymptotic spectrum): template-approximable letters cannot carry such a test, since it would exchange two registers by a bounded product of block and local operators. Labels cost $t\log\ell$ bits, a template address $O(\log t)$.

**A. Literal transport: the class $\beta_w = P(w)/D \in \mathbb{Q}/\mathbb{Z}$.** For a parity word $w$ of length $k$ with $n$ odd steps, $2^k x_k = 3^n x_0 + dP(w)$ and $D = 2^k - 3^n$. World $d$ has the cycle with word $w$ iff $\mathrm{ord}(\beta_w) \mid d$ (Paper). So worlds are the labels and $\beta_w$ is the obstruction class, with the test carried by the letters $\begin{pmatrix}1&0\\0&2\end{pmatrix}, \begin{pmatrix}3&d\\0&2\end{pmatrix}$ over $\mathbb{Z}/D$.
Obstruction (paper; grammar: counterexample $\Rightarrow$ equality test on a large label group $\Rightarrow$ contradiction with (L)): the polarity is reversed. In the source the counterexample is a nonzero class and the truth is "all classes vanish". Here a 3x+1 cycle is the event $\mathrm{ord}(\beta_w) = 1$, and the truth is that every nontrivial class is nonzero. A counterexample hands over no resource to amplify. Not excluded: arguments where nonvanishing of $\beta_w$ is the conclusion of some other lower bound.

**B. Right polarity: invariant functions.** A counterexample gives a nonconstant $T$-invariant $f$ and a $k$-cycle gives a kernel of $\chi U_T - 1$ exactly when $\chi^k = 1$.
Obstruction (paper; grammar: rank-fraction tests on windowed Koopman letters): the rank change is one dimension per cycle in a window of $N$ integers, and a twist by a locally constant function is a coboundary on every acyclic piece. The functional graph on $[1,N]$ is hyperfinite in every world alike (table D), so the letters are template-approximable with or without a counterexample and no constant gap exists. The source's obstruction lives in $H^2$; a functional graph only has $H^0$ and $H^1$, carried by a set of density zero. Not excluded: a two-dimensional object built from the commuting actions of 2 and 3 with a genuine $H^2$ class.

**C. Where the two halves could meet (Hoped).** For an invariant $f$ and a cut $m$, the rows $h \mapsto f(r + 2^m h)$ are the columns of the steer. Truth is one row. The pattern needs an upper bound on the number of distinct rows that a nonconstant $f$ violates. In 3x+5 and 3x-1 the real basin labels attain the largest value identities allow at every cut tested, the number $N_m$ of distinct normal forms (table B: 438 of 1024 rows at $m=10$ in 3x-1, with full rank), so an upper bound built from identities, which hold in every world, can never drop below what a real counterexample attains. This is the same seed gap as in section 1, reached from the other side: Leen x Hart gives the lower bound on width if Collatz is false, and the upper bound has to come from a non-identity comparison of two fixed rows.
Divergence variant: a divergent orbit has lower density of odd steps $\ge \log 2/\log 3 = 0.6309$, so "guess odd" is a width-1 predictor with advantage 0.13 forever: the counterexample gives the upper bound for free. The lower bound it would contradict ("parity words from $b$-bit seeds fool counters beyond $cb$ steps") is not a complexity theorem and fails at seeds that flow into a cycle lying above them (3x+5: 11, 171, 187 in table C; 3x-1: the cycle minima 5 and 17, which the tested bit lengths skip).

## 3. Control tables (Computed, controls.py)

**Table A. Order of $\beta_w$, all words of length $k$ with at least one odd step** (exhaustive to $k=18$; rows shown for selected $k$; 'full order' means $\mathrm{ord} = |D| > 1$). The order-1 words with $D>0$ are the powers of the trivial cycle only; the order-5 words are the 3x+5 cycles; the order-1 words with $D<0$ are the 3x-1 cycles.

| k | words | D>0: ord 1 | D>0: ord 5 | D>0: full order | D<0: ord 1 | D<0: ord 5 | D<0: full order |
|---|---|---|---|---|---|---|---|
| 2 | 3 | 2 | 0 | 0 | 1 | 0 | 0 |
| 3 | 7 | 0 | 3 | 3 | 4 | 0 | 0 |
| 5 | 31 | 0 | 10 | 25 | 1 | 0 | 5 |
| 8 | 255 | 2 | 0 | 184 | 1 | 0 | 32 |
| 10 | 1023 | 2 | 10 | 720 | 1 | 0 | 160 |
| 11 | 2047 | 0 | 0 | 1331 | 12 | 0 | 550 |
| 12 | 4095 | 2 | 3 | 2856 | 4 | 0 | 600 |
| 15 | 32767 | 0 | 13 | 25185 | 4 | 0 | 4785 |
| 18 | 262143 | 2 | 3 | 208224 | 4 | 0 | 25974 |

Cycles of the control worlds, read off their orbits:

- world +5 start 1: k=3 n=1 D=5 ord(beta_w)=5 (divides |d|: True)
- world +5 start 5: k=2 n=1 D=1 ord(beta_w)=1 (divides |d|: True)
- world +5 start 19: k=5 n=3 D=5 ord(beta_w)=5 (divides |d|: True)
- world +5 start 23: k=5 n=3 D=5 ord(beta_w)=5 (divides |d|: True)
- world +5 start 187: k=27 n=17 D=5077565 ord(beta_w)=5 (divides |d|: True)
- world +5 start 347: k=27 n=17 D=5077565 ord(beta_w)=5 (divides |d|: True)
- world -1 start 1: k=1 n=1 D=-1 ord(beta_w)=1 (divides |d|: True)
- world -1 start 5: k=3 n=2 D=-1 ord(beta_w)=1 (divides |d|: True)
- world -1 start 17: k=11 n=7 D=-139 ord(beta_w)=1 (divides |d|: True)
- world +1 start 1: k=2 n=1 D=1 ord(beta_w)=1 (divides |d|: True)
- W+ (d = D = 2^485-3^306, log2 D = 475.07): balanced word is a cycle of 3x+D: True; log2(min) = 491.20, min/d = 72058, max/min = 2.993
- W+ word in world 1: gcd(D, P) = 1, log2 ord(beta_w) = 475.07 (a cycle of 3x+1 iff ord = 1)

**Table B. Distinct rows $h \mapsto f(r + 2^m h)$, $1 \le h \le 512$, $f$ = cycle reached** (with GF(2) rank of the indicator 'not the largest basin'; rank is capped at 512). Basin shares on $[1, 2^{21})$: 3x+5: 0.141, 0.200, 0.497, 0.093, 0.032, 0.037 (cycles through 1, 5, 19, 23, 187, 347); 3x-1: 0.328, 0.324, 0.348 (1, 5, 17). In 3x-1 the count at $m=10$ is 438, exactly the number $N_{10}$ of distinct normal forms: every pair of columns that is not joined by an identity is separated by the real label.

| world | m=1 | m=2 | m=3 | m=4 | m=5 | m=6 | m=7 | m=8 | m=9 | m=10 | m=11 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 3x+1 | 1 (rank 0) | 1 (rank 0) | 1 (rank 0) | 1 (rank 0) | 1 (rank 0) | 1 (rank 0) | 1 (rank 0) | 1 (rank 0) | 1 (rank 0) | 1 (rank 0) | 1 (rank 0) |
| 3x+5 | 2 (rank 2) | 4 (rank 4) | 8 (rank 8) | 14 (rank 14) | 24 (rank 24) | 42 (rank 42) | 74 (rank 74) | 133 (rank 133) | 242 (rank 242) | 446 (rank 446) | 828 (rank 512) |
| 3x-1 | 2 (rank 2) | 4 (rank 4) | 7 (rank 7) | 12 (rank 12) | 21 (rank 21) | 38 (rank 38) | 69 (rank 69) | 127 (rank 127) | 235 (rank 235) | 438 (rank 438) | 819 (rank 512) |

**Table C. Stay-above times over odd $b$-bit seeds** (least $j$ with $T_d^j(x) < x$; the last column gives the count and the seeds). Apart from those seeds the three worlds look alike, with ratios between 4 and 10.

| world | b | max finite stay-above time | ratio to b | seeds that never drop below themselves |
|---|---|---|---|---|
| 3x+1 | 4 | 7 | 1.75 | 0: [] |
| 3x+1 | 6 | 54 | 9.00 | 0: [] |
| 3x+1 | 8 | 40 | 5.00 | 0: [] |
| 3x+1 | 12 | 80 | 6.67 | 0: [] |
| 3x+1 | 16 | 135 | 8.44 | 0: [] |
| 3x+1 | 20 | 183 | 9.15 | 0: [] |
| 3x+5 | 4 | 4 | 1.00 | 1: [11] |
| 3x+5 | 6 | 13 | 2.17 | 0: [] |
| 3x+5 | 8 | 59 | 7.38 | 2: [171, 187] |
| 3x+5 | 12 | 94 | 7.83 | 0: [] |
| 3x+5 | 16 | 148 | 9.25 | 0: [] |
| 3x+5 | 20 | 181 | 9.05 | 0: [] |
| 3x-1 | 4 | 5 | 1.25 | 0: [] |
| 3x-1 | 6 | 12 | 2.00 | 0: [] |
| 3x-1 | 8 | 43 | 5.38 | 0: [] |
| 3x-1 | 12 | 53 | 4.42 | 0: [] |
| 3x-1 | 16 | 130 | 8.12 | 0: [] |
| 3x-1 | 20 | 195 | 9.75 | 0: [] |

**Table D. Hyperfinite cut of the functional graph on $[1, 2^{16}]$** (delete one height class mod $h$; the pieces are labelled trees of height $< h$).

| world | h | cut fraction | largest piece | piece types | share in 20 commonest types | cyclic vertices |
|---|---|---|---|---|---|---|
| 3x+1 | 4 | 0.2012 | 6 | 13 | 0.799 | 2 |
| 3x+1 | 6 | 0.1251 | 18 | 89 | 0.498 | 2 |
| 3x+1 | 8 | 0.0813 | 40 | 290 | 0.416 | 2 |
| 3x+1 | 10 | 0.0704 | 80 | 840 | 0.353 | 2 |
| 3x+5 | 4 | 0.2003 | 6 | 13 | 0.800 | 69 |
| 3x+5 | 6 | 0.1254 | 18 | 93 | 0.516 | 69 |
| 3x+5 | 8 | 0.0878 | 38 | 411 | 0.400 | 69 |
| 3x+5 | 10 | 0.0696 | 84 | 888 | 0.346 | 69 |
| 3x-1 | 4 | 0.1992 | 6 | 13 | 0.801 | 15 |
| 3x-1 | 6 | 0.1256 | 18 | 91 | 0.497 | 15 |
| 3x-1 | 8 | 0.0858 | 38 | 397 | 0.386 | 15 |
| 3x-1 | 10 | 0.0703 | 78 | 878 | 0.348 | 15 |

## 4. Verdict, both ways

- Not shown: that a Collatz counterexample contradicts any known lower bound. Not shown either: that no such argument exists. A failed construction is not a refutation of the approach.
- Shown (paper + exact computation): same-$n$ meeting paths carry no information beyond the direct pair; literal transport of the external pattern stops at polarity (A) and dilution (B); in the column model (C) the missing object is one non-identity comparison between two fixed forms, which is exactly the fixed-pair target of the steer.
- Control verdict: every construction above behaves identically in 3x+5, 3x-1 and W+ up to the step "seed estimate for one pair", so none proves anything false, and none proves anything about 3x+1 yet.

**Next steps anyone can pick up.** (1) The pair transfer operator of section 1, in 3x+1 and 3x+5 side by side. (2) Read BSD section 12.7 for its independence hypotheses and say whether its reconstructed object is a group-valued cocycle (invertible) or a preorder; Collatz implications are meetings (symmetric), so a group-valued version would have to act on edges that move $n$.
