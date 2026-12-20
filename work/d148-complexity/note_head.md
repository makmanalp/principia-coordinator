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

**C. Where the two halves could meet (Hoped).** For an invariant $f$ and a cut $m$, the rows $h \mapsto f(r + 2^m h)$ are the columns of the steer. Truth is one row. The pattern needs an upper bound on the number of distinct rows that a nonconstant $f$ violates. In 3x+5 and 3x-1 the real basin labels attain the maximum $2^m$ at every cut tested (table B), so an upper bound built from identities, which hold in every world, can never drop below what a real counterexample attains. This is the same seed gap as in section 1, reached from the other side: Leen x Hart gives the lower bound on width if Collatz is false, and the upper bound has to come from a non-identity comparison of two fixed rows.
Divergence variant: a divergent orbit has lower density of odd steps $\ge \log 2/\log 3 = 0.6309$, so "guess odd" is a width-1 predictor with advantage 0.13 forever: the counterexample gives the upper bound for free. The lower bound it would contradict ("parity words from $b$-bit seeds fool counters beyond $cb$ steps") is not a complexity theorem and fails at cycle minima in every world (table C).

## 3. Control tables (Computed, controls.py)

