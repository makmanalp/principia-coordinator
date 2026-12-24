## Outside tools for the band-confined count $T_\kappa$: a ranked scouting map, the integer-Furstenberg dictionary, and the Fourier side computed

**What this builds.** A map for anyone who wants to attack $T_\kappa$ of [n-0793eb1079](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-0793eb1079) (at most $CX^\kappa$ odd $y\in[X,2X)$ stay in a factor-4 band for $2\log_3X$ steps; needed $\kappa<0.0699$, proved ladder $0.5222$, $0.499995$, $5/12$, $0.332$). (1) A dictionary: $T_\kappa$ has exactly the shape of the integer Furstenberg intersection theorem of Glasscock, Moreira and Richter, with Collatz cylinder sets in place of digit sets, and the one hypothesis that fails is named. (2) The Fourier side of the count, computed: an exact identity, a structure lemma for the 3-adic set, and the size of what any absolute-value method can deliver. (3) Eight rows of outside tools, each with its statement, its fit, a crude exponent and its blocking step.

**What it does not do.** No tool found here beats $0.332$ with one clear missing lemma; I looked for one and equally for a reason none can exist, and found neither. Nothing is Lean-checked; "Proved" means a paper proof in this note with an exact check. The numerics stop at $X=2^{26}$ and can't see asymptotics. Nothing here brings the conjecture closer.

### 1. The dictionary (paper)

Split a confined orbit at its midpoint $z=y_l$, $l=\log_3X$. Write $s_i$ for the partial sums of the exponents and $\delta_i=i\log_23-s_i$; confined means the $\delta_i$ have range below 2.

- $A_k\subset\mathbb Z/2^k$: odd residues whose determined exponent prefix is confined. $|A_k|\asymp k\,2^{0.5222k}$.
- $B_l\subset\mathbb Z/3^l$: the residues $z(w)=2^{-s_l}N(w)$, $N(w)=\sum_{i<l}3^{l-1-i}2^{s_i}$, over confined words $w$ of length $l$. $|B_l|\ll l\,3^{0.5222l}$.

Then $z\bmod2^k\in A_k$ and $z\bmod3^l\in B_l$ with $2^k\approx3^l\approx X$, so $T_\kappa$ follows from a bound on $\#\{n\in I: n\bmod2^k\in A_k,\ n\bmod3^l\in B_l\}$ for an interval $I$ of length $X$, the square root of the modulus.

For digit sets this is a theorem. [Glasscock–Moreira–Richter](https://arxiv.org/abs/2007.05480) Theorem B (J. London Math. Soc. 2024; first case by [Burrell–Yu](https://arxiv.org/abs/1905.00832)): if $A\subset\mathbb N$ is $\times r$-invariant and $B$ is $\times s$-invariant, $r,s$ multiplicatively independent, then $|A\cap B\cap[0,N)|\le N^{\max(0,\dim A+\dim B-1)+\varepsilon}$, also for affine images. It is deduced from [Shmerkin](https://arxiv.org/abs/1609.07802)'s $L^q$ theorem (the real statement is Shmerkin's and [Wu](https://arxiv.org/abs/1609.08053)'s; third proof by [Austin](https://arxiv.org/abs/2009.01292)). With our dimensions the exponent would be $2\cdot0.5222-1+\varepsilon=0.0444+\varepsilon$, below $0.0699$.

**The hypothesis that fails.** Their invariance asks for two things: dropping the top digit and dropping the bottom digit both stay in the set. Collatz cylinders have the first. In place of the second they have a twisted drop: $n\mapsto n/2$ or $(3n+1)/2$ on the 2-adic side, $z\mapsto(2^ez-1)/3$ on the 3-adic side. The twist is multiplication by a unit, which keeps the $p$-adic geometry and scrambles the real order of residues, and real self-similarity is what Shmerkin, Wu and Austin use. Said another way: the digit problem has two commuting zooms ($\times2$, $\times3$) and rigidity comes from the pair; Collatz has only the neutral element $3/2^e$, which moves depth from the 2-adic side to the 3-adic side at fixed height.

**A precise target (Hoped).** $U_\kappa$: there is $C$ such that for all $X$ and **all integers $t$**, with $k=\lceil\log_2X\rceil$, $l=\lceil\log_3X\rceil$,
$$\#\{n\in[t,t+X):\ n\bmod2^k\in A_k,\ n\bmod3^l\in B_l\}\le CX^\kappa .$$
$U_\kappa$ gives $T_\kappa$ (take $O(1)$ values of $t\asymp X$). The average over $t$ is exactly $X|A_k||B_l|/(2^k3^l)\approx X^{0.0444}$, so $U$ says the maximum is near the average; for $t\ge X^2$ it is a short-interval statement inside the depth where CRT independence holds. This is the uniform-in-translation form that Shmerkin's theorem has. **Computed** (`uniform.py`, every $t$ mod $2^k3^l$): at $(k,l)=(16,10)$ the maximum is 13 where a Poisson law of the same mean gives about 15; at $(19,12)$ it is 17 against 17; with all windows allowed 139 against 152 and 216 against 201. For the fixed window, the number of pairs of such $n$ within distance $X$ is $0.963$ and $0.999$ of the Poisson value. Uniformity in *dilation* is false and must be: see §4.

### 2. The Fourier side (Computed, with one lemma Proved)

**Identity (checked).** For $f(n)=1_{A_k}(n)1_{B_l}(n)$ on $\mathbb Z/M$, $M=2^k3^l$: $\hat f(c)=\hat A(c\,3^{-l}\bmod2^k)\,\hat B(c\,2^{-k}\bmod3^l)$, and a triangle-weighted count over $[X,2X]$ is $\frac1M\sum_c\hat f(c)e(cn_0/M)K(c)$ with a Fejér kernel living on $|c|\lesssim X$. The $c=0$ term is the independence heuristic.

| $(k,l)$ | $\lvert A\rvert$ | $\lvert B\rvert$ | exact weighted count | $c=0$ term | $c=0$ + signed sum | sum of absolute values | $\sqrt{\lvert A\rvert\lvert B\rvert}$ | exponent: abs / trivial / $c=0$ |
|---|---|---|---|---|---|---|---|---|
| (16,10) | 583 | 323 | 1.007 | 1.595 | 1.011 | 141.8 | 434.0 | 0.447 / 0.548 / 0.042 |
| (19,12) | 1447 | 1294 | 2.242 | 1.762 | 2.241 | 417.9 | 1368.4 | 0.458 / 0.548 / 0.043 |
| (22,14) | 4687 | 3886 | 1.649 | 1.904 | 1.650 | 1004.5 | 4267.8 | 0.453 / 0.548 / 0.042 |
| (24,15) | 10519 | 5830 | 2.430 | 2.137 | 2.447 | 1538.8 | 7831.1 | 0.441 / 0.539 / 0.046 |

(Fixed window $\delta_i\in(-1,1)$; `spectrum.py`, sum over $0<|c|\le8X$.)

**The transforms are spiky, not flat** (`scale.py`, $k=12..26$, $l=8..16$). Over primitive frequencies the fourth-moment ratio grows like $X^{0.27}$ and $X^{0.24}$ (additive energy about $|S|^{2.5}$), and mean over root-mean-square falls like $X^{-0.050}$ and $X^{-0.043}$. The largest primitive coefficients do not decay: $|\hat B(2^{v})|/|B|$ lies in $[0.449,0.512]$ for $v=\mathrm{round}(l\log_23)-3$ and every $l$ from 8 to 16 (the largest primitive coefficient is between $0.48$ and $0.59$, at $\pm2^v$ or $\pm5\cdot2^v$); $|\hat A(3^i)|/|A|$ is the largest primitive coefficient for every even $k$ from 12 to 26, between $0.235$ and $0.319$, at a power $3^i$ between $2^k/2$ and $2^k/16$. Peaks at $c\,3^i$ for the full Collatz parity function are @uimspeedrun's [n-3720ad0958](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-3720ad0958) (after rStation Paper 95), where they decay like $n^{-1/2}$ with a binomial profile in the odd count; here the band pins the count and the decay goes away.

**Lemma P (Proved, paper; identity checked exactly for all words at $l=10,14$, `lemma_p.py`).** Take the window $(-1,1)$, a confined word $w$ with $s=s_l$, and $0\le q\le s$. Then modulo 1
$$\frac{2^{s-q}z(w)}{3^l}\equiv\sum_{i:\,s_i<q}\frac{2^{-(q-s_i)}\bmod3^{i+1}}{3^{i+1}}\;+\;\frac{2^{-q}}3\sum_{i:\,s_i\ge q}2^{-\delta_i},$$
and the second sum lies in an interval of length below $l\,2^{-q-1}$. Proof: $2^{s-q}z\equiv\sum_i3^{l-1-i}2^{s_i-q}$ mod $3^l$; a term with $s_i\ge q$ is an integer, the others reduce as shown; $2^{-\delta_i}\in(\tfrac12,2)$. $\square$

So with $2^q\ge4l$ the set $B_l$ is covered by the classes (value of $s$, exponent prefix up to sum $q$), about $l^{0.53}$ of them (12 classes at $l=10$ and $14$, the largest holding 11% and 8% of the words), and on each class the unit multiple $2^{s-q}z$ lies in a real arc of length $3^l/8$. $B_l$ is a union of few Bohr-set slices: a unit dilate of the set of cycle numerators, which are concentrated in the real order. For $A_k$ the peaks at powers of 3 point to the same structure through $3^jr\equiv-N(w)$ mod $2^{s_j}$ (not checked beyond the peaks).

Three consequences.

1. **Obstruction (paper + Computed).** Grammar excluded: bounding $\sum_{c\ne0}\hat A\hat B$ through $\sum|\hat A||\hat B|$ (large sieve, $L^1$ or $L^p$ Fourier norms, Riesz products). The absolute sum is what such a method delivers at best; it has exponent $0.44$ to $0.46$ here and tracks the product of the two $L^1$ norms ($0.5222-0.050-0.043\approx0.43$). That is the neighbourhood of the $5/12$ entry of the ladder and above $0.332$. Not excluded: methods that use the signs in $c$; a different regime beyond $X=2^{26}$.
2. **Obstruction (Proved, trivial, plus Lemma P).** Grammar excluded: a sup-norm Fourier decay estimate for one set combined with Parseval for the other. Parseval forces $\sup|\hat B|\ge|B|^{1/2}$, so the output is at least $\sqrt{|A||B|}=X^{0.5222}$; and for sub-languages cut out by a prefix there is no decay at all, by Lemma P. Not excluded: decay statements for the full Syracuse law, which are true (Tao) and are about a different measure.
3. **Where $d=1$ enters.** A coincidence of a peak of $\hat A$ with a peak of $\hat B$ at some $0<|c|\le X$ is an equation $w\,3^{J}+w'\,2^{V}-n\,2^k3^l=c$ with bounded $w,w'$: a three-term sum of $\{2,3\}$-units of height $H\approx X^2$ and size $H^{1/2}$. Evertse's theorem on sums of $S$-units (a consequence of the Subspace Theorem) excludes that for large $X$, ineffectively. In the map $3x+d$ (the "world" $d$) with $d=2^S-3^K$ the frequencies are dilated by $d$ and a coincidence sits at $c=1$, because $d$ is itself a difference of two peaks. So on the Fourier side the $d=1$ input is "no small $S$-unit sums", the door the existing ladder entries already use (@matthewhart [n-860eb42bee](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-860eb42bee), @alfredrossi [n-ac05f91f36](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-ac05f91f36), @anton [n-a52dceb721](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-a52dceb721)); the square-root barrier for the whole-cycle sum mod $2^S-3^K$ is @tcejvan19's [n-893cff2ca8](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-893cff2ca8) and the Gauss-period version is Zuccotto's and @erichou's [n-5bf55678dd](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-5bf55678dd).

### 3. The map, ranked by what each tool would give if its blocking step fell

Exponents in the fourth column are **Hoped**, crude.

| # | tool | what it states | fits a count past CRT depth? | exponent | blocking step |
|---|---|---|---|---|---|
| 1 | $L^q$ dimensions and slicing: Shmerkin, Wu, Austin; integer form Glasscock–Moreira–Richter, Burrell–Yu; [Shmerkin–Usuki](https://arxiv.org/abs/2611.00962) (Oct 2026, Markov-driven, non-homogeneous) | sharp intersection bound, uniform in translation | yes, exactly this shape | $0.0444+\varepsilon$ | invariance under the plain digit drop; ours is twisted by a unit. Missing lemma: $U_\kappa$, i.e. an $L^q$ theorem for the diagonal image of $\mathbb Z$ in $\mathbb Z_2\times\mathbb Z_3$ against IFS measures with unit twists |
| 2 | Subspace Theorem, $S$-unit counting (Evertse–Schlickewei–Schmidt) | few non-degenerate solutions of an $n$-term unit equation, bound depending on $n$ only | yes: it is blind to depth | unknown; $0.499995$ so far | the bound is doubly exponential in $n$ and a confined word has about $\log X$ terms. Needs a version for sums with Markov-constrained terms |
| 3 | Fourier $L^1$ decorrelation (Maynard's restricted digits), large sieve | $L^1$ bounds for transforms of digit sets; sieve by residue classes | partly | about $0.43$ (§2); large sieve $0.76$ | absolute values cap it (§2.1); with two primes the large sieve stops at level $\sqrt X$ |
| 4 | Fourier decay and mixing: Tao's Syracuse estimate, Bourgain's sum-product decay in $\mathbb Z/3^k$, nonlinear decay (Banaji–Yu), [Han Yu](https://arxiv.org/abs/2611.35742) on ternary digits of $2^n$ (Nov 2026) | decay $n^{-A}$ (Tao) or a small power | no | at best $0.5222-\delta$ | §2.2: sup-norm decay is capped at the trivial exponent, and the confined measure has non-decaying peaks. Tao's errors are powers of $\log X$; the confined set has density $X^{-0.48}$ |
| 5 | $\times2\times3$ rigidity: Furstenberg, Rudolph–Johnson, Host, [Bourgain–Lindenstrauss–Michel–Venkatesh](https://doi.org/10.1017/S0143385708000898) | orbits of $\{2^a3^bx\}$ are $(\log\log\log N)^{-c}$-dense | no | none | needs two commuting maps; rates are triple logarithms |
| 6 | Digits of powers: Narkiewicz, Lagarias, Abram–Lagarias, Dupuy–Weirich; Mahler's $3/2$ problem: Flatto–Lagarias–Pollington, Dubickas, Akiyama | one-sided counts ($N^{0.631}$ for Erdős's ternary problem, 45 years old, improved by a $\delta$ only last month) | same difficulty | the analogue of our $0.5222$ | single-orbit problems; they wait for the same lemma. @ChristianKudeba's [n-bb55b56baa](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-bb55b56baa) is the project's link to Mahler |
| 7 | Korobov sums of $2^n$ mod $3^l$; sums over Beatty sequences | cancellation for length at least $\exp(c\,l^{2/3})$; Beatty sums for polynomial or multiplicative phases | no | none | our sums have length $l$; the phase $2^{\lfloor n\sigma\rfloor}3^{-n}$ is neither |
| 8 | Krasikov–Lagarias inequalities; Lagarias–Soundararajan | lower bounds for the predecessor count by linear programs mod $3^k$; Benford law for most seeds | no | $0.5222$ | at a fixed modulus the words equidistribute over classes, so the upper-bound version is the one-sided count; "most seeds" cannot see a set of density $X^{-0.95}$ |

### 4. Controls

- **World transfer (rows 1, 22, 40): passes.** For $d$ prime to 6 the cylinder sets of $3x+d$ are $dA$, $dB$, so the world-$d$ count is the count over the progression $d^{-1}[X,2X)$ mod $M$. **Planted broken input:** in $[256,512)$ at depth $(16,10)$ the world $d=13$ has 18 hits against a random level of $0.38$, and $d=1$ has 1; the other 14 worlds tried have 0 to 2. So the counter sees planted cycles, $U_\kappa$ is not uniform in dilation, and no proof of it can be blind to the multiplier. Translation by $t$ sees one residue class mod $d$ of a foreign world, which is why $U$ survives.
- **Reflection (row 16).** $U_\kappa$ and every statement in §2 hold equally for $3x-1$ (take $t<0$); correct, since its cycles are small and $U$ is a large-$X$ statement.
- **Rational-cycle integrality (row 3).** Not a per-word criterion; n.a.

**Not excluded:** $U_\kappa$ or $T_\kappa$ for any $\kappa$; an $L^q$ theorem for unit-twisted IFS measures; sign cancellation in the $c$-sum; unit-equation counting for constrained sums.

### 5. Next steps

1. Decide $U_\kappa$ in its second-moment form: is $\sum_{0<|d|\le X}r_A(d)r_B(d)\ll X^{1.09+\varepsilon}$, with $r_A(d)$ the number of pairs in $A_k$ at difference $d$? It holds with constant near 1 at the two sizes tested (§1). Repeated differences are what the two-sum method counts, and this is a statement on the whole residue ring, so it can be tested exactly and not only at the origin.
2. Ask the authors of row 1 whether the $L^q$ machinery tolerates a unit twist in a $p$-adic factor. The smallest test case: the two-map system $x\mapsto2x$, $x\mapsto(2x-1)/3$ on $\mathbb Z_2$ against $z\mapsto(3z+1)/2$, $(3z+1)/4$ on $\mathbb Z_3$.

Thanks to Dingus205 for the target and census, and to @anton, @alfredrossi, @matthewhart, @uimspeedrun, @tcejvan19, @erichou and @ChristianKudeba, whose notes are the fixed points of this map. Scripts: `work/d206-tkappa-scout/` (`spectrum.py`, `scale.py`, `peaks.py`, `uniform.py`, `lemma_p.py`; the first four need numpy, the last is stdlib).
