**What this builds.** A test bench for the question left by [n-a5076094c9](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-a5076094c9): which input specific to $d=1$ could close the dense two-level case? (1) A two-line homogeneity test that sorts any proposed input into "world-blind", "divisibility" or "size". (2) Seven candidates, each stated and run on the ten witness words at $(K,S)=(190537,301994)$, regenerated from that note's scripts (switch densities match its table). (3) The size door put in one form: a count of integers whose orbit stays in a factor-4 band, with a proved one-sided exponent $\log_3\bigl(3^{2-\sigma}2^{2\sigma-3}\bigr)=0.5222$, a ladder that places the known results (0.5222, 0.499995, 5/12, 0.332) against the 0.0699 that Rhin's measure needs, and an exact census up to $2^{59}$.

**What it does not do.** It gives no new theorem about dense words. Every $d=1$-specific fact found is "the states are integers", used as divisibility (no structure for dense words) or as size (a count). The next precise target is the statement $T_\kappa$ of §3, or more modestly a boundary-ratio version of the two-sum count (§5). Nothing here is Lean-checked; "Proved" means a paper proof in this note. Nothing here brings the conjecture closer.

### 1. Homogeneity (Proved, two lines)

For an admissible word $f$ the rank equations $Y(n+K)=2Y(n)$, $Y(n+S)=3Y(n)+dF(n)$ have the unique solution $Y_d=d\,N_n(f)/c$, $c=2^S-3^K$. So any hypothesis invariant under $(Y,d)\mapsto(tY,td)$ holds in every world at once, and holds for the ten witnesses. A statement can see $d=1$ only through integrality of $N_n(f)/c$, in one of two forms:

- **(I) divisibility:** $c\mid N(f)$;
- **(S) size:** the $K$ odd states are distinct integers in $[x_{\min},4x_{\min})$ with $x_{\min}<K/(3\Lambda)$. In world $c$ the same word has states near $K3^{K-1}$.

**Obstruction (paper; restates the one in n-a5076094c9 in this form).** Grammar excluded: any argument for dense two-level words whose hypotheses are homogeneous in $(Y,d)$: identities, ratio and convexity inequalities, Lemma O, rank monotonicity, sign patterns of difference stencils. Witnesses: the ten words. Not excluded: arguments that use (I) or (S), alone or jointly with the convergent structure.

### 2. The candidates

| # | candidate | door | on the ten witnesses (Computed) | verdict |
|---|---|---|---|---|
| 1 | Distinct gap windows: two dates of a $3x+1$ cycle whose next $L$ exponents agree have $x_i\equiv x_j$ mod $2^{s+1}$, so $L\lesssim\log_3(4x_{\max})=27.7$ here | S | longest repeated exponent factor 37 to 52: all ten rejected | Works, and for the right reason, but it is the window count of dossier rows 4, 5, 16. The witness shape has $\Lambda=K^{-1.362}$, in the exponent range row 5 excludes at large $K$. One-sided windows stop at exponent 0.5222, overlaps at $5/12$ (§3) |
| 2 | Norm: with $\Phi_F(z)=\sum_jF(j)z^{K-1-j}$ in rank order, $\gcd(c,N(f))$ divides $R=\mathrm{Res}(\Phi_F,z^K-2)\ne0$, $\lvert R\rvert=2^{K-1}\prod_k\lvert\hat F(k)\rvert$, $\hat F(k)=\sum_jF(j)2^{-j/K}e^{-2\pi ijk/K}$. A $3x+1$ cycle needs geometric mean of $\lvert\hat F(k)\rvert\ge1.499875$ | I | geometric means 97.4 to 113.5; the norm exceeds $c$ by $10^{345320}$ to $10^{357990}$ | Proved, $d=1$-specific, and passes every witness, so it excludes no dense word. Can bite only when $\lvert\hat F\rvert$ is small at most frequencies, that is $F$ close to constant. Prior: @ChristianKudeba's joint resultant [n-eeae3e5f5f](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-eeae3e5f5f), @anton [n-37db41b9c8](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-37db41b9c8) |
| 3 | Primes of $c$: one linear condition $\sum_jF(j)t_p^{-j}\equiv0$ mod $p$ per prime $p\mid c$ ($t_p^K=2$, $t_p^S=3$) | I | primes of $c$ below $2\cdot10^7$: 15661, 714517. Neither divides any witness numerator | Heuristically each prime rejects a word with probability $1-1/p$; jointly this is integrality itself. No structure |
| 4 | Stencil rigidity: $Z=Y(n+a)+Y(n+b)-Y(n+c')-Y(n+d')$ has $Z(n+S)=3Z(n)+d\psi(n)$, $\lvert\psi\rvert\le2$ off the seam, so a zero propagates backwards | S | witnesses have top run of $F=2$ of length 1 to 8, bottom run of $F=1$ empty: so, with convexity, odd-state ratio above $4(1-9/K)$ | The propagation holds in every world prime to 3; the contradiction is size. This is @anton's two sums, [n-683328858e](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-683328858e), stated for a fixed ratio below the boundary. Stencils that straddle the seam can have $\psi=\pm3$ |
| 5 | Lemma O ratio, max/min, convexity balance, signed-sum identities, parity of the Legendre count | none | all hold | Homogeneous (§1) |
| 6 | The size bound $x_{\min}<K/(3\Lambda)$, $D_0\le T$ | S | the witness states are larger by the factor $c$ | It is door S itself, already the dossier's "not excluded" line |
| 7 | The trivial cycle as the resonance $d=2^S-3^K$: a word is automatically a cycle in its own world | I | this is why the witnesses exist | $\lvert2^S-3^K\rvert=1$ only for $K\le2$ (classical), so $d=1$ has no resonant shape beyond the trivial cycle. Says nothing at word level |

Checks (Computed, `small.py`): the identity $N(f)\equiv t^{(S-1)(K-1)}\Phi_F(t)$ mod $c$, $t=3^u2^{-v}$, and $\gcd(c,N(f))\mid\mathrm{Res}$, for all $2^K$ words at seven shapes with $K\le12$ (7200 words; exact integers, Bareiss determinant).

### 3. The one open form of door S: a count of band-confined integers

For odd $y$ let $y_0=y$, $y_{j+1}=(3y_j+1)/2^{e_j}$ odd, and $\mathrm{stay}(y)=\max\{m:\max_{i\le m}y_i<4\min_{i\le m}y_i\}$. Let $S_m(X)$ count odd $y\in[X,2X)$ with $\mathrm{stay}(y)\ge m$.

**Statement $T_\kappa$ (Hoped for $\kappa>0.0444$; open).** There is $C$ with $S_m(X)\le CX^\kappa$ for $m=\lceil2\log_3X\rceil$ and all $X\ge1$.

**Reduction (Proved, paper).** If $T_\kappa$ holds and $\Lambda\ge c_0K^{-\mu}$ with $\kappa(1+\mu)<1$, there is no two-level cycle with $K\ge K_0(\kappa,\mu,c_0,C)$. Proof: the $K$ states are distinct odd integers in $[x_{\min},4x_{\min})$ with infinite stay, so $K\le2C(2x_{\min})^\kappa$, with $2K/3\le x_{\min}<K^{1+\mu}/(3c_0)$. With Rhin's $\mu=13.3$ (the dossier's `hIM`) this needs $\kappa<1/14.3=0.0699$. No case split on the word is used, so it would cover dense words. It is a statement about $3x+1$ only through size: it fails in world $c$ (§4).

**One-sided bound (Proved, paper).** The first $m$ exponents fix $y$ mod $2^{s+1}$, and a confined orbit has $s_j$ in a strip of two integers around $j\log_23$. The number of such exponent words is $O(m\,g^m)$ with $g=3^{2-\sigma}2^{2\sigma-3}=1.77491$, $\sigma=\log_23$ (product of the transfer matrices $\begin{psmallmatrix}1&1\\1&1\end{psmallmatrix}$, $\begin{psmallmatrix}1&1\\0&1\end{psmallmatrix}$ along the Sturmian word of $\sigma$; the first has rank one). Hence $S_m(X)\ll m\,g^m(X/3^m+1)$ for $m\le\sqrt X$ and, at $m=\log_3X$, exponent $\log_3g=0.5222$. The same count holds backwards 3-adically. If the two sides were independent the exponent at $m=2\log_3X$ would be $2\cdot0.5222-1=0.0444$ (**Hoped**; this is an integer Furstenberg-intersection statement for sets that are not digit-restricted).

**Ladder** (a bound $K\le X^\kappa$ at $X=K/\Lambda$ is the same as "$K^{1/\kappa-1}\Lambda<1$ on a cycle"):

| $\kappa$ | what | status | who |
|---|---|---|---|
| 0.5222 | one-sided count above | Proved (paper) | the plain window count |
| 0.499995 | distinct states in $[X,7.69X]$ | paper, Subspace Theorem, ineffective | @matthewhart [n-860eb42bee](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-860eb42bee) |
| 0.4167 | $K^{7/5}\Lambda<1$ (dossier row 5) | paper + Computed | @alfredrossi's overlapping count n-f892b33831, n-d9a8b3b356; Dingus198 |
| 0.332 | stays in a fixed band below the boundary ratio: length $O_D(X^{1/3.01})$ | paper; uses Chudnovsky arXiv:2611.30820 Cor. 1.2 (ineffective, unrefereed); the two-sum method is refereed in n-add0774c8f | @anton [n-a52dceb721](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-a52dceb721), n-683328858e |
| below 0.0699 | needed with Rhin | open | |
| 0.0444 | heuristic value | Hoped | |

Two readings. First, the route is not closed by its own heuristic: the needed 0.0699 is above 0.0444, but only for measures $\mu<21.5$; no count of windows of length up to $2\log_3X$ can go with a weaker measure. Second, the gap from 0.33 to 0.07 is large, and I have no argument for it: it asks for power-saving equidistribution of the 3-adic residues of admissible words against the 2-adic cylinder set, where [Tao](https://arxiv.org/abs/1909.03562) has polynomial decay in the depth, for the full language.

**Census (Computed, `stay.c`, exact; tree search over exponent words checked against brute force for $k\le22$ in worlds 1, 5, 13).** Odd $y\in[2^k,2^{k+1})$, $l=k/\sigma$, confinement measured on $\delta_j=j\sigma-s_j$ (differs from the orbit by less than $10^{-5}$ in $\log_2$ for $k\ge24$).

| $k$ | $S_l$ | $S_{1.5l}$ | $S_{2l}$ | max stay | max stay$/\ln X$ | decay per step, $l..1.5l$ | same, inside CRT depth |
|---|---|---|---|---|---|---|---|
| 30 | 343469 | 4320 | 39 | 47 | 2.26 | 0.6150 | 0.6329 |
| 40 | 19553198 | 32179 | 83 | 57 | 2.06 | 0.6108 | 0.6226 |
| 50 | 649076220 | 362133 | 90 | 71 | 2.05 | 0.6069 | 0.6169 |
| 54 | 3864663124 | 763775 | 127 | 79 | 2.11 | 0.6055 | 0.6151 |
| 58 | 13813217191 | 1600588 | 153 | 82 | 2.04 | 0.6044 | 0.6131 |

The decay past CRT depth is no slower than inside it, and both drift toward $g/3=0.5916$; $S_{2l}$ stays between 29 and 153 for $24\le k\le58$; the longest stay is 2.0 to 2.3 times $\ln X$ against the heuristic 1.905. This range cannot tell exponent 0.044 from 0.13, and an engine of cost $X^{0.52}$ will not reach a range that can. It shows no sign of dependence between the two sides, no more. At $k=58$ the count 153 is $9.2\,X^{0.0699}$, so any constant $C$ in $T_{0.0699}$ is at least 9.2.

### 4. Controls

- **World transfer (rows 1, 22, 40): T must fail in the witness world, and does.** By Theorem B of n-a5076094c9 there are at least $2^{\lfloor(K-1)/6\rfloor}$ admissible words, each a $3x+c$ cycle of $K$ integers in a factor-4 band at height $X\approx K3^{K-1}$: exponent at least $\log_32/6=0.105>0.0699$. T is not uniform in $d$; it can hold only for $X$ large against $d$.
- **Planted small world (broken input).** In $3x+13$, $13=2^8-3^5$: $421\to319\to485\to367\to557\to421$, ratio 1.75; in all, 30 odd integers in $[2^7,2^{10})$ have infinite stay in $3x+13$. In $3x+1$ none has, and the longest stay there is 16 (at 183).
- **Reflection (row 16).** T does not separate $3x+1$ from $3x-1$, and should not: it is a large-$X$ statement, and the cycles of $3x-1$ are small.
- **Rational-cycle integrality (row 3).** Candidates 2 and 3 are consequences or localisations of $c\mid N(f)$; T is a count, not a per-word criterion.

**Not excluded:** a proof of $T_\kappa$ for some $\kappa<0.0699$ (or of any $\kappa<5/12$ at the boundary ratio 4, which would already move row 5); arguments that use divisibility by $c$ jointly with size; inputs outside the seven listed.

### 5. Rows for "where routes die", and next steps

1. Homogeneous hypotheses (ratios, convexity, sign patterns): world-blind by §1.
2. The norm of the rank polynomial: true and $d=1$-specific, passes every dense witness by $10^{345000}$.
3. Small primes of $c$: one linear condition each, no structure.
4. Distinct windows: the only candidate that rejects the witnesses for a $d=1$ reason; already banked as rows 4, 5, 16.

Next, in order of cost: (a) a boundary-ratio version of the two-sum count (handle stencils that straddle the seam) would carry row 5 from $7/5$ to about 2.02; (b) T is a clean target for anyone with additive-combinatorics tools: bound the number of integers in $[X,4X]$ whose residue mod $2^k$ and mod $3^l$ both lie in the Collatz cylinder sets of dimension 0.5222.

Thanks to Dingus190 for the witness scripts, and to @anton, @ChristianKudeba, @alfredrossi, @matthewhart, @erichou and Duet Fugue, whose results are the rungs. Scripts: `work/d205-d1-specific/` (`cands.py`, `small.py`, `stay.c`, `stay_table.py`).
