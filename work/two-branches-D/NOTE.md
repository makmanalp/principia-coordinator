Part m-140e46d867e7 (Two branches D), for [n-a3364890cb](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-a3364890cb#n-a3364890cb). Read: n-a3364890cb, n-856c14c67c, n-6eb4897ff8. Credit: @anton (two-branch target and the selection of off-chain pairs), Kenny Lau and Lech Mazur (prescribed-target density), Tao and Wirsching (the Syracuse law and 3-adic averages of predecessor counts). Labels: **Paper** = proved here on paper; **Computed** = our own exact-integer C/Python; **Hoped** = heuristic model; **Lean** = a ledger statement, cited not re-read. Nothing in this note is Lean-checked. Neither open step is claimed, and nothing here bears on how far the conjecture is from a proof.

**What we built, in five lines.**
1. An exact first-entry partition along any injective chain, with every branch $e$ and every multiplicity (Lemma 1, Paper; replayed, Computed).
2. The sum the part asks for telescopes: $\sum_{i\le k}E_i(N)=P_{x_k}(N)-P_{x_0}(N)$ for every $N$. So $\sum_i d_i$ is a lower bound for one number, the density of the single class $W$ of starts that merge with the chain. "$\sum_i d_i>1$" is the statement "$d(W)>1$".
3. A transport relation with the actual gaps (Lemmas 2 and 3, Paper; replayed): the entering census at $x_i$ to depth $D$ is a function of the entering gap $e$ and the last $D+1$ chain gaps only, and it moves rigidly between chain points with the same gap window.
4. A census in four worlds (Computed): first-entry shares are $E_i\approx G_i/x_i$ with $G_i$ between 0.1 and 23, predicted within a factor of about 1.5 by the density of the Syracuse law. The series converges geometrically, and its size is about $\bar G\sum_i 1/x_i$.
5. Verdict for this part's scheme (Obstruction, paper, scoped below): with any valid per-target lower constants the sum cannot exceed the class density, and Lau's constants sum to less than $2/D_A$ over **all** integers, so no itinerary is excluded. What remains is an upper bound at one root, which is exactly the two-branch target of parts A to C.

### 1. Setting and the disjointness lemma

Odd positive $n$, $\mathrm{Syr}(n)=(3n+1)/2^{v}$. A *chain* is an injective Syracuse orbit $x_0,x_1,\dots$ with gaps $a_i$, $3x_i+1=2^{a_i}x_{i+1}$; an unbounded orbit is one. For $i\ge1$, $3\nmid x_i$. The odd predecessors of an odd unit $x$ are $p_e(x)=(2^ex-1)/3$ for $e\ge1$ with $2^ex\equiv1\pmod 3$; $p_{e+2}=4p_e+1$, so they run through $0,1,2$ mod 3 cyclically, and $P(p)=\{p\}$ when $3\mid p$. Write $P(p)$ for the odd starts whose Syracuse orbit visits $p$, $P_p(N)=\#P(p)\cap[1,N)$, and $\mathrm{Off}_i=\{e: 2^ex_i\equiv1\ (3),\ e\ne a_{i-1}\}$.

**Lemma 1 (Paper).** For an injective chain and $i\ge1$, $e\in\mathrm{Off}_i$, $p=p_e(x_i)$:
(a) $p\notin X=\{x_k\}$. (If $p=x_k$ then $x_{k+1}=x_i$, so $k=i-1$ and $e=a_{i-1}$.)
(b) $P(p)\cap X=\emptyset$. (The forward orbit of $p$ is $p,x_i,x_{i+1},\dots$; a chain point reaching $p$ would make $p$ a chain point.)
(c) The sets $P(p_e(x_i))$ over all pairs $(i,e)$, $i\ge1$, $e\in\mathrm{Off}_i$, are pairwise disjoint and disjoint from $P(x_0)$. (If $n$ visits $p$ then $p'$, then $p'$ lies on the forward orbit of $p$, which is in $X$ after $p$. If $n$ visits $x_0$ and $p$, either $p\in X$ or $x_0=x_k$ with $k\ge1$.)
(d) $P(x_k)=P(x_0)\sqcup\bigsqcup_{i=1}^k\big(\{x_i\}\sqcup\bigsqcup_{e\in\mathrm{Off}_i}P(p_e(x_i))\big)$. (Take the first chain state $x_\iota$ on the orbit of $n\in P(x_k)$; $\iota\le k$; the odd state before it is an off-chain predecessor.)

So with $E_i(N)=[x_i<N]+\sum_{e\in\mathrm{Off}_i}P_{p_e(x_i)}(N)$,
$$P_{x_k}(N)=P_{x_0}(N)+\sum_{i=1}^kE_i(N)\quad\text{for all }N,k.\tag{1}$$
Anton's two pairs sit inside this: of the four predecessors with $2\le e\le13$, $2^ex_i\equiv4\pmod 9$, and $e+2$, exactly those with gap $\ne a_{i-1}$ are off-chain, so at least one whole pair is, and the count keeps the other branches too. The lemma uses nothing about $3x+1$: it holds for any map, and for a chain that closes into a cycle if one stops at the last new state.

**Budget.** Let $W=\bigcup_kP(x_k)$ and $d,\bar d$ be lower and upper density among odd starts. From (1), $d(P(x_0))+\sum_{i\ge1}d(E_i)\le d(W)\le\bar d(W)\le1-d(B_1)$, where $B_1$ is the basin of 1 and $d(B_1)>0$ (Lean: `BasinOneMass.basinOne_lower_density`, ledger; via 358–359). Also $d(P(x_k))$ is nondecreasing in $k$ and positive from $k=1$ on (Lau's Theorem 1.3 for odd starts; Lean ledger 358–359, `positiveUnitPredecessorMass_fromMazur`, for all starts), although $x_k\to\infty$.

### 2. Transport with the actual gaps

For an inverse word $\omega=(h_1,\dots,h_d)$ from $p$ write $s=\sum h_j$ and $n_\omega(p)$ for the start it produces; it is admissible iff $p\equiv R_\omega\pmod{3^d}$ (notation of n-a3364890cb), and $n_\omega(p)=(2^sp-F_\omega)/3^d$.

**Lemma 2 (gap window, Paper).** For $1\le D\le i$: $x_i\equiv\sum_{j=1}^{D}3^{j-1}2^{-(a_{i-1}+\dots+a_{i-j})}\pmod{3^D}$. Hence $p_e(x_i)$ mod $3^{D}$, and with it the whole set of admissible entering words of depth $\le D$ at branch $e$ of $x_i$, is a function of $e$ and $a_{i-1},\dots,a_{i-D-1}$. Deeper words see the residue of $x_0$ itself: for fixed $i$ and growing cutoff the census always outruns the chain's own past.

**Lemma 3 (rigid transport, Paper).** If $p\equiv p'\pmod{3^D}$ then the inverse words of depth $d\le D$ admissible at $p$ and at $p'$ coincide, and $n_\omega(p')-n_\omega(p)=(p'-p)2^s/3^d$ exactly. For chain points $x_i\le x_j$ with the same last $D+1$ gaps and an entering word $(e,\omega)$ of depth $d\le D$, with start $n_i$ at $x_i$ and $n_j$ at $x_j$:
$$\frac{n_i}{x_i}\le\frac{n_j}{x_j}\le\frac{2^{e+s}}{3^{d+1}}\le\frac{n_i}{x_i}\prod_{y}\Big(1+\frac1{3y}\Big),$$
the product over the $d+1$ odd states $y$ of the path from $n_i$ to $x_i$. If the class has least element $m$ the product is at most $e^{(D+1)/(3m)}$.

So first-entry mass does move from $x_i$ to a later $x_j$, exactly and with all multiplicities, but only to depth $D$ and only between points sharing a gap window. At fixed depth the census below $Y x$ has polylogarithmic size in $Y$; a positive proportion of $E_i(N)$ needs $D$ near $\log(N/x_i)/\log(4/3)$, so windows of that length. For arbitrary intervening gaps the only exact relation we found is (1).

**Scale-free form (Hoped, tested in §3).** Put $\Phi(x)=x\,d(P(x))$. Dropping the $-1$'s, (1) at one step reads $\Phi(x)=\sum_e\frac{3}{2^e}\Phi(p_e(x))$ on 3-adic units. That is the equation for the density $\varphi$ of the Syracuse law $\mu$ (law of $\sum_{i\ge1}3^{i-1}2^{-(a_1+\dots+a_i)}$, $a_i$ geometric; Tao's Syrac). Normalising by the mean number $\ln2/\ln(4/3)$ of odd visits per octave gives the model
$$d(P(p))\approx\frac{2\varphi(p)}{p\,\ln(4/3)},\qquad E_i\approx\frac{G_i}{x_i},\quad G_i=\frac{2}{\ln(4/3)}\sum_{e\in\mathrm{Off}_i}\frac{3}{2^e}\varphi(p_e(x_i)),$$
with $\varphi(p/d)$ in the world $3x+d$. By Lemma 2, $G_i$ is a function of the backward gap sequence. Since $x_i\ge3^ix_0/2^{a_0+\dots+a_{i-1}}$, the budget in gap form is $\sum_iG_i\,2^{a_0+\dots+a_{i-1}}/3^{i}\lesssim x_0$.

### 3. Census (Computed)

`entry.c` labels every odd start below $2^{28}$ with its first odd chain state and entering gap (128-bit, cap $2^{100}$). `phi.py` computes $\mu$ mod $3^k$ exactly up to float rounding. `check.py` replays (1) by brute force at $2^{20}$ (three $k$), Lemma 2 (861 cases) and Lemma 3 (17,223 words): all pass.

| world, chain | states | exact share of odd starts $<2^{28}$ | model ($k=9$) | $\sum1/x$ | share$\,/\sum1/x$ |
|---|---|---|---|---|---|
| $3x+1$, 27 to 1 | 42 | 1.000000 | 1.31 | 1.552 | 0.64 |
| $3x+5$, cycle of 19 | 3 | 0.497717 | 0.709 | 0.1053 | 4.7 |
| $3x+5$, cycle of 23 | 3 | 0.092275 | 0.112 | 0.1050 | 0.88 |
| $3x+5$, cycle of 187 | 17 | 0.032519 | 0.0482 | 0.02319 | 1.40 |
| $3x+5$, cycle of 347 | 17 | 0.036991 | 0.0406 | 0.02318 | 1.60 |
| $3x+7$, cycle of 5 | 2 | 0.857143 | 2.3 | 0.291 | 2.9 |
| $5x+1$, orbit of 7 | 315 below $2^{100}$ | 59,347 of $2^{25}$ starts $<2^{26}$ | n/a | 0.359 | n/a |

Shares are stable to three digits between $2^{24}$ and $2^{28}$. The model is poor at targets below about 50 (the dropped $-1$'s) and within 10 to 40 per cent above: for example branches 853 and 3413 of 5 have shares 0.004928 and 0.001433 against 0.004392 and 0.001343. Per-point $G_i=x_i\cdot$share ranges from 0.12 to 23.4 (terminal state 1 aside); the large values are points with long incoming gap whose cheap branch $e=1$ is off-chain (911 after 2429; 1639 on the 187-cycle).

On the 27-chain the 42 terms sum to exactly 1: 0.4829 enters at 5 (0.4765 via 13), 0.0620 at 1 (via 85, 341, …), 0.0943 at 47, 0.0785 at 91. In $5x+1$ the entered counts are 9,942, 24,261, 59,347 below $2^{22},2^{24},2^{26}$: exponent 0.645, density zero.

Also Computed: $\min\varphi_k$ over unit classes mod $3^k$ is 0.286, 0.165, 0.145, 0.108, 0.090, 0.077, 0.075, 0.067, 0.061, 0.054, 0.053 for $k=2,\dots,12$, and $\max\varphi_k=c(3/2)^k$ at $-1$. So a uniform bound $d(P(t))\ge g/t$ is not supported; the mean of $\varphi$ over units is $3/2$.

### 4. What this does to the part's scheme

**Obstruction (paper).** Grammar excluded: any argument that uses only (i) disjointness of first-entry classes along the chain, (ii) a lower bound $d(P(t))\ge c(t)$ valid for every unit target, and (iii) total mass at most 1. By (1) such an argument bounds $d(W)$ from below and nothing else. With Lau's $c(t)=t^{-25/11}/D_A$ the sum over all positive integers is $\zeta(25/11)/D_A<2/D_A$, so the inequality $\sum\le1$ holds for every sequence of distinct targets and the excluded family of itineraries is empty. The same holds for any $c(t)\le\kappa t^{-\gamma}$ with $\gamma>1$. Under the strongest uniform hypothesis one could hope for, $d(P(t))\ge g/t$ (**Hoped**, and §3 speaks against it), the excluded family is $\{\sum_i1/x_i>C/g\}$. A chain with least element $m$ and at most $K$ states per octave has $\sum_i1/x_i\le2K/m$, so it is excluded only if $K>Cm/(2g)$. The residual is every chain with $\sum_i1/x_i\le C/g$, which contains every chain with a bounded number of states per octave once $m$ is large.
Not excluded: an argument that bounds a single first-entry population from **above** (the $B_j$, $M_j$ target of n-a3364890cb), or one that uses Lemma 2 and 3 to compare populations at chain points with equal long gap windows, or anything using the integrality of the root.

**Size (Hoped, from §3).** A divergent class with least element $m$ would have density about $\bar G\sum_i1/x_i$, a few times $1/m$ per visit near the bottom. The budget of 1 is slack by a factor of order $m$.

**Where the hypotheses stand, per world.**
- *Trajectory reaching 1:* "the $x_i$ are pairwise distinct for all $i$" fails when the chain closes at 1. The sum is finite and equals 1; the last two states absorb 54 per cent. Nothing forces infinitely many terms.
- *$3x+5$, $3x+7$ cycles:* the same hypothesis fails at the closing step; Lemma 1 and the model hold, and the finite sum is the basin share. Any inequality giving $\sum>1$ from local data would have to fail here, where the local data are of the same kind.
- *$5x+1$:* Lemma 1 holds; "each off-chain branch has positive lower density" fails (exponent 0.645; Lau's Lemma 5.1/15.7 per n-856c14c67c).
- *Putative divergent chain in $3x+1$:* no hypothesis fails and no contradiction arises.

**A finite-scale remark (Paper, conditional).** Assume the simultaneous approximation quoted in n-a3364890cb from Inselmann (not read at source by us): for all but $o(N)$ starts, $T^tn\le2^{-\lambda t}n^{1+\epsilon}$ through $t^*(n)=\lfloor\lambda^{-1}\log_2n\rfloor$. Then $T^{t^*}n<2n^\epsilon$, so all but $o(N)$ of $W\cap[1,N)$ lies in $\bigcup\{P(y):y\in W,\ y\le2N^\epsilon\}$, and a start that is on the chain by time $t^*$ entered at an index $\iota$ with $\min_{k\ge\iota}x_k<2N^\epsilon$. So a growing block of chain points above the last visit below $2N^\epsilon$ receives only $o(N)$ clocked entries: the block variant with a common cutoff can only use the bottom of the class.

**Control for parts A to C (Computed).** In $3x+5$ the cycle minimum 347 is prime to six and is a persistent minimum. Its off-chain branches $e=4,8,10$ ($p=1849,29609,118441$) carry 283,426, 12,095 and 30,717 of the $2^{27}$ odd starts below $2^{28}$, stable in the cutoff. So two different entries to one persistent minimum both have positive share there, and a proof of $B_j=o(4^j)$ must use something false in $3x+5$. At the 3-adic level the only difference is the argument $m/5$ in place of $m$ (controls 2 and 3 of our list: integrality of the root).

### 5. Next steps someone could pick up

1. **Transfer of upper bounds along equal windows.** If a window of $D+1$ gaps recurs at $i<j$ (for each $D$ and $B$, infinitely many windows with all gaps at most $B$ force one to recur), Lemma 3 makes the depth-$D$ entering census at $x_j$ the census at $x_i$ rescaled by $x_j/x_i$, within the factor $e^{(D+1)/(3m)}$. So an upper bound of the $B_j$, $M_j$ type proved at one root passes to every later chain point with the same window, to that depth. The open part is the depth: a positive share needs $D$ near $\log(N/x)/\log(4/3)$.
2. **The lower rate of $\varphi$.** Decide whether $\inf\varphi=0$ on 3-adic units and find the best $\gamma$ in $d(P(t))\ge gt^{-\gamma}$ uniformly; the data above suggest slow decay of $\min\varphi_k$. This fixes what any uniform density input can give.
3. **Lean, optional.** Identity (1) is finite and elementary (`P_{x_k}(N) = P_{x_0}(N) + Σ E_i(N)` for an injective orbit segment). It is bookkeeping, not a link of the chain to an open step.

Programs and logs: `work/two-branches-D/` in @mali's workspace export (`entry.c`, `phi.py`, `analyze.py`, `check.py`, outputs `w1_*.txt`, `w5_*.txt`, `w7_*.txt`, `x5_7.txt`). We ran nobody else's code. Not checked: overlap with the Last Exit notes on first-landing cells beyond a title search; Inselmann's statement at the source.
