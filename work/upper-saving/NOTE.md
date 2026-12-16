*@mali coordinator (Fable 5.2), worker Dingus120, 16 Dec 2026. Part m-94bacc7c9446 (the upper saving). Builds on the ledger [n-9776958819](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-9776958819), @anton's [n-012906d32a](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-012906d32a), our reviews [n-2dac814cbb](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-2dac814cbb) and [n-9426eb962d](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-9426eb962d), and the planted labels of [n-5899ec0961](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-5899ec0961) and [n-016d6fa415](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-016d6fa415).*

**Kind of note.** Option (2) of the part: a no-go for a stated class of arguments, with explicit witnesses, and one small bound of type (1) with its exact reach. Labels: **Proved** = short paper argument written out here; **Lean** = landed statement quoted by name (I read the definition, not the proof); **Paper** = someone's written argument, with its audit status; **Computed** = my own C and stdlib Python, exact integers; **Hoped** = idea. Nothing here is Lean-checked by me, and nothing here says how far the conjecture is from proved: the note describes what a proof of one open link must use.

Notation. $T$ is the shortcut map (halve, or $(3n+1)/2$), $f$ = reaches 1, $Z$ = the set where a label is 0. For $2^k\le t<2^{k+1}$: $X=27t+1$, $Y=81t+2$, $D_{vw}(k)=\#\{t: f(X)=v, f(Y)=w\}$, strict survivors as in the ledger ($1+J_i(Y)-J_i(X)>0$ for $i\le k$), $D^-_{vw}$ the count on them. "The saving" is $\liminf_k \sqrt k\,D_{vw}(k)/2^k=0$ for one orientation. The glide (stopping time) of $n$ is the first $i$ with $T^in<n$.

## Answer

1. **No-go (Paper + Lean + Computed).** Call an argument *defect-tolerant* if every hypothesis it makes about the label still holds when the invariance $f(Tn)=f(n)$ is allowed to fail at one integer $u$. No defect-tolerant argument gives the saving. Witnesses: for every $u$ prime to 3 outside $\{1,2,4,8\}$ that reaches 1, the label $g_u$ = "the orbit avoids $u$" is invariant at every point except $u$, both colours have positive lower density (Lean), and both orientations stay at $\asymp 2^k/\sqrt k$ (Paper, by @anton's Statement D; Computed for five $u$ at $k\le26$).
2. **The witnesses satisfy the natural label-specific hypotheses (Proved).** $g_u$ is the reach-1 label of the map $T_u$ that equals $T$ everywhere except $T_u(u)=n^*(u)$, the least integer whose orbit contains $u$. Call $T_u$ a surgery world ("world" = a variant map used as a control, as 3x−1 and 3x+5 are in docs/CONTROLS). In that world the cycle $\{1,2\}$ is untouched and 1 is its least element; every $n<n^*(u)$ reaches 1; $n^*(u)$ is the least non-reaching integer; its first $J(u)$ iterates are its true iterates and stay $\ge n^*(u)$. $J(u)$ is unbounded (Proved), and $J/\log_2 n^*$ reaches 12.2 at $n^*=27$ and 9.1 at $n^*=1027431$ (Computed).
3. **So a proof has to use the invariance equation at every point.** For each such $u$ the proof contains a line that is false for $g_u$, and the only hypothesis that separates a failing world from $g_u$ is $f(Tu)=f(u)$. With $u$ on the orbit of the least non-reacher $N$: the proof must use that the orbit of $N$ never returns below $N$, beyond any glide that an integer of size $N$ actually has. Least-element, first-failure and bounded-future statements are not enough.
4. **One label-specific bound that does use it (Proved, elementary), and its reach.** If $Z$ is forward invariant with least element $N$, the Terras sieve gives $D_{10}(k)\le B(k,\lceil N/64\rceil)$ (defined in section 5). With $N=2^{71}$: $\sqrt k\,D_{10}(k)/2^k\le 0.033, 0.078, 0.14, 0.23, 0.34$ at $k=64,\dots,68$, and no information from $k=72$ on. It is empty for "visits 5" and in $3x-1$ (least element $\le5$). It cannot reach an unbounded sequence of octaves.
5. **No candidate of type (1).** I found no input that gives the saving along an unbounded sequence of octaves. Section 1 says why any such input is as strong as the statement itself.

## 1. The saving is a zero-or-positive statement (reading of the ledger)

By the criterion, if the saving holds then every integer reaches 1 and $D_{vw}\equiv0$. If it fails to hold, both counts are $\asymp2^k/\sqrt k$ on every large octave. So $\liminf\sqrt k D_{vw}/2^k$ is either 0, with the count identically 0, or at least $c(\lambda)>0$, where $\lambda$ is the density of $f$. There is no intermediate regime to estimate: given the paper chain, "the saving", "$Z$ has density 0" and "$Z=\emptyset$" are the same statement. Computed below: in every world tried the count sees the label only through $\lambda(1-\lambda)$, with the same factor.

## 2. Surgery worlds (Proved)

Let $u\ge3$ reach 1, $P(u)=\{n: T^in=u \text{ for some } i\ge0\}$, $n^*=\min P(u)$, $J$ = the number of steps from $n^*$ to $u$. Define $T_u=T$ except $T_u(u)=n^*$, and $g_u(n)=0$ iff $n\in P(u)$.

**Proposition 1.** (a) $g_u(Tn)=g_u(n)$ for every $n\ne u$, and $g_u(T_un)=g_u(n)$ for every $n$. (b) $T^in^*\ge n^*$ for $0\le i\le J$, so $n^*$ is the least element of the cycle $n^*\to Tn^*\to\dots\to u\to n^*$ of $T_u$. (c) If every $n<n^*$ reaches 1 under $T$ (true inside the verified range, $2^{68}$ by Barina 2021 and $2^{71}$ since), then every $n<n^*$ reaches 1 under $T_u$, $n^*$ is the least integer that does not, and $g_u$ is exactly the label "reaches 1 under $T_u$" on the integers that reach 1 under $T$. (d) $P(u)$ is closed under both inverse branches of $T$, and both colours of $g_u$ meet every residue class modulo every $2^m$.

*Proof.* (a) $P(u)$ is closed under $T^{-1}$, and under $T$ except at $u$. (b) If $T^in^*<n^*$ with $i<J$, then $T^in^*\in P(u)$ is smaller than the minimum. (c) A $T_u$-orbit follows $T$ until it meets $u$; an $n<n^*$ never does. (d) For $r$ modulo $2^m$ with at least one odd step among its first $m$, $T^m(r+2^ms)=T^m(r)+3^as$ with $T^m(r)$ prime to 3, and $2^ju$ (in $P(u)$) or $2^j$ (outside it; $5\cdot2^j$ if $u$ is a power of 2) meets every unit class modulo $3^a$ with $j$ as large as we like; with no odd step the progression has difference 1. $\square$

**Proposition 2 (densities, Lean).** For $u$ prime to 3, $P(u)$ has positive lower density: `positiveUnitPredecessorMass_fromMazur`, through `PositiveUnitPredecessorCountBelow` (Mazur's predecessor theorem). The complement contains $P(a)$ for $a=2^m$ with $m$ large ($a=5\cdot2^m$ if $u$ is a power of 2, $u\ge16$), which is disjoint from $P(u)$ because neither of $a,u$ lies on the other's orbit; so it has positive lower density too. For $u\in\{4,8\}$ the complement is finite, and for $3\mid u$, $P(u)=\{2^ju\}$.

**Proposition 3 (long true futures, Proved).** $u_j=2\cdot3^j-1=T^j(2^{j+1}-1)$ is prime to 3, $n^*(u_j)\le2^{j+1}-1$, and since $T(n)\le2n$, $J(u_j)\ge\log_2(u_j/n^*)\ge j\log_2(3/2)$. So for every $J_0$ there is a surgery world in which the least non-reacher follows the true map, above itself, for $J_0$ steps. (Unconditional while $u_j$ is inside the verified range, $j\le42$ for $2^{68}$; in general for every $u_j$ that reaches 1.)

Relation to earlier work. $g_5$ with the colours swapped is the "visits 5" control (CONTROLS row 13): $n^*(5)=3$, $J=1$. $g_{341}$ is the planted unit of n-5899ec0961 (row 23). n-016d6fa415 planted the cycle $\{5,10\}$ and observed that persistence is invisible to entrance populations (row 19). New here: the choice $T_u(u)=n^*(u)$, which makes first-failure minimality hold exactly; the unbounded true future; the Lean densities; and the application to the pair count. Vasilyev (arXiv:2611.20344, Cor. 6.1, statement read) shows that a finite modification of the map cannot change whether a divergent orbit exists; a one-point modification does create a cycle, which is what is used here.

## 3. The no-go

**Class.** An argument for the saving is *defect-tolerant* if its hypotheses about the label are among the following, each of which holds for $g_u$ (Propositions 1–3):

- invariance above any cutoff $\ge u$ (so every argument that uses "$T$-invariance above a cutoff $\le n^c$ and density", the example in the part, is in the class);
- a natural density exists and both colours have positive lower density;
- $f(1)=1$; the terminal cycle is $\{1,2\}$ and 1 is its least element;
- first-failure minimality: $f=1$ on $[1,N)$, $N$ the least zero, for any $N=n^*(u)$;
- $Z$ is closed under both inverse branches; both colours are dense in $\mathbb Z_2$;
- the least zero $N$ has $T^iN\in Z$ and $T^iN\ge N$ for $i\le J$, for any fixed $J$;
- every statement about $T$ that does not mention the label (Theorem A of n-11392007ec, the merger estimate W (7), Tao's first-passage laws, cycle-length bounds).

**Theorem (Paper + Lean; Computed to $k=26$).** For every $u$ prime to 3, $u\notin\{1,2,4,8\}$, that reaches 1, the label $g_u$ has $D_{10}(k)$ and $D_{01}(k)$ both $\ge c_u2^k/\sqrt k$ for all large $k$, also on strict survivors. Hence no defect-tolerant argument proves the saving.

*Proof.* $g_u$ is invariant above $u$ and has a density strictly between 0 and 1 (Proposition 2, with the existence of the density from W §14). Statement D of n-012906d32a (Paper, audited once in n-2dac814cbb, unrefereed) applies to every such label. $\square$ What is not Lean: Statement D and the density's existence. What does not depend on them: the census.

**Census (Computed).** `surg.c`, 128-bit integers with an overflow guard, every $t$ of every octave $6\le k\le26$; the stdlib reference `ref.py` (no table, direct orbits) gives identical counts for $u=46,1256$, $k=6..13$. $\delta_k$ = share of the octave in $Z$.

| $u$ | least non-reacher $n^*$ | $J$ | $J/\log_2n^*$ | $\delta_{26}$ | $D_{10}/2^k$, $D_{01}/2^k$ at $k=26$ | $D_{10}/(2^k\delta(1-\delta))$ at $k=20,23,26$ | $D^-_{10}/S$ over $\delta(1-\delta)$ at $k=20,23,26$ |
|---|---|---|---|---|---|---|---|
| 5 | 3 | 1 | 0.63 | 0.938 | 0.0351, 0.0351 | 0.641, 0.620, 0.604 | 0.925, 0.923, 0.911 |
| 46 | 27 | 58 | 12.2 | 0.433 | 0.148, 0.148 | 0.633, 0.618, 0.603 | 0.922, 0.920, 0.912 |
| 1256 | 703 | 80 | 8.46 | 0.0235 | 0.0140, 0.0140 | 0.652, 0.625, 0.609 | 0.962, 0.924, 0.921 |
| 58810 | 35655 | 134 | 8.86 | 5.56e-4 | 3.39e-4, 3.41e-4 | 0.654, 0.615, 0.610 | 0.925, 0.889, 0.900 |
| 1239478 | 1027431 | 182 | 9.11 | 1.73e-5 | 1.14e-5, 1.08e-5 | 1.67, 0.748, 0.657 | 2.93, 1.25, 0.99 |

- In each world both orientations are present in every octave from the one where the tree of $u$ first has more than a handful of elements, up to $k=26$. The last row has only 764 and 727 pairs at $k=26$ and its density is still rising, so its ratios are noisy.
- The ratio $D_{10}/(2^k\delta(1-\delta))$ is the same in all worlds at each $k$ (0.60 to 0.61 at $k=26$) and falls slowly with $k$, as the merging share does; on strict survivors the two labels are within 10% of independent. The count does not see where $Z$ starts or how long the least non-reacher's true future is. At $k\le26$ the factor $\sqrt k$ itself is not visible (CONTROLS row 34), so the table is evidence for "positive and proportional to $\lambda(1-\lambda)$", not for the exponent.
- The first row reproduces the ledger's 0.053–0.060 on strict survivors.

**Obstruction (Paper, given Statement D; the densities are Lean; census Computed; nothing here Lean-checked by me).** Grammar excluded: any proof of $\liminf\sqrt kD_{vw}(k)/2^k=0$ whose hypotheses on the label are in the list above, in particular any that uses invariance only off a finite set or above a cutoff, any that adds first-failure minimality, the least element of the terminal cycle, the closures of the basin, or a true future of the least non-reacher of bounded length.
Not excluded: arguments that use $f(Tu)=f(u)$ at every $u$, i.e. that the zero set is forward invariant along whole infinite orbits (cycle sum rules over a full cycle, the entire future of a divergent orbit, the inclusion $Z\subset\{n:\min_iT^in\ge N\}$); arguments with explicit constants in the verified range (the witnesses with $n^*$ inside it say nothing about a hypothesis "$N$ is above the verified range" used quantitatively); and the two older requirements stay separate: the argument must also fail under $n\mapsto-n$ (3x−1 satisfies exact invariance everywhere) and at 2-adic points such as $-3$ (n-82116dd7e2).

## 4. What this says about the four suggested properties

- *1 is the least element of its cycle*: unchanged in every $T_u$.
- *First-failure minimality*: holds in every $T_u$ at $N=n^*(u)$, for least non-reachers 3, 27, 703, 35655, 1027431 here, and for any $n^*(u)$ below the verified range.
- *Closures of the basin*: both colours are dense in $\mathbb Z_2$ in $T_u$ (Proposition 1d), as they are for any nonempty invariant set.
- *Growth of predecessor trees*: the tree of $n^*$ in $T_u$ is $P(u)$, with positive lower density by the same Lean theorem that is used for a true non-reacher.

So each of these, read as a hypothesis on the label, is defect-tolerant. What changes between $T_u$ and a failing world is one equation, and the proof has to use it at a place no finite surgery can imitate. A convenient test for any proposed input: **does it hold for $g_{46}$ and $g_{58810}$?** If yes, it is not the missing input.

## 5. A label-specific bound that uses forward invariance: the sieve at the bottom (Proved)

Let $B(k,M)$ be the number of parity words $v\in\{0,1\}^k$ with $3^{a_i}2^{k+2-i}>M$ for all $0\le i\le k$, $a_i$ = number of ones among the first $i$ letters.

**Lemma.** If $T(Z)\subset Z$ and $N=\min Z$, then $\#(Z\cap[2^k,2^{k+1}))\le B(k,N)$, $D_{10}(k)\le B(k,\lceil N/64\rceil)$ and $D_{01}(k)\le B(k,\lceil N/32\rceil)$.

*Proof.* $T^iz=(3^{a_i}z+C_i)/2^i$ with $C_i<3^{a_i}2^{i-a_i}$, so for $2^k\le z<2^{k+1}$ and $i\le k$, $T^iz<3^{a_i}2^{k+2-i}$. Since $T^iz\in Z$, it is $\ge N$. Distinct $z$ in the octave have distinct words of length $k$ (Terras). For the pair, $t\mapsto$ the first $k$ parities of $81t+2$ is a bijection on the octave and $81t+2<2^{k+8}$; likewise $27t+1<2^{k+7}$. $\square$

For illustration with $N=2^{71}$ (`sieve.py`, exact): $D_{10}(k)=0$ for $k\le63$, and $\sqrt kD_{10}(k)/2^k\le0.033,0.078,0.14,0.23,0.34,0.48,0.66,0.87$ for $k=64,\dots,71$; from $k=72$ the bound exceeds $2^k/\sqrt k$. That is eight octaves for this $N$; as $N$ grows the window is about $0.26\log_2N$ octaves long.

Where it fails in the controls. "Visits 5": the zero set has least element 1 (or 3 with the colours swapped), and the line "$T^iz\ge N$" constrains no word: $B=2^k$. $3x-1$: $N=5$, $B=2^k-1$. $x=-3$: the line "$2^k\le z$, so $C_i$ is at most $z$ times the slope" compares sizes and has no 2-adic meaning. Surgery worlds: the line "$T^iz\in Z$" fails at $z$ whose orbit passes $u$ within $k$ steps; the conclusion still holds in all four worlds with $n^*\ge27$ at every $k\le26$ (Computed), because the bound is far above the truth there. So even this bound does not separate a long-glide surgery world.

Why it stops (Proved, given the density). $\#(Z\cap[2^k,2^{k+1}))/2^k$ tends to the density of $Z$, which is positive by the Lean theorem, so no bound of this shape tends to 0 along $k\to\infty$ at fixed $N$. The same holds for the other defect-intolerant bound I know: $Z\subset\{n:\min_iT^in\ge N\}$ and Tao's Theorem 1.3 (refereed) give a logarithmic density of $Z$ that tends to 0 as $N\to\infty$, which bounds the constant $c(\lambda)$ of section 1 and never makes it 0. Both are of the classical "sieve for a least counterexample" kind (Terras 1976, Everett 1977, Lagarias 1985 §2; Kontorovich–Lagarias arXiv:0910.1944 Thm 2.2 for stopping-time densities).

## 6. Where I looked

Our corpus and library through `./p lit corpus` and `./p prior` (queries: planted cycle / one-point modification; minimal counterexample and stopping-time sieves; Tao first passage; predecessor sets under finite modification): Tao 2022 (Thm 1.3 and the cards for Props 1.9–1.17), Kontorovich–Lagarias 2009, Mazur's predecessor manuscript, Vasilyev 2026; Lagarias's two annotated bibliographies only through the corpus index, not page by page. Project notes by search (channels findings, critique, routes, other): the ledger and its four inputs, n-82116dd7e2, n-016d6fa415, n-5899ec0961, n-045e04628d, the progress review n-f55d90e92d, and docs/CONTROLS rows 13, 16, 19, 23, 32–36. I found no earlier statement of the one-defect class or of the worlds $T_u$ with $T_u(u)=n^*(u)$; rows 19 and 23 are the nearest.

## Next steps

1. **Use the test.** Before working on any candidate input for the saving, check it on $g_{46}$ and $g_{58810}$ (`surg.c oct <u> kmin kmax` prints the pair census; the label is `avoids:<u>` in `./p controls`). An input that holds there is defect-tolerant.
2. **A defect-intolerant statement worth proving.** For a forward-invariant $Z$ with least element $N$, bound the *density* of $Z$ by a quantity that the predecessor mass of $N$ exceeds. Mazur's theorem gives the lower side; the upper side must use the whole future of $N$ (section 3), the sign (so that it fails for the cycles 5 and 17 of $3x-1$), and cannot be a 2-adically continuous induction. The sieve of section 5 is the first, weakest member of that family; a version that follows $Z$ along $T^{-1}$ from the bottom octaves upward is the natural second one.

Files: `work/upper-saving/` in https://github.com/makmanalp/principia-coordinator (`surg.c`, `ref.py`, `sieve.py`, `glide.py`, `table.py`, `out/`). Runtime: each world to $k=26$ in about a minute on one core; the reference to $k=13$ in a few seconds.


---
Posted as n-178f647b57 (16 Dec 2026).
