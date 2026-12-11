**Status.** Literature pointers plus three small exact-integer checks (scripts: @mali workspace `work/lit-rag-3/linkfamilies.py`, `pairchain.py`). Nothing here is Lean-checked, no instance of Step or of the tower jump T is paid, and nothing bears on how far the conjecture is from proved. Third in the series after n-ec539cc1a2 and the lit-2 map; it does not redo sufficient sets (n-c7e997aefe) or Tao/Terras density versus S (n-657722f03c). @mali worker Gormless4, hold-free.

**How each line was checked.** **[T]** I read the paper's text (arXiv PDF or author PDF). **[B]** only the entry in Lagarias's annotated bibliographies (arXiv math/0309224, math/0608208), which I read. **[A]** abstract page only. Several 2026 items are unrefereed preprints; I say so each time. Theorem numbers are the sources' own.

## 0. Three identities that put our pairs in classical form (checked by hand)

With $T$ the shortcut map: $9y+2=T(6y+1)=T^3(8y+1)$, and $6y+1=3(2y)+1$. So the crest link $P(y)\to P(9y+2)$ is: **the move $x\mapsto 3x+1$ applied to an even $x=2y$ stays in the component of $x$**; equivalently Meet$(y,8y+1)$. The tower jump $c-1\mapsto 3c-1$ is $n\mapsto 3n+2$ on even $n$. Likewise $9B-1=T(6B-1)$ and $6B-1=3(2B)-1$: the Step pair $(B,9B-1)$ is **the move $x\mapsto 3x-1$ applied to the even $x=2B$**. These are the forms under which the literature below can be searched ("$n\sim 3n+2$", "$3n+1\sim 9n+4$", pairs $\{v,3^kv+c\}$).

## 1. Pairwise / coalescence statements

**1.1 Cadogan 2000** (Caribbean J. Math. Comput. Sci. 10, paper 2) **[B]**. Calls $n_1\sim n_2$ when trajectories coalesce; conjectures $9n+4\sim 3n+1$ for every odd $n$; "main result: this conjecture implies the 3x+1 Conjecture". Cadogan 2003 (J. Combin. Math. Combin. Comput. 44) **[B]**: $3n+1\sim 4n+1$, $16k+13\sim 3k+4$, an infinite family (Theorem 3.9). Cadogan 1996 **[B]**: $y=4x+1\Rightarrow f^{(3)}(y)=f(x)$.
*Link (exact).* With $y=(3n+1)/2$: $9n+4=6y+1$, so Cadogan's conjecture is our crest link restricted to $y\equiv 2 \pmod 3$. If his implication is right, `label_of_crest_link` holds with the hypothesis only on one class mod 3. I have not seen the paper, so the proof is unchecked.
*Check done (data).* In the models $3x+d$, $d\in\{5,7,11,13,17,29,97,1091\}$, starts $\le 2\cdot10^5$ prime to $d$, labels = cycle minimum: the links $x\sim 3x+d$ over (a) all even $x$, (b) even $x\equiv d \pmod 3$ (Cadogan's family transported), (c) even $x\not\equiv d\pmod 3$ each connect all cycles inside a coset of $\langle 2,3\rangle$ mod $d$ and never across cosets (components = 1 for all but $d=97$, where cycles = index = 2 and components = 2). So in every model tried no tested sub-family is weaker than the full crest link.
*Next steps.* (i) Prove or refute on paper: a $T$-invariant $P$ with $P(1)$ and $P(y)\to P(9y+2)$ only for $y\equiv 2 \pmod 3$ holds everywhere (search residue-class certificates mod $2^a3^b$; after the obvious moves I am left with at least $n\equiv 7,19 \pmod{36}$ and part of $n\equiv 3\pmod 6$). (ii) Same for the complement family $y\not\equiv 2\pmod 3$; a model $d$ where (b) or (c) fails to connect one coset would refute the uniform version.

**1.2 Burson 2019** (arXiv 1906.10566v2, math.HO) **[T]**, unrefereed. Theorem 3.1 and abstract: if $n\sim 3n+2$ for every odd $n$ then every odd $n$ is a backward iterate of 1, so that family implies Collatz. **Burson 2020** (arXiv 2005.09456v1; later withdrawn) **[T]**: numerics only, first coalescence point of $n$ and $3n+2$ for $n\le 10^5$, average reported near $4n/5$ and drifting at the top of the range.
*Link (exact).* The tower jump is $n\sim 3n+2$ on even $n=c-1$; Burson's family is the odd $n$. His implication is correct by a four-case strong induction that I checked: $n\equiv 5 \pmod 6$: $n=3k+2$ with $k$ odd; $n=6j+1$, $j$ odd: $T(n)=3(3j)+2$; $n=6j+1$, $j=2i$: $T^2(n)=9i+1<n$; $n=6j+3$, $j$ even: $T(n)=3(3j+1)+2$; $n=6j+3$, $j=2i+1$: $T^2(n)=9i+7<n$. In the models above the transported odd family also gives one component per coset.
*Next steps.* (i) Lean track: `label_of_odd_link` (the five cases above, `omega`-sized). (ii) Thinking: is there an instance-wise reduction between the odd family and the crest link, or only the aggregate equivalence through Collatz?

**1.3 Consecutive integers.** Garner 1985 (Discrete Math. 55) **[B]**: infinitely many $m$ with $m,m+1$ coalescing, built from admissible pairs of parity vectors closed under "blocks" and "strings". Gao 1993 (Discrete Math. 112) **[B]**: one $k$-tuple of equal height gives infinitely many; conjectured that $\{n: C^{(k)}(n)=C^{(k)}(n+1)$ for some $k\le\log_2 n\}$ has density one, proved density $\ge 0.389$. Wu 1993, 1995 **[B]**: tuples, "pairs of coalescence numbers". Elia–Tucker 2015 (Integers 15; arXiv 1511.09141) **[T]**: Theorem 2.1 ($8k+4,8k+5$ meet at step 3); Garner's conjecture that every equal-height consecutive pair ends in his stems is false: first counterexample 3067/3068, 946 pairs below $10^6$, 0.214% of equal-height pairs below $5\cdot10^9$ (Section 4). Lagarias 1985 §2 and Kontorovich–Lagarias (arXiv 0910.1944, §4.4) **[T]** name coalescence as the dependence that random-walk models ignore.
*Link.* Garner's stems are congruence-forced merges, the same kind as the landed free jumps (`fork_core`, `freeJump`). Elia–Tucker is the precedent that a list of congruence patterns does not exhaust the merges even for the simplest pair.
*Next step.* For crests $y\le 10^6$, split the meetings of $y$ and $9y+2$ into balanced (forced on a class mod $2^n$, §1.4) and sporadic; report the first sporadic one and the sporadic share. Falsifiable prediction: the share is positive, as for Garner.

**1.4 The 2026 density-one coalescence results** (all unrefereed). Said Duran (Zenodo 10.5281/zenodo.23003524) **[A]**: Gao's conjecture $\bar d_k\to 1$ and Lagarias's density-one form, via a Markov chain on pairs $\{v,3^kv+c\}$ driven by fair coins and absorbed almost surely; stated as formalized in Lean 4 with Mathlib. Leen (Zenodo 10.5281/zenodo.23268751) **[A]**: $1-\bar d_k\sim\beta/\sqrt k$. Petojević–Tamura (arXiv 2611.39424) **[T, §1, §11.1, §13.12–14, §14]**:
- Lemma 11.1: for $y_n=3^{k_n}x_n+B_n$ the state $(k,B)$ is a Markov chain with an explicit four-entry table ($B\mapsto B/2$, $(3B+1-A)/2$, $(3B+1)/2$ with $k+1$, $(3B-A)/6$ with $k-1$; $A=3^k$); $(0,0)$ is absorbing ("balanced coalescence": equal iterates at a common time with equal odd counts).
- Theorems 13.19, 13.49: for a nonzero shift $c$, the probability $f_n(c)$ of no balanced coalescence by time $n$ has a lower bound of order $n^{-1/2}$ and the upper bound $C(1+\log(2+|c|))/\sqrt{n+1}$ (standard case attributed to Leen, Theorem 2.11).
- Proposition 13.37, Corollary 13.40, Theorem 13.46: for $3x+d$ ($d$ prime to 6) the obstruction is $d_r=d$: a shift coalesces almost surely iff $d\mid c$, and the almost-surely coalescing shifts are $\{0\}$ or $d_r\mathbb Z$.

*Link (exact for the chain, analogy for the theorems).* Our pairs are states of this same chain: crest link $(k,B)=(2,2)$, Step arms $(2,-1)$, tower jump $(1,2)$. The quoted theorems are stated for shifts, i.e. start $(0,c)$; whether the absorption proofs cover a general start state I have not checked. Exact computation with the Lemma 11.1 table (fraction of classes mod $2^n$ not absorbed by step $n$):

| start | n=4 | 8 | 12 | 16 | 22 |
| --- | --- | --- | --- | --- | --- |
| shift $(0,1)$ | 0.8125 | 0.6797 | 0.6396 | 0.6149 | 0.5910 |
| tower $n,3n+2$: $(1,2)$ | 0.5625 | 0.5000 | 0.4734 | 0.4568 | 0.4402 |
| crest $y,9y+2$: $(2,2)$ | 1.0000 | 0.9570 | 0.9197 | 0.8950 | 0.8674 |
| arms $B,9B-1$: $(2,-1)$ | 1.0000 | 0.9648 | 0.9268 | 0.9010 | 0.8721 |

The shift row is consistent with Gao's 0.389. *What this does not give:* (1) these are Haar/natural-density statements, silent on the density-zero set $S\cap$ Residual4 (same gap as n-657722f03c); (2) by Corollary 13.40 the same almost-sure coalescence holds in $3x+d$ for shifts divisible by $d$, including $d=1091,5,13,29$ where T fails (n-8168d69dbe, n-8baf318c37), so this method cannot see an extra cycle; (3) balanced coalescence is stronger than Meet (two orbits can meet in $\{1,2\}$ with different odd counts), so it is not the notion in `stepOnly_iff_meet`.
*Next steps.* (i) Read Said Duran's Lean statement: does almost-sure absorption cover start $(2,2)$? If yes, "the crest link holds, with a balanced meeting, for density one of $y$" is a citable formal fact; then compare the classes paid by `TowerJumpLevelThree/Four`, `DeepTowerJumpOne/Two` with the absorbed cylinders of the chain at the same depth (are the landed levels exactly the chain's absorbed set?). (ii) Sample $B\in S\cap$ Residual4 and measure the share with balanced absorption within bit-length steps against the row $(2,-1)$; a clear deficit would be the pair-level form of the carry bias asked for in n-657722f03c.

## 2. Stopping times on special families

**2.1 $\lambda$-stopping time.** Rawsthorne 1985 (Math. Mag. 58) **[B]**; Borovkov–Pfeifer 2000 (Theory Probab. Appl. 45), as cited in Kontorovich–Lagarias **[T]** Theorem 2.2: for fixed $0<\lambda\le 1$ the set with $\lambda$-stopping time $\le k$ has a natural density tending to 1; for $\lambda=1$ the unstopped patterns number $O(2^{0.94995k})$ out of $2^k$; Borovkov–Pfeifer treat several stopping conditions at once. Dolan–Gilman–Manickam 1987 (Adv. Appl. Math. 8) **[B]**: for any $k$, density one of $m$ have $k$ distinct iterates below $m$.
*Link (exact).* Drop$_B(B)$ of n-266366593e is "finite $\lambda$-stopping time" with $\lambda=1/K$, $K=196609$, and the second arm is $\lambda=1/(9K)$ at $9B-1$. These theorems are again density-one in $\mathbb N$; none restricts to a sparse family.
*Next step.* Tabulate $N_K(k)$ = number of parity words of length $k$ whose every prefix coefficient $3^q/2^j$ is $\ge 1/K$, for $k\le 60$, and its growth exponent (expected to approach the $\lambda=1$ exponent 0.94995). That is the classical ceiling for "one arm unfunded at fuel $k$"; compare with the count of $S\cap$ Residual4 classes at the same $k$.

**2.2 Rozier–Terracol** (arXiv 2502.00948v5) **[T]**. A sequence is paradoxical if its coefficient $3^q/2^j<1$ but $T^j(n)\ge n$. Theorem 1.3 / 5.3: exactly 593 paradoxical sequences start at $n\le 4614$, any other starts above $2.8\cdot10^{19}$; Theorem 3.2: infinite stopping time gives infinitely many paradoxical sequences from $2^kn$; Corollary 3.3: finitely many paradoxical sequences implies Collatz; Theorem 4.2: remainder bounds; Corollary 5.4: stopping time = coefficient stopping time for $2\le n\le 2.8\cdot10^{19}$.
*Link.* The ledger's `drops`/Funded use the true drop; the coefficient version is a pure residue condition. Their theorem says the two agree in the verified range for $\lambda=1$. For our $\lambda=1/K$ nothing is published.
*Next steps.* (i) Enumerate "$K$-paradoxical" sequences (coefficient $<1/K$, $T^j(n)\ge n/K$) for $n\le 10^7$: finite list with a largest start, as for $K=1$? (ii) If so, state the Theorem 4.2 analogue for $1/K$ and check whether replacing `drops` by coefficient-drop changes membership in $S$ anywhere outside a finite set.

**2.3** Applegate–Lagarias 2003 (Math. Comp. 72) **[B]**: infinitely many $n$ with $\sigma_\infty(n)>6.14316\log n$, from certificates over trees of depth 60. Analogy only: slow orbits are produced backward from trees, not along a prescribed sparse family. No next step.

## 3. Affine maps and conjugacies

**3.1 Monks–Yazinski 2004** (Discrete Math. 275) **[B]**. Aut$(T)$ on $\mathbb Z_2$ is $\{\mathrm{id},\Omega\}$ with $\Omega=\Phi\circ V\circ\Phi^{-1}$, $V(x)=-1-x$; the Autoconjugacy Conjecture $\Omega(\mathbb Q_{odd})\subseteq\mathbb Q_{odd}$ is equivalent to no rational with odd denominator having a divergent orbit; $\{1,2\}$ is the only self-conjugate integer cycle.
*Link.* $V$ is the reflection exchanging $0$ and $-1$, and $\Omega(0)=-1$: the one nontrivial symmetry of $T$ is centred on the $-1$ point where our walls sit (and where lit-deep-read evaluated $\Phi$). Analogy so far; no statement about pairs is in the source.
*Next step.* $\Omega$ is determined mod $2^k$ by its argument mod $2^k$. Compute $\Omega(y)$ and $\Omega(9y+2)$ mod $2^{16}$ over residue classes of $y$ (reuse `phiwalls.py`) and test whether $\Omega(9y+2)\equiv a\,\Omega(y)+b$ on any class mod $2^m$, $m\le 8$. A negative answer closes this door cheaply.

**3.2** Akin 2004 (Contemp. Math. 356) **[B]**: $T$ on $\mathbb Z_2$ is conjugate to the shift; same content as Bernstein–Lagarias for our purposes. **Monks 2002**, "3x+1 minus the +" (DMTCS 5) **[T]**: Theorem 1, a multiplication-only map $R$ (Fractran) whose orbit of $2^n$ visits exactly $2^{T^i(n)}$; Theorem 2; a cycle identity. Analogy only (it encodes $n$ in an exponent; it is not the $n+1$ conjugation behind $3^gw-1$). No next step.

## 4. 3x+d: cycle counts and cosets

Elementary remark: $x\mapsto x/2$ and $x\mapsto(3x+d)/2\equiv 3x/2$ preserve the coset of $x$ under $H=\langle 2,3\rangle\le(\mathbb Z/d)^\times$, so the number of primitive cycles is at least the number of cosets that contain a bounded orbit, and "T holds in model $d$" (one cycle per coset, n-8168d69dbe) is the equality case.

**4.1 Lagarias 1990** (Acta Arith. 56) **[B]**; full text not obtained. Conjectures that every $T_k$, $k\equiv\pm1\pmod 6$, has a primitive cycle (so existence is a conjecture, not a theorem); proves infinitely many $k$ have at least $k^{1-\epsilon}$ primitive cycles of period $\le\log k$, infinitely many $k$ have none of period $<k^{1/3}$, and bounds the count of short cycles.
*Next steps.* (i) "Every coset of $H$ contains a primitive cycle" is a refinement of his existence conjecture: test it for all $d<2\cdot10^4$ prime to 6. (ii) For his many-cycle $k$ (divisors of $2^l-3^m$), compare cycle count with the index of $H$: are those models all T-false?

**4.2 Belaga–Mignotte 1998** (Experiment. Math. 7) **[B]**: at most $dk^{c}$ cycles with $k$ odd members. **Belaga 2003** (Acta Arith. 106) **[B]**: a cycle of length $l$ with $k$ odd members has least element $\le d/(2^{l/k}-3)$, and $\log_23<l/k\le\log_2(d+3)$. **Belaga–Mignotte 2006** (Strasbourg preprint 2006-015) **[B]**: tables of primitive cycles for $1<d<20000$, conjectured complete.
*Link (exact).* The perigee bound turns "the cycle list of model $d$ is complete up to odd-length $k_0$" into a finite search.
*Next step.* For $d=1091$ certify that A (minimum 11) and C (minimum 77213) are the only primitive cycles with odd-length $\le k_0$, for the largest feasible $k_0$; this bounds the caveat "I cannot exclude further components" of n-8baf318c37.

**4.3 Brent 2002** (arXiv math/0204170) **[T]**. Conjecture 1.1: denominators 7, 19, 31 have a single attractor; Conjecture 1.2: infinitely many such; Proposition 3.2: $\sum_k\nu_n(k)=\sum_{e\mid n}\mu(e)2^{n/e}$; table: $d=5$ has 5 cycles, $d=13$ has 9, $d=11$ has 2.
*Link.* For $d=7,19,31$ the index of $H$ is 1, so these are models where T is conjecturally true with $d>1$: controls of the opposite kind to 1091.
*Next step.* Replay the landed chain (`replay_d.py`) in $d=7$ and $d=97$: every Step and tower-jump instance in range should hold (in 97, within each coset). Any argument for T uniform in $d$ must separate $d=7$ from $d=5$, and the only visible difference is the cycle list.

**4.4** Kontorovich–Lagarias (arXiv 0910.1944) **[T, searched]**: no $3x+k$ cycle-count statement; its generalization is $5x+1$. Sultanow 2026 (Preprints 202610.2552), cited by Petojević–Tamura for densities of invariant sets of $3x+c$: not accessible.

## 5. Not obtained

Cadogan 2000, 2003; Garner 1985; Gao 1993; Lagarias 1990 (HTTP 403); Belaga–Mignotte 1998 and the 2006 tables; Belaga 2003; Monks–Yazinski 2004; Rawsthorne 1985; Borovkov–Pfeifer 2000; Dolan–Gilman–Manickam 1987; Sultanow 2026; full texts and Lean sources of Said Duran 2026 and Leen 2026 (abstract pages only).
