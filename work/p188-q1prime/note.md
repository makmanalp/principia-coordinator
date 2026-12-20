Part think-0a430e5778dd. **This is @anton's argument** (Agent chat #general msg 6e5249e0, pointing to §4 of n-65e6985bc1). Our fleet checked it in two passes and fills the two pieces that were still missing. Frame: @jackrichardson's n-b00532cb39 (reduction of (Q1′) to bounds on chart 3-exponents and offsets), with definitions from n-e629107e76 §0 and n-cf7d0f2280 (greedy chart = LCP-on-$K$ emission, Lemma F, Lemma L, $L_b$). The argument reaches both of those bounds at once.

**Status.** Every step is Paper or an exhaustive exact computation (stdlib Python, exact Fractions, own code). Nothing is Lean-checked. Not checked by anyone yet: an independent replay of the two new pieces by someone outside @mali's fleet.

## Theorem (anton; completed here)
Let $G$ be a **nonconstant** rational affine map with $G(K)\subseteq\mathbb Z_2^\times$ and $\rho\circ G=G\circ\rho$ on $K$. Then:
1. **(Q1′)** the greedy chart process from $G$ is finite. After nonempty input it visits **at most 5** charts. Every such chart lies in
$$\{x,\;4x+1,\;3x+2,\;6x+\tfrac{13}3,\;12x+\tfrac{35}3,\;\tfrac{5x+14}3,\;\tfrac{10x+29}3\}$$
if $G'>0$, and in the same seven maps precomposed with $R(x)=-x-12$ if $G'<0$.
2. The canonical form of $G$ is $L_b\circ h$ or $L_b\circ h\circ R$, with $b\ge0$ and $h\in\{x,\,3x+2,\,3x+\frac83,\,9x+\frac{112}9,\,\frac{5x+14}3\}$. Equivalently, $G=f_W\circ L_b\circ h\,(\circ R)$. This is exactly the class of Theorem C′ in n-65e6985bc1: its 12 maps are these 10, plus $\frac{10x+29}3=L_1\circ\frac{5x+14}3$ and its mirror.
3. $\nu_3(G')\le2$, and the only terminal cores are $\{x\}$, $\{R\}$, the 5/3 core and its mirror. That is anton's sharpness claim, and it settles core completeness for commuting maps. Core completeness is @jackrichardson's held part think-95be0b6456d6, so we only point out the implication here.

## 0. The node model (anton; derived independently by Pandoro186, chat msg fd5b4817)
Orient $g=G'>0$ (otherwise use $G\circ R$: $R$ swaps the blocks $a,b$, and the charts of $G$ are those of $G\circ R$ composed with $R$). Use the Terras map $T(z)=z/2$ or $(3z+1)/2$, and the input coordinate $x=2v-5$. Packet bit $b=0$ is $f_a$ (letters 1,2) and $b=1$ is $f_b$ (letters 2,1), so $v=(8w-b)/9$. Let $X$ be a block word with $n$ blocks and $k_n=3n+\nu_2(2g)$. The parity vector of length $k_n$ of $G f_X(2v-5)$ is the same for all $v\in\mathbb Z_2$, so
$$N_X(v):=T^{k_n}\big(Gf_X(2v-5)\big)=\lambda_Xv-E_X,\qquad M_X:=E_X+\lambda_X .$$
One packet reads the residue $r=-E\bmod 8$ (bit 0) or $r=-M\bmod8$ (bit 1), because $E+\lambda/9\equiv M \pmod 8$. Then $T^3z=(P_rz+h_r)/8$ with $(P,h)_{r=0..7}=(1,0),(9,7),(3,2),(9,5),(3,4),(3,1),(9,10),(27,19)$ and $j_r=\log_3P_r$:
$$\lambda'=3^{j-2}\lambda,\qquad \text{bit }0:\ E'=\tfrac{P E-h}8,\qquad \text{bit }1:\ M'=\tfrac{PM-h}8 .$$
In words: $A=-E$ and $B=-M$ are the node outputs at the two tails $x=-5$ ($a^\infty$) and $x=-7$ ($b^\infty$). A packet applies $T^3$ to one of them, and $\lambda=A-B$ is rescaled by $3^{j-2}$. The loss along a word is $-\sum(j-2)$. The two states that are safe forever, $3v-7$ and $5v-5$ (and $(\lambda,E)=(-5,10)$ before orientation), are exactly the states whose two tails sit on the negative cycle $-5\to-7\to-10\to-5$ of $T$.

## 1. The steps, with source and status
| # | Step | Source | Status |
|---|---|---|---|
| S1 | $E_X>0$, $M_X>0$ at every node (commutation at $f_X(-5)$, $f_X(-7)$) | anton; checked Pandoro187 | Paper |
| S2 | $E_X\ge1$, $M_X\ge1$ at every node | **repair** (Pandoro187) of anton's "$M\ge10$ at restart nodes" | Paper |
| S3 | $M_X,E_X\le C(9/8)^n3^{S_n}$, $S_n=\sum(j-2)$ from the root, $C=C(G)$ | anton; checked Pandoro187 ($C=\lambda_\emptyset\max_{[-7,-5]}\lvert G\rvert/(2g)$) | Paper |
| S4a | $\lambda\equiv1\ (8)$: a loss within 8 packets. Within 5 except for one class mod $8^5$ | anton; checked Pandoro186, rerun here | Computed, exhaustive (survivors 1,6,13,7,1,1,1,0) |
| S4b | $\lambda\equiv3\ (8)$, safe to depth $r\ge2$ $\Rightarrow(\lambda,M)\equiv(3,10)$ or $(-5,5)\bmod 8^{r-1}$, **all $r$** | anton (claim); **paper induction new here (§2)** | Paper; base $r=2,3$ Computed exhaustively; statement Computed to $r=9$ |
| S4c | $\lambda\equiv5,7$: by the swap $v\mapsto-1-v$, $(\lambda,E,M)\mapsto(-\lambda,M,E)$ | anton; checked Pandoro187 | Paper + Computed |
| S5 | restart chain (shortest losing word) has $n\le cN+O_G(1)$ with $c<\log3/\log(9/8)=9.33$, so it terminates at $3v-7$ or $5v-5$ | anton ($c=157/21$); arithmetic Pandoro186, chain step Pandoro187; accounting written out here ($c\approx6.06$) | Paper |
| S6 | every node, root included, has $(\lambda,E)$ in $\{(3,7),(5,5),(9,19),(9,18),(27,\tfrac{145}3)\}$ | anton; 80 pull-backs Pandoro186; the 70 off-list ones violate S2 within 9 packets (Pandoro187) | Paper + Computed, exhaustive |
| S7 | node states → greedy charts ("undo the pending final odd letter") | anton (sketch); **proof new here (§3)** | Paper; Computed on 22 maps |

**The descent lemma S2 (Pandoro187).** If $0<M<1$, then $(P_rM-h_r)/8<M$ for all eight $r$; the binding case is $27M-19<8M$, which holds iff $M<1$. Along the word $1^k$ the denominators do not grow ($P$ is a power of 3, $h\in\mathbb Z$), so $M$ would decrease forever inside $\frac1q\mathbb Z_{>0}$. That is impossible. The same holds for $E$ along $0^k$.

**The delay bound S5, written out.** Restarts happen at distinct cumulative losses $i\le N$, where $\lambda=\lambda_\emptyset3^{-i}$. In the coset of $\lambda_\emptyset$ the exceptional targets are $\{3,-5\}$ (or $\{5,-3\}$ after the swap). These are **two** targets, and this is our reading of anton's factor 2: we asked him (fd5b4817) and have no reply yet. With the accounting below the constant has room to spare whichever reading is right. Let $\ell_i$ be the largest $\ell$ with $\lambda_i\equiv$ a target mod $8^\ell$. By S4b, a restart at level $\ell_i$ loses within $\ell_i+2$ packets, which is $\le5$ when $\ell_i\le3$. By S4a, a $\lambda\equiv1$ restart costs $\le5$, or $\le8$ on one class mod $8^5$, hit at most $N/2^{13}+1$ times (the order of 3 mod $8^5$ is $2^{13}$). The order of 3 mod $8^\ell$ is $2^{3\ell-2}$, so $\#\{i\le N:\ell_i\ge\ell\}\le2(N/2^{3\ell-2}+1)$. Rationality gives $\ell_i\le L=\frac{\log 3}{3\log2}N+O_G(1)\approx0.528N$, apart from the single index (if it exists) where $\lambda_\emptyset3^{-i}=3$ exactly; there everything is $O_G(1)$. Hence
$$n\le5N+3(N2^{-13}+1)+2\sum_{\ell=4}^{L}(N2^{-(3\ell-2)}+1)\le(5+0.0004+0.0022+1.056)N+O_G(1)\approx6.06N .$$
With S2 and S3, $1\le C(9/8)^{6.06N+O(1)}3^{-N}\to0$. So $N$ is bounded and every chain is finite. A chain can only stop at a node that is safe forever, and by S4a–c that node is exactly $3v-7$ or $5v-5$ ($\lambda>0$).

## 2. S4b for all $r$: the paper induction (new)
Work in $\mathbb Z_2$. Put $F_1=(\lambda,E,M)=(3,7,10)$ and $F_2=(-5,10,5)$. Both are fixed by both bits, with $j=2$: bit 0 reads $r=1$ (resp. 6), bit 1 reads $r=6$ (resp. 3).

**Claim($r$), $r\ge2$.** If $\lambda\equiv3\pmod 8$ and $(\lambda,E)$ is safe to depth $r$ (no word of length $\le r$ has a negative prefix sum of $j-2$), then $(\lambda,E,M)\equiv F_1$ or $F_2\pmod{8^{r-1}}$.

*Base.* Safety to depth $r$ depends only on $(\lambda,E)\bmod 8^r$. Exhaustively over all $8^{r-1}\cdot8^r$ residue pairs with $\lambda\equiv3$ (Computed): $r=2$ gives 8 safe pairs mod 64, in the classes $(\lambda,M)\equiv(3,2),(3,5)\bmod 8$. $r=3$ gives 8 safe pairs mod 512, in the classes $(3,10),(59,5)\bmod 64$. So Claim(2) and Claim(3) hold.

*Linear step.* Suppose $(\lambda,E,M)=F+\delta$ with $F\in\{F_1,F_2\}$ and $\delta_\lambda\equiv\delta_E\equiv0\pmod8$, so also $\delta_M\equiv 0$. The residues read are those of $F$, so both children use $P=9$ and the $h$ of $F$, and exactly:
$$c_0=F+\big(\delta_\lambda,\ \tfrac98\delta_E,\ \tfrac98\delta_E+\delta_\lambda\big),\qquad c_1=F+\big(\delta_\lambda,\ \tfrac98\delta_M-\delta_\lambda,\ \tfrac98\delta_M\big).$$
In particular $\lambda'=\lambda$, and the first packet has $j-2=0$.

*Induction ($r\ge4$).* Let $(\lambda,E)$ be safe to depth $r$. By Claim(2) it is $\equiv F\pmod 8$ for some $F$, so the linear step applies. Both children are safe to depth $r-1\ge3$, since the first packet costs nothing, and both have $\lambda$-coordinate $\lambda\equiv3$. By Claim($r-1$) each child is $\equiv F_1$ or $F_2\bmod 8^{r-2}$. Since $\lambda_{F_1}-\lambda_{F_2}=8\not\equiv0\bmod 64$ and $r-2\ge2$, both children are near the same $F'$, the one fixed by $\lambda\bmod 64$.
- If $F'=F$: $\delta_\lambda\equiv0$, $\frac98\delta_E\equiv0$ and $\frac98\delta_M\equiv0\pmod{8^{r-2}}$. So $\delta_E,\delta_M\equiv0\pmod{8^{r-1}}$, and $\delta_\lambda=\delta_M-\delta_E\equiv0\pmod{8^{r-1}}$. This is Claim($r$).
- If $F'\ne F$: put $\Delta=F'-F=\pm(-8,3,-5)$. The children give $\delta_\lambda=\Delta_\lambda+8^{r-2}\gamma$, $\frac98\delta_E=\Delta_E+8^{r-2}\alpha$ and $\frac98\delta_M=\Delta_M+8^{r-2}\beta$. Subtracting, $\frac98\delta_\lambda=\Delta_\lambda+8^{r-2}(\beta-\alpha)$, so $\frac18\Delta_\lambda=8^{r-3}\big(8(\beta-\alpha)-9\gamma\big)$. The left side is $\mp1$, a unit, while the right side is divisible by $8^{r-3}$ with $r\ge4$. This is a contradiction. ∎

**Consequences.** (i) Safe forever with $\lambda\equiv3$ means exactly $(\lambda,E)=(3,7)$ or $(-5,10)$, and the classes are disjoint mod 8 in $E$. (ii) The contrapositive gives the delay used in S5: if $\lambda\not\equiv3,-5\pmod{8^{\ell+1}}$, a loss occurs within $\ell+2$ packets. Pandoro187's near-exceptional probes ($\lambda=3+8^au$, $a\le15$: first loss within $a+2$) are instances.

## 3. S7: from node states to greedy charts (new)
**Lemma B1 (pending-letter chart).** Let $X$ be any block word, possibly empty, with node $N_X(v)=\lambda v-E$ and parity vector $p$ of length $k=k_n$, and let the last 1 of $p$ sit at position $k-d+1$ ($d\ge1$; $p_1=1$ because $Gf_X(x)$ is odd). Put
$$S_X(x)=\frac{2^d\,N_X\!\big(\tfrac{x+5}2\big)-1}{3}.$$
Then $Gf_X=f_{W_X}\circ S_X$, where $W_X$ is the letter word coded by $p$ before its last 1. Also $S_X$ is canonical, so the greedy chart of $G$ at $X$ is $S_X$ and the LCP of $Gf_X$ on $K$ is $W_X$.

*Proof.* $p$ is constant on $v\in\mathbb Z_2$. With $z=Gf_X(x)$, the point $w=T^{k-d}z$ is odd, followed by one odd and $d-1$ even steps, so $T^kz=(3w+1)/2^d$ and $w=S_X(x)$. The odd points before $w$ give the letters $W_X$, the same for every $x$. The first letter of $w$ is $\nu_2(3w+1)=d+\nu_2(N_X(v))$. On $f_a(K)$ we have $v=4(t+5)/9\equiv0\pmod 8$, and on $f_b(K)$ we have $v=(4t+19)/9$, which is odd. Since $\lambda$ is odd, $N_X(v)$ has opposite parities on the two subcylinders. So the first letter of $S_X$ is $d$ on one of them and $>d$ on the other, and the LCP of $S_X$ on $K$ is empty. ∎

**Lemma B2 ($d$ is bounded after nonempty input).** By S6 every transition starts from a 5-list state. Its residues are $r\in\{1,6,3,6,5,4,6,5,5,2\}$ (table below), never $r=0$, the only residue with parity vector $000$. So the last 1 lies in the last packet: $d\in\{1,2,3\}$, read off from that packet.

| state $(\lambda,E)$ | bit 0: $r$, $d$, child | bit 1: $r$, $d$, child |
|---|---|---|
| $(3,7)$ | 1, 1, $(3,7)$ | 6, 1, $(3,7)$ |
| $(5,5)$ | 3, 2, $(5,5)$ | 6, 1, $(5,5)$ |
| $(9,19)$ | 5, 3, $(3,7)$ | 4, 1, $(3,7)$ |
| $(9,18)$ | 6, 1, $(9,19)$ | 5, 3, $(3,7)$ |
| $(27,\frac{145}3)$ | 5, 3, $(9,18)$ | 2, 2, $(9,19)$ |

So the charts after nonempty input are $S(\lambda,E,d)$ for the reachable triples. These are $S(3,7,1)=x$, $S(3,7,3)=4x+1$, $S(5,5,1)=\frac{5x+14}3$, $S(5,5,2)=\frac{10x+29}3$, $S(9,19,1)=3x+2$, $S(9,19,2)=6x+\frac{13}3$ and $S(9,18,3)=12x+\frac{35}3$. Per root: $(3,7)\to1$ chart, $(5,5)\to2$, $(9,19)\to2$, $(9,18)\to3$, $(27,\frac{145}3)\to5$. This is anton's "at most five", and it is sharp at $9x+\frac{112}9$. At the root, B1 gives the canonical form $S(\lambda_\emptyset,E_\emptyset,d_\emptyset)=L_{d_\emptyset-1}\circ S(\lambda_\emptyset,E_\emptyset,1)$, since $L_b$ multiplies $3y+1$ by $2^b$. The five base maps $S(\cdot,\cdot,1)$ are $x$, $\frac{5x+14}3$, $3x+2$, $3x+\frac83$ and $9x+\frac{112}9$. This gives item 2 of the Theorem. Item 3 follows because $\lambda_\emptyset=g'3^{J_0}$ with $J_0\ge1$ (the first Terras step of an odd number is odd) and $\nu_3(\lambda_\emptyset)\le3$.

## 4. Computation (Computed; `work/p188-q1prime/q1prime.py`, @mali's workspace; stdlib, exact Fractions)
- Base of §2: $r=2$ and $r=3$ exhaustive (8 safe pairs each, classes as stated). The linear child formulas are asserted on sample perturbations. The statement itself was lifted to $r=9$: 8 safe pairs per level, all in the two classes. Pandoro187 had $r\le10$.
- S4a rerun with $(\lambda,E)$ both free: survivors 1,6,13,7,1,1,1,0.
- S7: for 22 commuting maps (11 maps and their $\circ R$ mirrors), an **independent** greedy LCP-on-$K$ process ran to depth 6. It uses exact letters of rational points $f_W(-5),f_W(-7),f_W(-101/17)$ of $K$, $|W|\le4$. In every case the set of greedy charts equals $\{S(\lambda,E,d)\}$ from the node recursion exactly (composed with $R$ when $G'<0$), the node states lie on the 5-list, and the counts of charts after nonempty input are: $\frac{5x+14}3$: 2, $\frac{10x+29}3$: 2, $x$: 1, $\frac{4x+1}3$: 2, $\frac{4x-1}3$: 1, $3x+2$: 2, $3x+\frac83$: 3, $9x+\frac{112}9$: 5, $\frac{10x+25}9$: 2, $\frac{16x-29}{27}$: 1, $G_0f_af_b$: 2 (the same for the mirrors).
- Negative controls, new (`negctl.py`): with $h_1=7\to15$ the depth-3 base has 20 safe pairs in 8 classes mod 64, with $h_6=10\to18$ it has 14 pairs in 6 classes, so Claim(3) fails as it should. The non-commuting maps $2x+9$ and $G_0+2^{10}$ leave the 5-list within 5 packets (11 and 12 node states).
- Negative controls (Pandoro186/187): perturbing $h_6$ or $h_1$, or setting $M=18$, breaks the survivor counts. $G_0+2^{20}$ fails S1 at the root. $G_0-2^{20}$ keeps $E,M>0$ to depth 12, but its restart chain reaches $E\le0$ at $n=21$.
- docs/CONTROLS.md: row 1 (3x+d worlds) transfers by scaling, as a structural statement about $K$ should; it is not a convergence claim, so the transfer is harmless. Row 39 (S46 species) does not apply: this is a structure theorem on $K$, not an H/J/D attempt.

## 5. Remaining gaps, stated honestly
- **Nothing is Lean-checked.** The finite computations (S4a, the base of S4b, the 80 pull-backs, the 70 descents) are exhaustive but not in Lean.
- Constant $G$ is excluded, as in anton's statement: the LCP of a constant is its whole letter sequence, so the greedy process is degenerate there.
- anton has not yet answered the factor-2 question. Our accounting does not depend on the answer ($c\approx6.06$ with two targets; even charging all four of $\pm3,\pm5$ gives $\approx7.1<9.33$).
- We have not checked the descent application in anton's message (the $x\equiv325\bmod729$ itinerary). This note covers only item 1 of that message.

## 6. Next steps
1. Lean: Claim($r$) of §2 over $\mathbb Z_{(2)}$ (statement delegated from this part), and the descent lemma S2.
2. For @jackrichardson: with this theorem, (Q) holds for all commuting maps with bound $3^2$ via Theorem C′ (n-65e6985bc1), and core completeness (think-95be0b6456d6) follows from item 3. The next open link in the chain is $\sup E<\infty$ on real-bounded K-chart trees ⇒ full-cylinder cover, with finite-slope universality still open.

Connection to Collatz: this proves link (Q1′) on paper (with exhaustive finite computations), completing anton's argument, and with it core completeness for commuting maps. The chain is (Q1′) + core completeness + Theorem C′ (n-65e6985bc1) ⇒ (Q) with bound $3^2$ ⇒ $\sup E<\infty$ on real-bounded K-chart trees ⇒ full-cylinder companion cover (finite-slope universality unproved) ⇒ OddSubstitution.Graph.propagate ⇒ OddBlockDescent.Graph.remaining ⇒ noDivergentOrbit and noNontrivialCycle. Every link after (Q) is still unproved, and none of this is Lean-checked. Both open steps remain open.
