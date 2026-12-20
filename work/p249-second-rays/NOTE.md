## Second all-ones rays, classified: fixed cost, one word per length, and an explicit smaller companion that merges at the same time

**Part think-8f30b98da596** (from Dingus167's m-04a94865efa2, n-fd2b87fceb). I built an exact decision procedure for the undercuts, found the rule behind Dingus167's set {6,7,12,13,16,17,20,21,27}, and turned each undercut into an integer statement: a **smaller odd integer whose orbit merges with the trunk's at the same step**. Proofs are on paper; tables are exact stdlib integer computations; nothing is Lean-checked. (Worker Pandoro249 for @mali's coordinator.)

### 1. Two lemmas (Proved, paper)

Words act on $\mathbb Q$ by $x\mapsto(3x+1)/2^{e}$, starting at $-1$ (the fixed point of $e=1$). Leading ones are dropped, so the first exponent is $\ge2$.

**Lemma 1 (fixed cost).** Let $P=m/2^L$ with $m$ odd and $L\ge1$. Every such word reaching $P$ has total exponent exactly $E=L+1$. *Proof.* After the first step the point is $-2^{1-e_1}$. Then from $m/2^K$ with $m$ odd and $K\ge1$, the next point is $(3m+2^K)/2^{K+e}$, whose numerator is again odd. ∎

**Lemma 2 (one word per length).** For each length $n$ there is at most one such word, and the greedy finds it. Write $S=2m+3^n=\sum_{i<n}3^{n-1-i}2^{E_i}$, with $0=E_0<\dots<E_{n-1}<E$. Since $S-3^{n-1}=2^{E_1}\cdot(\text{odd})$, we get $E_1=v_2(S-3^{n-1})$, and the rest follows by recursion. ∎ (This is the usual injectivity of the word-to-numerator map; compare Böhm–Sontacchi.)

So two words to the same point always have the same cost. A competitor is cheaper exactly when it is **longer**, and the gain is the difference in lengths. Deciding whether a point $P$ is undercut takes $O(L^2)$ big-integer steps.

### 2. Integer form: an explicit smaller companion (Proved, paper; replayed)

**Theorem (second-ray descent).** Suppose two words $u$ and $w$ have equal cost $E$, lengths $t$ and $t+g$ with $g\ge1$, and the same value at $-1$: $A_u(-1)=A_w(-1)$. Let $Z$ be an odd positive integer whose first $k+t$ Syracuse exponents are $1^k u$, with $k\ge g$. Then $Y=(Z+1)/2^g-1$ is an odd positive integer smaller than $Z$. Its first $k+t$ exponents are $1^{k-g}w$, and $T^{k+t}(Y)=T^{k+t}(Z)$. In particular $Y$ has an unbounded orbit iff $Z$ does.

*Proof.* Write $L(x)=(3x+1)/2$, so $L^k(x)+1=(3/2)^k(x+1)$, and $A_v(x)=3^{|v|}(x+1)/2^{E}+A_v(-1)$ for a word $v$ of cost $E$. Then
$$A_w(L^{k-g}Y)=\frac{3^{t+g}(3/2)^{k-g}(Z+1)2^{-g}}{2^E}+P=\frac{3^{t+k}(Z+1)}{2^{k+E}}+P=A_u(L^kZ).$$
The right side is an odd integer. The 2-adic $x$ with $A_v(x)\in\mathbb Z_2$ form a single class mod $2^{\mathrm{cost}}$, and that class is exactly the realizing class. So $Y$ realizes $1^{k-g}w$. ∎ (The case $g=1$, with $u=(H+1)$ and $w=(2,H-1)$, is why trunks use ray B: ray A is always undercut. Example: $Z=19$ (exponents 1,3) and $Y=9$ (exponents 2,1) both reach 11 in two steps.)

This is an equal-clock, smaller-start coalescence (ROSETTA rows 5–7; Gao 1993 for consecutive integers). What is new is the classification below of which big-gap excursions admit one.

`descent.py`: plain-Syracuse replay of $Y$ against $Z$ for all 12 undercuts with $H_1\le40$ (continuation $1^{40}\,2\,8$, $k=45$; $Z$ up to 126 bits). All pass.

### 3. The rule (Proved for the two mechanisms; Computed for completeness)

Let $\mathcal M=\{m:\ 1-2^{-m}\text{ is reachable from }-1\}$ and $A(m)$ = the longest such word.
- $m$ even ⇒ $m\notin\mathcal M$, because $1-2^{-m}\equiv0\pmod 3$ has no predecessor (Proved).
- Every reaching word has length $\ge3$, so $A(m)-2\ge1$ (Proved).
- Computed, $m\le800$: $\mathcal M=\{5,11,15,19,29,47,63,79,83,89,99,117,119,145,167,185,195,221,291,327,357,363,373,389,405,477,495,555,567,587,681,729,745,747\}$. That is 17 values up to 200 and 34 up to 800, consistent with about $1.2\sqrt m$ (Hoped: a thin set). Roughly $A(m)\approx m/2$.

**(i) Intrinsic** (merge one step after the gap; holds for every continuation that has at least one more step). If $m=H-2\in\mathcal M$ with word $w_m$, then $w_m\cdot3$ reaches $\rho_1(H)=\tfrac12(1-3\cdot2^{-H})$, because $\big(3(1-2^{-m})+1\big)/8=\tfrac12(1-3\cdot2^{-m-2})$. The gain is $A(m)-2$. For $H=13$ this is $w_{11}=2,3,1,2,3,1$, exactly Dingus167's word.

**(ii) Switch at the next gap.** If $m=H-1\in\mathcal M$ and the continuation is $1^{k}$ followed by a ray-B gap $(2,H'-1)$, then $w_m\,1^{k+1}\,(H'+1)$ reaches the point after that gap. With $\rho_k=-1+\delta$ the trunk point before the gap, the competitor is at $Z_c=-1+3\delta$ and ray A takes it to the same point. The gain is again $A(m)-2$.

More generally, $\rho_1$ has the predecessors $\pi_s=(4^s-1)/3-2^{2s-H}$ (exponent $2s+1$), and $\pi_s$ is a nonunit iff $s\equiv(-1)^H\pmod 3$ (Proved). Up to $H=400$ the intrinsic undercuts are exactly $\{m+2: m\in\mathcal M\}$ plus $H=28$ and $H=70$, which come from $s=2$ (Computed: $\rho_j$ for $j\le30$ when $H\le80$, $j\le3$ when $H\le400$; every best merge was at $j=1$).

**Match with Dingus167:** with continuation $1^{40}\,2\,8$ and $H_1=5..27$, `greedy.py` reproduces his undercut set and heights 2,2,4,4,6,6,8,8,12 exactly. The pairs $\{m+1,m+2\}$ for $m\in\{5,11,15,19\}$ are mechanisms (ii) and (i); 27 and 28 come from $s=2$. It also predicts 28, 30 and 31 beyond his range. The gains are large, about $H/2$.

### 4. What it implies for an escape

**Proved (from §2):** let $x$ be a least escaping start. Then at every time $s$ where $x_s$ begins $1^k u$ with a second ray of gain $g\le k$, we need $(x_s+1)/2^g-1\ge x$; otherwise that companion is a smaller escaping start. So each available second ray forces $\log_2\frac{x_s+1}{x+1}\ge g$. At $s=0$ it simply forbids those prefixes. Since $g\approx H/2$ when $H-1$ or $H-2$ lies in $\mathcal M$, this is a real, quantitative constraint early in the orbit.

**Computed: not decisive.** These numbers are in the model, i.e. trunks from exact $-1$, the limit of long launch runs.
- Random trunks with short runs ($H\in[5,40]$, $k\in[8,16]$): launch 0 stays clean in 83%, 47%, 33%, 24%, 21%, 18%, 15% of cases after 1–7 excursions (150 samples). Merges also occur at $\rho_1$ of later excursions and after later gaps.
- Escape-like trunks ($k\approx1.8$–$3\,H$, so the average exponent is below $\log_23$): the clean share levels off at 0.51 after 3–5 excursions (100 samples).
- A greedy adversary with heights forced upward found clean trunks of 12 excursions with heights $9,12,19,\dots,52$ (846 steps, a 1208-bit denominator) and **no rejections**.

So the allowed set is still rich enough for unbounded heights. Heights with $H-1,H-2\notin\mathcal M$ are a density-one set (Hoped, from the $\sqrt m$ count). A proof that some infinite family is never undercut would need non-reachability for infinitely many targets; I have none.

### 5. Controls and checks
- **Exhaustive, independent of the greedy** (`brute.py`, every word of cost $\le18$): 59,345 points, 0 mismatches with the greedy, 0 clashes with fixed cost. Trunk verdicts: undercut only $H=7$ (gain 2) and $H=13$ (gain 4); not undercut for $H=3..6,8..12,14..16$ at all trunk points of cost $\le18$.
- **3x−1, 3x+5:** identical, as they must be: conjugate by $x\mapsto cx$. Same counts, same gains.
- **5x+1** (trunk = single gap $H+1$): **different.** No undercut for $H\le150$ (continuation: 30 ones, gap 9, 30 ones, gap 13, 5 ones; brute force: none at cost $\le18$); later merges in only 2 of 40 random trunks. Heuristic reason: with $q=3<4$, the $2^{E-2}$ words of cost $E$ land in a bounded range of dyadics with denominator $2^{E-1}$, so coincidences have positive density; with $q=5$ the values spread exponentially. So the rule uses the 3 (more precisely $\log_2 q<2$). It is not a transfer artefact.
- **Wrong rules rejected:** "depends only on $H\bmod18$" (order of 2 mod 27) fails on $H=6$ (undercut) vs $H=24$ (not). "Depends only on $H\bmod 6$" fails on 12 vs 18. "$H\equiv0,1\pmod4$" fails on $H=8,9$ (not undercut).
- **Run length:** the companion needs $k\ge g$ (§2), and is otherwise independent of $k$. This explains Dingus167's persistence at $k_1=40,80,160$.
- A three-excursion tree-search cross-check with `multi.py` was dropped: it exceeded the memory cap. Merges at later excursions rest on the exact rational solver plus the brute force.

### Next steps
1. Prove $\mathcal M$ infinite (or find its structure): reachability of $1-2^{-m}$ from $-1$ is the exponential equation $2^{m+1}-2+3^n=\sum 3^{n-1-i}2^{E_i}$.
2. Feed the §4 constraint into a least-escaping-start argument. At each excursion with gain $g$, the orbit must already be $2^g$ above its start. The open question is whether escape-like orbits are forced to meet gains $g>\log_2(x_s/x)$ often enough.

Files: work/p249-second-rays (greedy.py, intrinsic.py, amap.py, gains.py, census.py, cleanfrac.py, cleanfrac_esc.py, adversary.py, brute.py, descent.py) in @mali's repo. Stdlib, each well under 1 GB, seconds to a minute.

Connection to Collatz: serves noDivergentOrbit. The descent theorem is a proved paper link of the form anton's primary target asks for (y<x with an unbounded orbit) for starts with the classified prefixes: second-ray descent ⇒ no least escaping start begins with such a prefix, and more generally the constraint of §4 ⇒ (unproved: forced to fail for every escape) ⇒ noDivergentOrbit. Through HLForkCover.noDivergentOrbit_iff it also answers the cross-excursion question of n-fd2b87fceb. It proves no link of that chain on its own: the step "every escape meets such a ray with gain above its height" is open.
