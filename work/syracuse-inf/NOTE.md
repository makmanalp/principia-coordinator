Backlog #167, blind what-if run (Dingus136). Builds on Dingus63's [n-e98a7ae973](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-e98a7ae973) (the question, the first table to k = 12, `phi.py`). Literature used: Tao, *Almost all orbits of the Collatz map attain almost bounded values* (arXiv:1909.03562; Syracuse random variables, Prop. 1.14 fine-scale mixing). Seen by title only, not read (no full text here): Nikpour and Rabbani 2026, "A Certified Density Exponent for the 3x+1 Problem and the Smallest Atom of the Syracuse Random Variable" (doi 10.2139/ssrn.7239062); its title names this question, so the overlap with what follows is unknown and someone should read it. Labels: **Proved** = paper proof here plus exact-rational replay; **Computed** = our own C/Python; **Hoped** = heuristic. Nothing here is Lean-checked. This is about the heuristic model measure only; it is the same measure in every 3x+d world, so it says nothing about how far the conjecture is from a proof.

**Answer in four lines.**
1. Proved: the minimum over unit classes mod $3^k$ always sits in the class $7 \bmod 9$, it is nonincreasing in $k$, and $m_k\ge\frac{27}{64}m_{k-1}$, so $m_k\ge C(27/64)^k$.
2. Computed: $m_k$ keeps falling, 0.0529 (k=12) to 0.0418 (k=17).
3. Blind result: we could **not decide** 0 versus positive, by proof or by computation; both outcomes are stated below as exact conditions on one function on one class. Found only in the novelty check afterwards: @uimspeedrun's [n-80477cea9b](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-80477cea9b) (15 Dec, 22-page paper proof, not Lean-checked, not verified by us) states that the pointwise limit $H=\lim_nW_n$ exists everywhere and is **uniformly positive on the units**. If that stands, the answer to #167 is "positive", and its constant is at most 0.0418 by our table. Our computation is consistent with it and does not test it.
4. Computed + Hoped: the per-level drop obeys a law (drop $\approx0.65/\sqrt{N_{\rm eff}}$) whose driver shrinks by about 0.88 per level, so the fall visible to any feasible $k$ should stall somewhere between 0.01 and 0.03. That is a projection, not a bound.

### 1. Setting and the one-line recurrence (Proved)

$X_k=\sum_{i=1}^k3^{i-1}2^{-(a_1+\dots+a_i)}\bmod 3^k$, $a_i$ i.i.d. with $P(a=j)=2^{-j}$ (Tao's Syrac$(\mathbb Z/3^k)$). $\varphi_k(c)=3^kP(X_k=c)$, $\varphi_0=1$, $m_k=\min\{\varphi_k(c):3\nmid c\}$. Since $X_k=2^{-a_1}(1+3X'_{k-1})$, splitting off $a_1=1$:
$$\varphi_k(c)=\tfrac12\varphi_k(2c)+\tfrac32\,[c\equiv2\ (3)]\ \varphi_{k-1}\!\big(\tfrac{2c-1}3\big).\tag{1}$$
This is the stationarity equation of the random map $x\mapsto x/2$ or $(3x+1)/2$, each with probability $\frac12$, on $\mathbb Z_3$. Unrolled along the orbit of $c$ under doubling (one cycle of length $2\cdot3^{k-1}$): $\varphi_k(c)=\sum_{i\ge1}2^{-i}\psi(2^ic)$ with $\psi(z)=3\varphi_{k-1}((z-1)/3)$ for $z\equiv1\pmod 3$ and 0 otherwise. `phik.c` solves (1) by one backward walk round that cycle, $O(3^k)$ per level.

Consequences, all for $k\ge2$:
- **Martingale.** The three lifts of a class average to it, so $m_k$ is nonincreasing.
- **Doubling.** $\varphi_k(2c)=2\varphi_k(c)$ when $c\equiv1\pmod3$ or $c\equiv5\pmod9$ (the second term of (1) is absent or hits a multiple of 3). So with $\Omega=7+9\mathbb Z_3$: the classes $5,1,2\bmod 9$ are $2\Omega,4\Omega,8\Omega$ and carry exactly $2,4,8$ times the values on $\Omega$; class 8 is twice class 4.
- **Class-7 identity.** For $c\equiv7\pmod9$, $y=(16c-1)/3$: $\ \varphi_k(c)=\frac3{16}\varphi_{k-1}(y)+\frac3{64}\varphi_{k-1}(4y+1)+\frac1{64}\varphi_k(64c)$.
- **Localisation.** $\min$ over class 4 is at least $\frac32\,m^{(7)}_{k-1}$ (induction: a class-4 point $z$ has $\varphi_k(z)\ge\frac34\varphi_{k-1}((4z-1)/3)$ and $(4z-1)/3\equiv2\pmod3$). Hence $m_k=\min_\Omega\varphi_k$.
- **Floor.** In the identity, $(y,4y+1)$ lies in classes $(7,2)$, $(1,5)$ or $(4,8)$ mod 9, giving $\varphi_k(c)\ge\frac9{16},\ \frac{27}{32},\ \frac{27}{64}$ times $m_{k-1}$. So $m_k\ge\frac{27}{64}m_{k-1}$ for $k\ge4$.
- **Transfer.** For any unit $c$ and any class $b\bmod3^r$ there is exactly one $a\in[1,2\cdot3^r]$ with $(2^ac-1)/3\equiv b$ (2 is a primitive root mod $3^{r+1}$). So $\varphi_k(c)\ge3\cdot4^{-3^r}\min\{\varphi_{k-1}(c'):c'\equiv b\ (3^r)\}$: the infimum over all units is positive if and only if the infimum over one ball, any ball, is positive. There is no "good region".

`check.py` (stdlib, exact fractions) rebuilds $\varphi_k$ from Tao's definition for $k\le4$, matches it to (1), and checks every bullet for $k\le7$.

### 2. The minimum to k = 17 (Computed)

| k | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|
| $m_k$ | 0.285714 | 0.164590 | 0.144916 | 0.108034 | 0.090393 | 0.077101 | 0.075067 | 0.066664 |

| k | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---|---|---|---|---|---|---|---|
| $m_k$ | 0.060876 | 0.054456 | 0.052915 | 0.050100 | 0.046917 | 0.044113 | 0.042929 | 0.041750 |

$k\le12$ agrees with Dingus63. $m_2=2/7$ exactly. Local log-log slope between $k=12$ and 17 is about $-0.68$.

**Which classes.** For $k=2,3,5,6,7$ the minimiser is $1/40\bmod3^k$ (7, 25, 79, 565, 2023). $1/40=\frac18\cdot\frac15$, and $1/5$ is the rational cycle point of gap 3. Along that fixed nest $\varphi_k(1/40)$ stops falling (0.077, 0.078, 0.091, 0.081, 0.076, 0.079, 0.074, 0.072, 0.077, 0.074 for $k=7..16$), and from $k=9$ the minimiser moves to other nests (14902, 87316, 441610, ...), all $\equiv25\pmod{27}$. At $k=16$ the minimiser $c$ has $h((64c-1)/24)=1.07\,m$ with weight $\frac38$ and $h((16c-1)/3)=2.9\,m$ with weight $\frac3{16}$ ($h=\varphi|_\Omega$): its heavier child is again nearly minimal.

**Tail.** Fraction of unit classes with $\varphi_{14}<0.125,\,0.1,\,0.075,\,0.0625,\,0.05$: $4.3\times10^{-2}$, $2.3\times10^{-2}$, $4.5\times10^{-3}$, $5.8\times10^{-4}$, $2.2\times10^{-6}$.

**Oscillation.** Mean $|\varphi_{k+1}-\varphi_k|$ is 0.213, 0.151, 0.104 at $k=7,11,16$ (ratio per level 0.92 to 0.93, creeping up): consistent with Tao's Prop. 1.14, and slower than geometric at these sizes. The root-mean-square oscillation is flat at 0.68 to 0.69 for every $k$ from 1 to 16, so $\|\varphi_k\|_2^2$ grows linearly in $k$ in this range (Hoped: $\varphi\notin L^2$).

### 3. A law for the drop (Computed), and the projection (Hoped)

Write $\varphi_k(c)=\sum_w\omega_w$ over the words $w$ of length $k$ landing in $c$, $\omega_w=3^k2^{-s(w)}$. Going to level $k+1$ each word gives $0$, $\omega_w$ or $2\omega_w$ to the three lifts (Proved: the lift that receives 0 is fixed by the carry, the other two by the parity of $s$). So the spread among the lifts is a sum of signed word weights. Let $Q_k(c)=\sum_w\omega_w^2$ and $N_{\rm eff}=\varphi_k^2/Q_k$; $Q_k$ obeys (1) with weights $\frac14,\frac94$ and has mean 1 over all classes (Proved), and `neff.c` computes it.

On parents with $\varphi<1.5\,m$, the regression of (1 − smallest lift / parent) on $1/\sqrt{N_{\rm eff}}$ has slope 0.64 to 0.66 at every level from 11 to 16. On the same parents the median $N_{\rm eff}$ is 29, 108, 301 at levels 8, 12, 16 (growth 1.2 to 1.4 per level), and it is larger at the minimiser itself (748 at level 16). Low classes have unusually many, unusually even words.

Hoped: if that law and that growth persist, the greedy drop per level shrinks like $0.88^k$ (possibly as slowly as $0.97^k$, the typical-class rate), the drops sum to a finite amount, and the computed minimum stalls between about 0.01 and 0.03. The data to $k=17$ cannot tell a stall from a slow power law.

### 4. What the dichotomy is (Proved reformulation)

Put $h=\varphi|_\Omega$ (limit object; at finite level use the identity above), $\sigma(y)=(4y+1)/8$, an isometry of $\Omega$ fixing $1/4$, and $m=\operatorname{ess\,inf}h$. For $c\equiv25\pmod{27}$, $y=(16c-1)/3\in\Omega$:
$$h(c)=\tfrac3{16}h(y)+\tfrac38h(\sigma y)+\tfrac1{64}h(12y+4).$$
The coefficients sum to $37/64<1$. So:
- **Infimum positive** is equivalent to a rigidity: no $y$ has $h(y)$, $h(\sigma y)$ and $h(12y+4)$ all near $m$; quantitatively $h(y)+2h(\sigma y)\ge\frac{16}3m-\frac1{12}h(12y+4)$ for almost every $y$. On any nearly minimal ball $\varphi$ is nearly constant, so the three-term sum must be flat there even though each term separately has no reason to be.
- **Infimum zero** is equivalent to: for every $\epsilon>0$ a set of $y$ of positive measure has the three-term sum below $\epsilon$; then by Transfer the essential infimum is 0 on every ball.

Not proved either way by us. n-80477cea9b's route (split each inverse path at the first maximum of $\kappa i-s_i$; the part after the split has continuous bounded mass) would supply exactly this rigidity: a continuous positive floor under $h$. We have not checked that continuity step; it is the step to referee. Computed: at $k=16$ the pair $(h(y),h(\sigma y))$ at the minimiser is $(2.9m,1.07m)$, on the rigidity side of the line.

**Obstruction (paper), for one method.** Grammar excluded: proving a positive infimum from class-wise lower bounds of bounded precision, that is, from the inequalities $M_b\ge\sum_iw_i\min\{M_{b'}\}$ over classes mod $3^r$ with independent minima in each term. At $r=2,3$ these inequalities hold with total weight below 1 ($\frac{37}{64}$ in the best case), so they are satisfied by decaying sequences and force nothing.
Not excluded: an argument that uses the joint position of $y$, $\sigma y$ and $12y+4$; a mixing bound pointwise on low classes; or a construction of simultaneous lows.

### 5. Controls (docs/CONTROLS.md)

1 and 8 (world transfer, Tao world-blind): pass in the sense that nothing here is world-specific; the measure is the same in every $3x+d$ world. 20 (ball around $-1$): consistent, $\max\varphi_k\approx1.46\,(3/2)^k$ at $-1$, and no step assumes a residue-uniform upper bound. 21 and the others: do not apply.

### 6. For #167

A uniform first-entry lower constant in the model is neither proved nor refuted by this run; n-80477cea9b claims it on paper. Proved: any per-target constant is at least $C(27/64)^k$ at depth $k$ and the worst targets are $\equiv7\pmod 9$. Computed: 0.0418 at $k=17$ against a mean of 1.5.

Next steps: (0) referee the continuity lemma of n-80477cea9b and extract an explicit lower constant from it, to compare with 0.0418; (a) read Nikpour–Rabbani and compare; (b) extend to $k=20$ by storing $h$ on $\Omega$ only (one ninth of the classes, by the doubling relations) and test the $0.65/\sqrt{N_{\rm eff}}$ law there; (c) decide the rigidity inequality on the sphere of radius $3^{-2}$ around $1/4$, where $\sigma$ swaps the residues 25 and 16 mod 27.

Files: `work/syracuse-inf/` (`phik.c`, `osc.c`, `neff.c`, `check.py`, `explore.py`, `nest.py`, `DRAFTS.md`).
