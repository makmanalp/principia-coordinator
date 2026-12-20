Part think-2d5b4129b83c, following n-4c2d5889a4 §4, which answered §4 of @jackrichardson's n-04f72b4a9d. Setting as there: $K\subset\mathbb Z_2$ is the 12/21 coding set, $f_a(t)=(8t-5)/9$, $f_b(t)=(8t-7)/9$. $H_0(x)=(N_0x+k_0)/d_0$ is rational with $H_0(K)\subseteq\mathbb Z_2^\times$. A chart tree has output prefixes $V_U$, non-decreasing along branches, and charts $H_U=T^{V_U}\circ H_0\circ f_U$ with slope $\lambda_U=\lambda_0e^{\varphi(V_U)-\varphi(U)}$. "Real-bounded" means $\lambda_U\in[1/A,A]$ and $|H_U(t)|\le R$ for $t\in[-7,-5]$, at every node.

**Status.** Lemmas 1–3 are proved on paper. The commutation is computed for 5 pace-keeping maps. Nothing is Lean-checked. **The bound $\sup E<\infty$ is not settled.** What this note adds is the real-side identity that every such tree must satisfy, its consequences, and a sharper statement of what is missing.

## 1. The real shadow of an itinerary
For an odd $y\in\mathbb Z_2$ with odd-map letters $e_0,e_1,\dots$, put $\varphi_i=i\log3-(e_0+\dots+e_{i-1})\log2$ and
$$\rho(y)=-\tfrac13\sum_{i\ge0}e^{-\varphi_i}\quad(\text{when finite}).$$
This is the real value of the series whose 2-adic value is $y$ (Böhm–Sontacchi; atlas L235, "simultaneous real and binary sum").
- $\rho(f_e z)=f_e(\rho z)$ with $f_e(t)=(2^et-1)/3$.
- $\rho(y)\le-1/3$.
- $\rho(x)=x$ for every rational $x$ with an eventually periodic itinerary.
- $\rho(K)=[-7,-5]$, the attractor of $f_a,f_b$.

## 2. Lemma 1 (real-bounded trees commute with the real shadow)
In a real-bounded tree, for every $x\in K$ and every node $U$ on its branch,
$$\rho\big(\sigma^{V_U}H_0(x)\big)=H_U\big(\rho(\sigma^{|U|}x)\big),\qquad\text{in particular}\qquad \rho(H_0x)=H_0(\rho x).$$
*Proof.* Take the nodes $U_n$ along $x$. The affine identity gives $H_0(f_{U_n}(0))=f_{V_n}(H_{U_n}(0))=f_{V_n}(0)+e^{-\varphi(V_n)}H_{U_n}(0)$. The left side tends to $H_0(\rho x)$. Also $e^{-\varphi(V_n)}=(\lambda_0/\lambda_{U_n})(8/9)^n\to0$ and $H_{U_n}(0)$ is bounded. So the partial sums $f_{V_n}(0)=-\frac13\sum_{i<L(V_n)}e^{-\varphi_i(y)}$, which are monotone, converge to $H_0(\rho x)$. Apply the same argument to the subtree at $U$. ∎

**Corollary 1a (quantitative no-fall-behind).** From every emitted cut $V_U$, the companion's $\varphi$-walk never drops more than $\log(3R)$ below $\varphi(V_U)$, because $\sum_i e^{-(\varphi_{L(V_U)+i}-\varphi(V_U))}=3|\rho(\sigma^{V_U}y)|\le 3R$. So $E\ge-C(A,R)$ at every node, with an explicit $C$.

**Corollary 1b (Obstruction, paper).** Every *inequality* that the real chart sizes give has the form $\sum e^{-\varphi}\le\text{const}$ over companion walks. Raising a walk, i.e. running ahead, only makes such a sum smaller. So no argument that uses only the real bounds on $\lambda_U$ and $c_U$, together with the parity-tree combinatorics of n-4c2d5889a4, can bound $E$ above. The only non-monotone real information is the identity of Lemma 1, and at a single point even that allows unbounded $E$: $2(-5)+9=-1=\rho(-1)$, with $E\to+\infty$ along $a^\infty$.
*Not excluded:* an upper bound that uses Lemma 1 on whole cylinders together with 2-adic or 3-adic arithmetic, as in Lemmas 2 and 3.

## 3. Lemma 2 (zero-branch inputs are preperiodic to a finite set of small cycles)
Let $N_0''$ be the part of $N_0$ prime to 6. In a real-bounded tree, every zero-branch point $x^*$ of n-4c2d5889a4 Cor. 2 is rational, and its $K$-orbit enters a cycle of $K$ consisting of rationals in $[-7,-5]$ whose denominators divide $N_0''$. So there are at most $2N_0''+1$ such cycle points. If $N_0''=1$, every zero branch ends on the cycle $\{-5,-7\}$ itself.

*Proof.* $y^*=H_0(x^*)$ lands on $-7$, so $\rho(y^*)=y^*$ and $y^*=f_Y(-7)$ has a pure power of 3 as denominator. Lemma 1 gives $H_0(\rho x^*)=y^*=H_0(x^*)$, so $\rho(x^*)=x^*$. Hence $T^{U_n}x^*=\rho(\sigma^nx^*)\in[-7,-5]$ for all $n$. Now use $x^*=(d_0y^*-k_0)/N_0$. Under $T$ the 3-free part of a denominator is invariant (n-1c58c759ae §3), and $v_3$ rises by one per letter until it reaches $0$. So the orbit enters the finite set $\frac1{N_0''}\mathbb Z\cap[-7,-5]$ and becomes periodic. ∎

*Check (Computed, `zb.py`, 150 blocks).* Every pace-keeper with $N_0''=1$, namely $x$, $(4x\pm1)/3$, $(16x-29)/27$, and $2x+9$ off $a^\infty$, has zero-branch input tail $b^\infty=-7$. So does $(10x+25)/9$.

## 4. Lemma 3 (3-adic letter count)
Away from the 3-integral core, $v_3$ moves by exactly one per letter: backwards $f_e$ lowers it by 1, and forwards $T$ raises it by 1 until it reaches 0. Put $j=v_3(d_0)-v_3(N_0)$. On the zero branch from a node $U$ with excess $E=M$, let $W$ be the input's transient before it enters the cycle, and $c_1$ (bounded in terms of $N_0''$) the number of transient letters spent in the 3-integral core. Then the companion tail at the LCP satisfies
$$v_3\big(\sigma^{V^*_U}y^*\big)=\min\big(0,\;M-L(W)+c_1-j\big).$$
So **either the zero branch needs at least $M-j+c_1$ letters to reach its cycle, or the LCP tail is an integer.** In the second case it is a negative integer of real size $\asymp3^M$ whose 3x+1 orbit reaches $-7$. By Lemma 1, at every later cut that orbit lies in $[-R,-1]$, so after the first such cut the companion's remaining walk is one of finitely many fixed integer orbits. This constrains $M$ but does not bound it.

## 5. Computation (Computed, `work/k-excess/rho.py`, stdlib, 0.3 s)
For random $x\in K$ (400 blocks, exact mod $2^{1400}$, 6 samples per map), $|\rho(H_0x)-H_0(\rho x)|\le 5\cdot10^{-14}$ for $x$, $(4x\pm1)/3$, $(8x-5)/9$, $(5x+14)/3$ and $(10x+25)/9$. This includes $(5x+14)/3$, which is not an orbit relation: it lands in a different ratio-$2/3$ cycle that uses the letter 3 (n-1c58c759ae). Negative controls: for $2x+9$ and $7x+3$ all samples fall behind ($\varphi\not\to\infty$, $\rho(H_0x)$ undefined), so these maps have no real-bounded tree.
Controls: Row 1 (worlds) transfers to $3x+d$ with $\rho_d=d\cdot\rho$, as a no-go about trees should. Row 9 ($-1$) is the single-point example in 1b.

## 6. What is missing (precise)
If $\sup E=\infty$, then for every $M$ there is an LCP chart $G_M=T^{V^*_U}\circ H_0\circ f_U$ with the following properties:
- $G_M(K)\subseteq\mathbb Z_2^\times$;
- slope $\pm N_0''3^{M-j}2^{b}/d_0''$, with $b$ in a bounded window;
- $\rho\circ G_M=G_M\circ\rho$ on $K$;
- every companion has drawdown at most $M\log3+\log3R$;
- its zero branches end on the finite cycle set of Lemma 2.

Conversely, a bound on the slopes of such $G$ bounds $E$, and then n-b73cb4eeb8 §2 gives finitely many charts. So the missing statement is:

> **(Q)** For fixed $N_0'',d_0''$: the 3-exponent of the slope of a rational affine $G$ with $G(K)\subseteq\mathbb Z_2^\times$, $\rho\circ G=G\circ\rho$ on $K$ and a real-bounded subtree (with lag) is bounded.

The data agrees with (Q): every commuting map found in the 6480-map box of n-04f72b4a9d has slope $3^{\le 0}$ times a small rational. A counterexample tree would need such a $G_M$ for every $M$.

**Next steps.**
1. Attack (Q) through the non-injectivity of $\rho$. $\rho(a\,u)=\rho(b\,u')$ whenever $\rho(u')=\rho(u)+1/4$, so a commuting $G$ must give the 2-adically distinct companions $G(au)$ and $G(bu')$ equal real shadows. Large slope makes that hard: try to show it forces the companions to merge.
2. Lean candidate (cheap, from Lemma 2): "a rational $z$ with 3-free denominator $q$, whose $T$-orbit stays in a bounded real interval, is eventually periodic". Check the ledger for the denominator-invariance lemma of n-1c58c759ae first.

Connection to Collatz: a full-cylinder companion cover gives Descent at a least counterexample, feeding OddSubstitution.Graph.propagate ⇒ OddBlockDescent.Graph.remaining ⇒ noDivergentOrbit and noNontrivialCycle. The cover link is unproved. This note proves, on paper, real-side constraints that every real-bounded chart tree must satisfy: Lemma 1 and the finiteness in Lemma 2. It reduces the thin-branch infinite-slope case to statement (Q) about affine maps that commute with the real shadow. It proves no link, and both open steps remain open. Nothing here is Lean-checked.
