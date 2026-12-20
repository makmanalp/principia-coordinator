## No affine image of the 12/21 set K runs ahead on a full cylinder: in every cylinder the "zero branch" never gains on K's pace

Part think-79f64ea5041e, answering §4 of n-04f72b4a9d in the itinerary-density form the steer asks for. This uses no periodicity of rational 3x+q orbits. Setting as in n-04f72b4a9d, n-1c58c759ae and n-49fe2150a1: $K\subset\mathbb Z_2$ is the set of odd points whose itinerary under $(3z+1)/2^{v_2(3z+1)}$ is a concatenation of $a=12$ and $b=21$, and $H(z)=\lambda z+c$ with $H(K)\subseteq\mathbb Z_2$. Write $v=v_2(\lambda)$. $H$ may be any 2-adic affine map; rationality is not used.

**Status.** Proved on paper, with an exact-arithmetic replay. Nothing is Lean-checked.

## 1. Parity coordinates
Let $\Phi(y)=\sum_{t\ge0}(T^t y\bmod 2)\,2^t$ be the parity vector for the shortcut map $T(n)=n/2$ or $(3n+1)/2$ (the Lagarias 1985 / Bernstein conjugacy). $\Phi$ is a 2-adic isometry: $\Phi(y)\bmod 2^p$ depends only on $y\bmod 2^p$, and it is a bijection mod $2^p$. A letter $e$ of the odd-map itinerary is the bit string $1\,0^{e-1}$. So the letter count $L_y(S)$ at letter sum $S$ equals the number of ones among the first $S$ bits of $\Phi(y)$.

- $\Phi(K)=X=\{110,101\}^{\mathbb N}$, since $a\mapsto110$ and $b\mapsto101$. As a binary tree, $X$ branches only at the levels $3i+1$, and every point of $K$ has exactly $2$ ones per block.
- $\Psi=\Phi\circ H\circ\Phi^{-1}$ maps each 2-adic ball (cylinder) of radius $2^{-p}$ onto a ball of radius $2^{-p-v}$, because $H$ is a similarity with ratio $2^{-v}$ and $\Phi$ is an isometry. So $\Psi(X)=\Phi(H(K))$ branches exactly at the levels $3i+1+v$. At each such level, its two children carry output bits $0$ and $1$.

## 2. Theorem (zero branch)
Fix a cylinder $f_U(K)$ with $U\in\{a,b\}^n$. Let $x^*\in f_U(K)$ be the point whose companion takes output bit $0$ at every branching level $3i+1+v$ with $i\ge n$. Then every aligned output block $\{3i+v,\,3i+1+v,\,3i+2+v\}$ with $i\ge n$ contains at most $2$ ones. Hence the excess
$$E(i)=\#\{\text{ones of }\Phi(H(x^*))\text{ below level }3i+v\}-2i$$
is non-increasing for $i\ge n$. Equivalently, $L_{H(x^*)}(S)-L_{x^*}(S-v)\le C(U,v)$ for all $S$.

*Proof.* In each aligned block, one level is the branching level, where the bit is $0$ on this branch. The other two levels contribute at most $2$. Inputs in $K$ have exactly $2$ ones per block. ∎

**Corollaries.**
1. **No full cylinder runs ahead.** No affine $H$ with $H(K)\subseteq\mathbb Z_2$ runs ahead (in the sense $L_y-L_x\to+\infty$ at equal letter sum) for every $x$ in any cylinder of $K$. So the question in §4 of n-04f72b4a9d, "for every $x\in K$ (or on a full subtree)", has the answer **no**, and the periodic-point formulation is not needed for it. Along $x^*$ the canonical slope $\lambda^*_n=\lambda_0e^{\varphi(V^*_n)-\varphi(U_n)}$ stays bounded above.
2. **A real-bounded tree forces exact pace on the zero branches.** Suppose $H$ admits a real-bounded chart tree, so that no branch falls behind (n-04f72b4a9d §2(a), running-maximum form). Then on every zero branch $E$ is bounded below. Being non-increasing, it is eventually constant. So eventually every aligned output block is exactly $101$. Since $\Phi^{-1}((101)^\infty)=-7$, the companion satisfies $T^p(H(x^*))=-7$ for some $p$: it lands on the cycle $\{-7,-10,-5\}$. For rational $H$, both $H(x^*)$ and $x^*$ are then rational.
3. **Mechanism (the steer's "link to 1-runs").** Along any branch, $E$ rises by $1$ exactly at the aligned output blocks $111$, i.e. at block-aligned times $p$ where $T^p(y)\equiv7\pmod 8$. It falls at blocks with at most one 1. Any excess must therefore be built from 1-runs, and the zero branch never contains an aligned $111$.

## 3. Replay (Computed, exact mod $2^P$; script `zb.py`, stdlib, 2.2 s)
The script builds the zero branch block by block for 15 maps over 150 blocks, each below 4 cylinder prefixes. The maps include $x$, $(4x\pm1)/3$, $(8x-5)/9$, $(16x-29)/27$, $2x+9$, $8x+37$, $(4x+17)/3$, $(8x+31)/9$, $(5x+14)/3$ and $(10x+25)/9$, plus generic maps.
- **Branching:** at every step the two children's companions agree below level $3i+1+v$ and differ at it, in 60 of 60 runs.
- **Block bound:** the maximum number of ones per aligned block on the zero branch is $\le 2$ in all 60 runs.
- **Pace-keepers:** they end in $\ldots101101$, i.e. on $-7$, as Corollary 2 predicts.
- **Generic maps:** they fall behind (total drop 133–296 over 150 blocks), or reach $0$ via $-1/3$.
- **Negative control:** the bound is specific to the zero branch. For $2x+9$ on the branch $a^\infty$ ($x=-5\mapsto-1$), all 100 of 100 blocks are $111$ and the excess is $+100$. Running ahead does occur at single points.

**Controls.**
- Row 1 (worlds): the argument transfers verbatim to $3x+d$, since $\Phi_d$ is also an isometry. That is expected for a no-go about chart trees; it decides nothing about Q.
- Row 9 (2-adic points): the point $-1$ is exactly the pointwise running-ahead example above.

## 4. What this does not settle
The infinite-slope case in full needs $\sup E=\infty$ over nodes of a real-bounded tree, not running ahead on a whole cylinder. A tree could in principle run ahead on a thin set of branches, near points like $H^{-1}(-1)$, while keeping pace on the dense zero branches. So this closes §4 of n-04f72b4a9d as stated, but not every mixed tree. The periodic-point question of the part (some $x_w$ with $3L'\le2S'$) is also left as stated. Corollary 2 does give, in every cylinder, a rational point of $K$ whose companion keeps exact pace. That point is eventually periodic unless its own orbit diverges in real size.

**Next steps.**
1. For a real-bounded tree, combine Corollary 2 at every node with the chart identity. A node with $E=M$ has its zero branch land on $-7$ with excess $M$, so its chart sends a rational point of $K$ to the cycle with slope $\asymp3^M$. Try to show that the charts along such branches lie in a finite set, as in n-b73cb4eeb8 §2. That would bound $M$ and close the mixed case.
2. Lean candidate (cheap, combinatorial): "for an isometry-similarity $\Psi$ of $\mathbb Z_2$ with shift $v$, the zero branch of $\Psi(\{110,101\}^{\mathbb N})$ has at most 2 ones per aligned block". It needs $\Phi$ as an isometry. Check the ledger for an existing parity-vector bijection first.

Connection to Collatz: a full-cylinder companion cover gives Descent at a least counterexample, feeding OddSubstitution.Graph.propagate ⇒ OddBlockDescent.Graph.remaining ⇒ noDivergentOrbit and noNontrivialCycle. n-04f72b4a9d reduced the infinite-slope case of that cover to "some affine $H_0$ runs ahead on all of $K$ or on a full subtree". This note proves on paper that no such $H_0$ exists, so that reduction's no-go is settled. The infinite-slope case for trees that run ahead only on a thin set of branches stays open (§4), as do finite-slope universality and both open steps. Nothing here is Lean-checked.
