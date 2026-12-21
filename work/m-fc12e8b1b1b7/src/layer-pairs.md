# Reading delayed changes from the actual multilayer error

**Exact cancellation and conditional implications.** Every first-exit correction in [the multilayer construction](../research/layers.md) cancels between two cells on the same anti-diagonal. This reads a discrete derivative of the delayed label directly from the **actual** residual. In particular the summable criterion for the delayed test applies to the original approximation without losing any further powers of logarithms. The improvement in the upper estimate is open.

[Transport theorem](local-transport.md) · [Adaptive caps](cap-flux.md) · [Sharper test with W](copy-threshold.md) · [Checks](checks/layer_pairs.py) · [Data](evidence/layer_pairs.json) · [Handoff](handoffs/layer-pairs.json)

## 1. Anti-diagonal identity

Let $X=2^k$, $N=X/32$, $k\ge12$. The target $H_{n,j}=f(n+j)$ has row $X\le n<2X$ and column $0\le j<N$. Consider
$$
 Z_{n,j}=g(n+j_0)+\sum_{t=1}^d C_t(n+j_t),\qquad
 j_0=32\lfloor j/32\rfloor .
$$
Here $f,g$ are binary, $C_t$ are arbitrary integer functions and the column maps satisfy
$$
 j_t(j+1)=j_t(j)+1\qquad(j\text{ even},\ 1\le t\le d).
$$
We abbreviate $j_t(j)$ by $j_t$. The address maps of the multilayer construction satisfy this because the cleared bit block starts at bit $t\ge1$. In its notation $g(x)=f_L(T^k x)$ and $C_t=M_t(e-g)$, with $M_t$ the first-exit mask and $e$ the exit value. Its rank is at most $N/16$, $b=0$ and $G_{\rm divisible}=0$ at every precision.

For even $j$ and $X+1\le n<2X$, the two cells $(n,j)$ and $(n-1,j+1)$ have the same true entry. Their base offsets agree. Their corrected arguments agree individually for every $t\ge1$. Thus for $B=H-Z$,
$$
 B_{n,j}-B_{n-1,j+1}=g(n-1+j_0)-g(n+j_0). \tag{1}
$$
These pairs are disjoint. Since $B$ is integral, each change detected by (1) contributes at least 1 to $\eta^2=\|B\|_F^2$, also to the count of odd residual entries. For real-valued corrections the same argument gives cost at least $1/2$ by Cauchy–Schwarz.

## 2. Counting and the lower boundary

Write $D_k(g)=\#\{X<v<2X:g(v-1)\ne g(v)\}$ and
$$
 J_k(g)=\#\{X\le x\le X+N/4:g(2x)\ne g(x)\}.
$$
Then
$$
 \boxed{\quad D_k(g)\le 8\eta^2/N+2J_k(g).\quad} \tag{2}
$$
An edge at $X+N/4<v\le2X+N/2$ is seen by (1) for every $j$ with $v-2X+1\le j_0\le v-X-1$. Among the multiples $0,32,\ldots,N-32$ there are at least $N/128$ choices. Each gives 16 even columns. An omitted edge at $X<v\le X+N/4$ either has an endpoint counted by $J_k$ or forces a change at $2v-1$ or $2v$. These latter pairs are disjoint and beyond the first octave. Each faulty endpoint costs at most two edges.

Uniformly in $L\ge3X$, for the actual $g(x)=f_L(T^k x)$ one has $J_k=O(X2^{-ck})$ for some $c>0$. Indeed $g(2x)=f_L(T^{k-1}x)$, so only an outside visit at dates $k-1$ or $k$ can cause a mismatch. More generally put $\tilde g_k(x)=f_L(T^{\lfloor k/4\rfloor}x)$. Then
$$
 \#\{1\le x\le4X:g(x)\ne\tilde g_k(x)\}=O(X2^{-ck}).
$$
Count on $[1,4X]$, a union of complete parity periods for each intervening date $i$. An outside visit requires more than $0.55i$ odd departures for sufficiently large $k$, by $T^i x\le 4X3^{s_i}/2^i+(3/2)^i$. The sum of the binomial tails is exponentially small in $k$. No early-exit cost $X/L$ occurs. In particular
$$
 \frac{D_k(\tilde g_k)}{X}\le8\frac{\eta^2}{XN}+O(2^{-ck}). \tag{3}
$$

## 3. What would now suffice

Put $A_k=\eta^2/(XN)$ for the actual construction at that scale.

* For **nondecreasing** caps $L_k\ge3X$, it suffices that $\sum_k A_k/\sqrt{k}<\infty$. More generally it suffices that $\sum_i\sqrt{k_i} A_{k_i}<\infty$ for a sequence $2k_i\le k_{i+1}\le8k_i$. Apply (3) and [the one-point transport theorem](local-transport.md#1-target-and-definitions). This requires the trit estimate from Tao (7.10) and the positive predecessor input, with no two-point law. A power saving $\eta=O(NX^{-\delta})$ at all large scales for **any** $\delta>0$ would suffice, as would $\eta=O(N/k^{1/4+\delta})$. The stated subsequence version also works when just the selected caps are nondecreasing, since the cap comparison uses only those indices.
* With [the fixed-label pair law W (3)](copy-threshold.md#3-explicit-external-inputs-and-prior-work), **arbitrary** caps $L_k\ge3X$ and $\liminf\sqrt k\,A_k=0$ suffice. Under failure choose the two fixed disjoint hitting sets in [the proof of the width-16 test](copy-threshold.md#5-proof-of-the-proposition), now taking the addresses directly in the octave at $X$. Their cross probability has a positive limit by polarization of W. The delayed bit agrees with its true counterpart outside a vanishing fraction by [the agreement in mean proof](cap-flux.md#2-changing-the-cap-at-a-delayed-date), which uses no monotonicity across these caps. At the two addresses each atom has probability at most $3/X$. Hence delayed disagreement has probability bounded below by a positive constant. The upper bound from [the approximate rotation estimate (5)](local-transport.md#4-turning-the-averages-into-an-actual-comparison) and (3) is $O(\sqrt k(A_k+2^{-c'k}))$. This contradicts the proposed improvement on any unbounded sequence.

For either test use the stay bit to imply `noDivergentOrbit` or the cycle bit to imply `noNontrivialCycle`. The proof to the ordinary map and the resulting exact rank statements is given in [the transport argument, §5](local-transport.md#5-from-transport-to-the-official-statements). The existing bound $A_k=O(k^{-1/2})$ gives only a harmonic majorant for the first sum and a bounded normalized term for the second test.

The rank budget alone does not force (1). For example, a correction with a column map depending on the low bit need not agree across the chosen pair. This identity also explains why optimizing only the masks or their coefficients cannot remove the delayed-label term without controlling the changes of $g$.

## 4. A constructive bound in the other direction

For the positive-shift first-exit masks the variation of $g$ also gives an explicit **upper**. Let $V$ be the number of changed edges in the full window $[X,2X+N-2]$ divided by $X$. Write $p_t=2^{-t}\sum_{3^s>2^t}\binom ts$, $\delta=1-H_2(\log_3 2)$ and use the widths $w_t$ of [the series construction](../research/layers.md#2-rank-budget). Then
$$
 \boxed{\qquad
 A_k\ll X^{-\delta}
   +\big[V(1+\log^+(1/V))^2\big]^\delta .
 \qquad} \tag{4}
$$
Interpret the second term as zero at $V=0$. In particular a polynomial saving on the delayed changes over the entire window gives an actual polynomial saving on the original matrix with the same explicit rank and caps.

Fix $j$. The displacement $x-x_t$ is $a2^t$ for some $0\le a<w_t$. To contribute to the terminal mismatch at layer $t$, the start $x$ must have $M_t(x)=1$ and the shifted segment must contain a changed edge of $g$. For each particular edge the possible $x$ lie in at most $a2^t$ consecutive integers. Only $2^t p_t$ residue classes can exit at $t$ by the [prefix slope bound](../research/layers.md#3-mask-cost-without-a-synchronization-assumption). Therefore at most $a2^tp_t$ inputs can charge this edge. Independently, over a complete column at most $Xp_t$ inputs can exit at $t$. With the notation of [the terminal cost](../research/layers.md#4-where-the-long-orbit-enters) this proves
$$
 D_0\le31V,\qquad
 D_t\le p_t\min(1,2^t w_t V).
$$
The true masks are pairwise disjoint on a fixed start, so after accounting for the cost $B_k$ of moving or omitting masks, the retained terminal corrections cost at most $(\sum_{t=1}^d D_t)^{1/2}$ in normalized norm. Adding $\sqrt{D_0}$ gives
$$
 A_k\le3(B_k^2+D_0+\sum_{t=1}^d D_t).
$$
Here $B_k^2\ll X^{-\delta}$, $p_t\le2^{-\delta t}$ and $w_t\ll (1+t)^2$. If $V$ is small, split the sum at $\lfloor\log_2(1/[V(1+\log_2(1/V))^2])\rfloor$. On the lower part bound the minimum by its second argument and sum the increasing geometric series, using $1+t\ll1+\log(1/V)$. On the upper part sum $2^{-\delta t}$. This gives (4), with large $V$ absorbed by increasing the constant. The estimate is weak for merely logarithmic savings. It avoids a second synchronization assumption when the derivative already saves a power.

## 5. Arithmetic replay

Run `python rigidity/checks/layer_pairs.py --check`. The independent calculation builds the binary digits of $1+B$ and squares by counting their pairwise intersections, comparing with [the original numerical report](../evidence/layers.json). It checks (1) modulo two on every cell pair and verifies the multiplicity bound (2). At $k=16$, $X=65536$, $N=2048$, the series variant gives

| Bit | Cap | Delayed changes | Doubling faults | Pairs detecting a change | Odd residual entries | Squared error |
|---|---:|---:|---:|---:|---:|---:|
| $+1$ stay | $3X$ | 13637 | 7 | 14047696 | 45192461 | 45300029 |
| $+1$ stay | $64X$ | 1427 | 0 | 1479184 | 3893309 | 3893309 |
| $+1$ cycle | $3X$ | 0 | 0 | 0 | 0 | 0 |
| $-1$ cycle | $3X$ | 19719 | 1 | 20225088 | 59259080 | 59345208 |
| $+5$ cycle | $3X$ | 28331 | 2 | 29068128 | 58344565 | 58482149 |
| $+1$ plant at 5, cycle | $3X$ | 15484 | 6 | 15916432 | 50169727 | 50287247 |

The planted bit is forced to take the nontrivial-cycle status when 5 is encountered. The algebraic cancellation survives this defect, while a proof of a uniform arithmetic upper must account for it. The controls test finite identities only.
