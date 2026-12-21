# Transport from short intervals to a lower octave

**Paper argument.** This gives another proof of the [summable adjacent-change criterion](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-221245c85d) for a fixed harmonic bit. It also gives a version for **changing finite caps** with a delayed label. The upper estimate on the changes remains open. The input from trit mixing concerns a single progression with a logarithmic number of prescribed trits. No two-orbit limit law is assumed.

[Clock estimate](../atg/tao-clock.md) · [Cap summability and cut target](cap-flux.md) · [Width-16 copy](copy-threshold.md) · [Finite replay](checks/cap_flux.py) · [Data](evidence/cap_flux.json) · [Handoff](handoffs/local-transport.json)

## 1. Target and definitions

Write $T(2x)=x$, $T(2x+1)=3x+2$, $X=2^k$, $N=X/32$. The fixed-label case uses the true reaches-one bit or either uncapped harmonic bit recording boundedness or avoidance of an eventual nontrivial cycle. The changing version uses one of the [actual finite labels](hankel-windows.md#3-separate-computable-targets-for-the-two-official-steps) $f_L=b_L$ or $c_L$, extended above $L$ by its exit bit. Take nondecreasing integer caps $L_k\ge3X$ and
$$
 d_k=\lfloor k/4\rfloor,\qquad
 g_k(x)=f_{L_k}(T^{d_k}x),\qquad
 F_k(u)=g_k(\lfloor Xu\rfloor)\quad(1\le u<2).
$$
For the fixed-label case take $d_k=0$, $L_k=\infty$, $g_k=f$. The delay may discard genuine early exits. The construction below uses it as an intermediate test, not as the original finite bit.

Let $D_k$ count adjacent changes **within** $[X,2X)$. Set $H_{ij}=g_k(X+i+j)$ for $0\le i<X$, $0\le j<N$. With $Z$ obtained by copying the first column in every consecutive group of 16, put $E_k=\|H-Z\|_F^2/(XN)$. For $k\ge11$ this integral $Z$ has rank at most $N/16$ and works with zero divisible correction at any precision. With $\gamma=\log_2 3$, put $\nu=1-\gamma/2>0$ and let $R$ denote multiplication by 3 normalized back to $[1,2)$ by a power of 2. Write $\mu(du)=du/(u\log 2)$.

**Transport theorem.** For integers $2k\le l\le8k$, put $m=\lfloor(l-k)/(2\nu)\rfloor$. Define
$$
 p_{k,l}=\frac1X\sum_{x=X}^{2X-1}|f_{L_k}(T^{d_k}x)-f_{L_l}(T^{d_k}x)|,
$$
zero in the fixed-label case. For every $A>0$,
$$
 \boxed{\quad
 \|F_l-F_k\circ R^m\|_{L^1(\mu)}
 \ll_A \sqrt k\,\frac{D_k+1}{X}
             +p_{k,l}+(\log k)^{-A}.\quad} \tag{1}
$$
All constants are independent of the caps. [The companion argument](cap-flux.md) proves $\sum_i p_{k_i,k_{i+1}}<\infty$ along every strictly increasing sequence of sufficiently large integer scales.

**Consequence.** Either of the following suffices for the corresponding official step.
$$
 \sum_k E_k/\sqrt k<\infty,\qquad
 \text{or more generally}\qquad
 \sum_i\sqrt{k_i}\,E_{k_i}<\infty,\quad 2k_i\le k_{i+1}\le8k_i. \tag{2}
$$
The first implies the second. Choose $k_i\in[4^i,2\cdot4^i]$ minimizing $\sqrt k E_k$. The minimum is bounded by a constant times the sum of $E_k/\sqrt k$ on that block, since $\sum 1/k$ there is bounded below. The same statements hold with $D_k/X$ in place of $E_k$.

The aggregate criterion for the original bit is due to the [earlier manuscript](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-221245c85d), whose [status ledger](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-9776958819) distinguishes its power-saving and exact-series versions. Here we compare small interval **means** before using binarity to charge all changes to the lower octave. We do not assume an exact count law at the terminal scale or independence of the low and high labels.

## 2. A uniform local mean identity

Write $D_g(v;u,h)$ for the mean of a $[0,1]$-valued function $g$ over integers in $[2^v u,2^v(u+h))$, with $1\le u\le2,\ 0<h\le1$. Use any value in $[0,1]$ for an empty interval. Suppose $g$ is invariant on every internal edge up to cap $L$ or everywhere if $L=\infty$. Put $b=v+\log_2 h$, the base-two logarithm of the physical interval length. For large $b$,
$$
 D_g(v;u,h)=\tfrac12 D_g(v-1;u,h)+\tfrac12 D_g(v+\gamma-1;u,h)
      +O_A\big(b^{-A}+2^v/L\big). \tag{3}
$$
The separation of physical length $2^b$ and location $2^v$ matters because $h$ will be very small.

**Progression estimate.** Take an interval $I=[a,a+B)$ with $a\ge1$, $B$ large, and $Q=3^s$ with $0\le s\le C\log_2\log_2B$. For any $0\le c<2Q$,
$$
 \left|\mathop{\rm Avg}_{j\in I}g(Qj+c)
       -\mathop{\rm Avg}_{x\in QI}g(x)\right|
 \ll_{C,A}(\log B)^{-A}+Q(a+B)/L. \tag{4}
$$
Averages here and below are over the indicated integers. Unlike a conditional assertion at a specified clock, (4) uses the averaged clock estimate. The case $s=0$ is immediate. For $s>0$ reduce $c$ modulo $Q$ at a loss of at most two endpoints.

Here is a proof using the stopped words of [the progression comparison, §3](../atg/linear-anchors.md#3-proof-by-two-stopped-words). Set $n=\lfloor(\log_2B)/10\rfloor$. Compare any two offsets by following both progressions through $n+1$ odd departures. In the model of fair parity words, the reversed word begins with a 1, then $n$ ones separated by independent gaps $G_i$ of mass $2^{-j}$ at $j\ge1$, and ends in $R_0$ zeroes of mass $2^{-r-1}$ at $r\ge0$. The clock is $t=1+P_n+R_0$, with $P_i=\sum_{j\le i}G_j$. Its tail above $t_0=\lfloor(\log_2 B)/2\rfloor$ is exponentially small in $\log B$ by the geometric moment generating function. Because $Q$ is odd, a word of length $t$ fixes exactly one residue of $j$ modulo $2^t$ by parity lifting. The law of the first $t_0$ bits for uniform integer $j\in I$ is within $O(2^{t_0}/B)$ in total variation of the model.

On a word, $j=2^t z+r$ with $0\le r<2^t$. The terminal integer is $3^{n+1+s} z+J$, where
$$
 J\equiv\tfrac12+\tfrac32 V_n+3^{n+1}2^{-t}c
 \pmod {3^{n+1+s}},\qquad V_n=\sum_{i=1}^n 3^{i-1}2^{-P_i}.
$$
Indeed each 1 in reverse position $e$ contributes $3^{j'-1}2^{-e}$ when it is the $j'$-th reverse 1. The real intercept obeys $0\le J<3\cdot3^{n+1+s}$ by the same formula including the initial residual. After conditioning on $P_n,R_0$, the offset contributes a fixed translation of the upper $s$ trits of $V_n$. The [short clock theorem (1)](../atg/tao-clock.md#1-estimate), derived from [Tao, Proposition 7.3 (7.10)](https://arxiv.org/pdf/1909.03562v7#page=35), bounds the change in the joint law of $(V_n\bmod 3^{n+s},P_n)$ when replacing those upper trits by uniform digits. It is $O_{C,A}(n^{-A})$. The replacement law is invariant under the translation. Thus the two terminal residue laws can be coupled with error at most twice that bound, **averaged** over the clocks. No individual clock probability is inverted.

For matched residues the intercepts differ by a bounded integer multiple of $3^{n+1+s}$. The two quotient intervals for $z$ have endpoints within 1 of those of $2^{-t}I$. Translating by that bounded integer loses $O(2^t/B)$ in their normalized averages. This couples actual terminal integers. If the cap term in (4) is small, the probability that either path goes outside before the comparison is $O(Q(a+B)/L+2^{t_0}/B)$. Use the original marginal law of each arm and the mean-one slope martingale $3^{J_i}/2^i$ for the odd count $J_i$, with additive term at most $(3/2)^{t_0}$, as in [the width construction](../research/anchors.md#1-a-rank-budget-on-all-phases-at-once). Otherwise (4) is trivial by changing the constant. By invariance on retained paths we have compared the two offset means. Average the second offset over $0,\ldots,Q-1$. The resulting interval differs from $QI$ at only $O(Q)$ endpoints, proving (4).

To prove (3), split the source interval into evens and odds. The even images cover the half-sized interval. The odd images form the progression $3j+2$ with $j$ in the half-sized interval up to at most two endpoints. Apply (4) with $s=1$. Rounding errors are $O(2^{-b})$. If $2^v/L$ is sufficiently small then the first edges are internal, and otherwise (3) follows by boundedness. Only the **short** trit input is used, even when $u$ singles out a microscopic part of an octave.

## 3. Shortening the delay and transporting the mean

Here $l\in[2k,8k]$, $M=\sqrt k$, $h=M2^{-k}$. Discard $2-h\le u<2$ at cost $O(h)$ in the integral. Let $\bar F_l(u)$ be the ordinary mean of $F_l$ on $[u,u+h)$. Replacing an integral over step cells by an integer average costs $O(1/(2^l h))$. We write $A$ for any desired final error power and take auxiliary error powers larger as needed.

In the delayed case reduce the delay, for the purpose of this average, from $d_l$ to $r=\lceil C_A\log_2 k\rceil$. The integrated cost is $O_A(k^{-A})$. Indeed a uniform $x\in[2^l,2^{l+1})$ has fair independent parity bits through $l$ steps. At any time $i\in[r,d_l]$ with at most $0.55i$ odd departures,
$$
 T^i x\le 2^{l+1}2^{-(1-0.55\gamma)i}+(3/2)^i<L_l
$$
eventually. The contrary event over all these times has probability $\ll\sum_{i\ge r}\exp(-2(0.05)^2 i)$ by the binomial tail. Invariance applies between the two dates unless there is such an event. Integration over the moving intervals cannot increase its total Lebesgue mass. This is an integrated error bound and requires no uniform estimate of these long prefixes on very short individual intervals.

Condition the shortened mean on the first $r$ parities. Their law on the interval differs from the independent law by $O(2^r/(2^l h))$. Keep words having $s\le0.55r$ odd departures. For such a word the post-prefix values have form $3^s j+c$ with $0\le c<2\cdot3^s$ and $j$ in $[2^{l-r}u,2^{l-r}(u+h))$ up to bounded endpoint changes. Apply (4) to this interval. Its logarithmic length is $l-r-k+\log_2 M\gg k$, so $s=O_A(\log k)$ is allowed. For the fixed-label case use $r=s=0$ directly. We have obtained, up to the errors stated, an average over a word law independent of $u$ of
$$
 D_{f_{L_l}}(v_0;u,h),\qquad v_0=l-r+\gamma s.
$$
On retained words $2^{v_0}/L_l\ll 2^{-(1-0.55\gamma)r}$, which can be made smaller than any specified power of $1/k$ by choosing $C_A$.

Iterate (3) by the walk $V_i$ starting at $v_0$ with increments $-1,\gamma-1$ of equal probability. Stop at $\tau=\min\{i:V_i\le k\}$. Its mean is $O(k)$ by negative drift and bounded overshoot. In detail, the drift identity for $\tau\wedge n$ gives $\nu\,\mathbb E(\tau\wedge n)\le v_0-k+1$. The accumulated local errors are bounded as follows.

* For $b_i=V_i-k+\log_2 M$ and $B>1$, the convex function $b^{1-B}$ has conditional expected increment at least $\nu(B-1)b_i^{-B}$ before stopping. Its stopped value is at most $(\log_2 M-1)^{1-B}$. Hence the sum of the mean $b_i^{-B}$ errors is $O_B((\log k)^{1-B})$.
* By boundedness the cap error in (3) can be taken as $O(\min(1,2^{V_i}/L_l))$. This is at most a constant times $(2^{V_i}/L_l)^{1/2}$. The expectation of the square root contracts by $(1+\sqrt3)/(2\sqrt2)<1$ each step of the unrestricted walk. The total is $O(\sqrt{2^{v_0}/L_l})$.

Both calculations can be stopped first at a deterministic date and then passed to the limit. Thus with $B$ large the integrated high mean has been replaced up to $O_A((\log k)^{-A})$ by the average of $D_{f_{L_l}}(w;u,h)$ at the random landing $w=V_\tau\in(k-1,k]$.

## 4. Turning the averages into an actual comparison

Let $J$ be the number of upward choices before $\tau$. Then $w=l-r-\tau+\gamma(s+J)$. As a map on the logarithmic circle, multiplication by $2^{w-k}$ normalized back to the octave is precisely $R^{s+J}$. Moreover
$$
 \mathbb E|s+J-m|\ll\sqrt k.
$$
Indeed $W=J-\tau/2$ has second moment at most $\mathbb E\tau/4$ by stopping the centered Bernoulli sum first at a bounded horizon and applying Fatou's lemma. In $\nu\tau=v_0-k+\gamma W+k-w$ the initial adjustment $v_0-l$ is $O_A(\log k)$. This proves the claim. The walk index is random only in the averaging calculation.

At the lower octave, replacing $f_{L_l}$ by $g_k$ on $[X,2X)$ costs at most $p_{k,l}+O(2^k/L_l)$ in uniform mean. First use the prefix slope martingale to insert the delay $d_k$ with the high cap $L_l$, then change the cap. For a fixed landing $w$, normalize the sampled integers in $[2^w u,2^w(u+h))$ to $[X,2X)$ by doubling them if needed. The bit $f_{L_l}$ is unchanged. Each normalized integer is counted with integrated weight $O(1/X)$, since it has at most two antecedents, each occurs on a set of $u$ of length at most $h$, and the interval contains $\gg M$ integers. We can therefore pay for the label replacement just once. Outside a strip of length at most $h$ where the sampling interval straddles $X$, the normalized sample lies within $2M+2$ of $X R^{s+J}u$. A mismatch of $g_k$ with $F_k(R^{s+J}u)$ there requires a changed edge within that distance. Integrating and using the bounded density relative to $\mu$, the total extra cost is $O(M(D_k+1)/X)$.

For these profiles,
$$
 \|F_k-F_k\circ R\|_{L^1(\mu)}\ll (D_k+1)/X+2^{-c k},\qquad
 D_k/X\le64 E_k+O(2^{-c k}) \tag{5}
$$
for some absolute $c>0$. For fixed labels these are [the deterministic estimates](copy-threshold.md#2-two-deterministic-estimates) without the exponential errors. In the delayed case, for all but $O(X2^{-c k})$ starts up to $4X$, all iterates at times $d_k-1,\ldots,d_k+2$ are internal by the same parity argument as in §3, now on full periods in $[1,4X]$. This justifies the one or two extra shortcut steps in the proof using representatives $a\equiv1\bmod4$, except for that many exceptional representatives. Each represents a bounded number of cells. The same estimate justifies doubling at the lower edge of the copy estimate, losing only the stated number of endpoint pairs.

By (5) and invariance of $\mu$, the expected cost to replace $R^{s+J}$ by $R^m$ is $\ll_A \sqrt k(D_k+1)/X+O_A(2^{-c' k})$. All replacements together prove the bound in (1) with $\bar F_l$ on the left.

Finally $H(u)=F_k(R^m u)$ is binary and has at most $D_k+1$ changes on the ordinary interval, since $R^m$ is one translation in logarithmic coordinates. For $u<2-h$ we have exactly
$$
 |\bar F_l(u)-H(u)|=h^{-1}\int_0^h |F_l(u+t)-H(u)|\,dt .
$$
Replacing $H(u)$ by $H(u+t)$ costs $O(h(D_k+1))$ after integration. The two end strips cost $O(h)$. Use the equivalence of Lebesgue and logarithmic measures on this octave. This proves (1) for the actual profiles.

## 5. From transport to the official statements

Assume the sequence version of (2). In (1) take consecutive $k_i,k_{i+1}$. The right side is summable by (5), [cap summability](cap-flux.md#2-changing-the-cap-at-a-delayed-date) and $\log k_i\gg i$. Choose integers $q_i$ with $q_1=0$ and $q_{i+1}=q_i-m_i$, where $m_i$ is the rotation in that comparison. The rotated profiles $F_{k_i}\circ R^{q_i}$ are Cauchy in $L^1(\mu)$ and have a binary limit. Equation (5) makes it invariant under $R$ since all the rotations commute. In logarithmic coordinates the angle $\log_2 3$ is irrational. Every nonconstant Fourier coefficient vanishes, so the limit is constant.

Under failure there are two positive lower densities of opposite true labels. Choose 1 on one side and an odd target prime to 3 on a nontrivial cycle or an unbounded orbit on the other. Such a target follows by taking an odd step and stripping twos. Apply [the public positive predecessor theorem](https://github.com/PrincipiaMathOrg/collatz-low-clocks/blob/2d8cad26beeb2b62f22a27d91456a613001bb32a/Erdos1135/ND/PositiveDensity/GeneralTargetPositiveDensity.lean#L6-L9) to each target. Odd targets are never skipped by the shortcut. A lower prefix proportion $a>0$ supplies a fixed positive proportion in every sufficiently large octave by discarding inputs below $aX/2$ and doubling into $[X,2X)$. Each doubled value has bounded multiplicity depending only on $a$. For the delayed labels, [the same cap argument](cap-flux.md#2-changing-the-cap-at-a-delayed-date) gives agreement with the limiting true labels except on a vanishing fraction. Thus both colors retain mass bounded away from zero even after the rotations, a contradiction.

The stay-bit test therefore gives `noDivergentOrbit`, since an ordinary step skipped by the shortcut has size twice its successor. The cycle-bit test gives `noNontrivialCycle`, since an ordinary nontrivial cycle contains odd starts and gives a shortcut cycle omitting 1. For the reaches-one bit both conclusions follow. This argument does not assert that the finite delayed matrix equals the original capped matrix. After the relevant official step, the cycle bit is identically 1 or the stay bit is identically 1 on any prescribed finite window after taking a sufficiently large cap. This recovers the [exact Hankel targets](../lean/ATG/Targets.lean) in their respective formulations.

**Limitation.** The verification here is on paper with a finite arithmetic replay. The trit estimate relies on [Tao's positive renewal majorant](https://arxiv.org/pdf/1909.03562v7#page=35). No Lean theorem for (1) or (2) is claimed. A planted exception at 5 illustrates why the missing summability is a real condition. Its two positive-density colors satisfy the same argument above any fixed cutoff. For use of (3) with such a defect the stopped comparisons in (4) remain above the cutoff if the interval is at least as far from zero as its length, as it is here. Indeed the retained trajectories obey $T^i z\ge z/2^i$ for $i\le(\log_2 B)/2$. The rare color at the planted exception 3 consists only of 3 times powers of two and has no such lower density. The signed and shifted controls in the replay test only finite mechanics.
