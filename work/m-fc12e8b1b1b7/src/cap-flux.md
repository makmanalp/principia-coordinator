# Summing changes in adaptive caps

**Paper result.** The caps can grow with the sampled octave, even at the linear choice $L_k=3\cdot2^k$. After a delay of $\lfloor k/4\rfloor$ steps, the total of the fractions reclassified from cap $L_k$ to cap $L_{k+1}$ is finite. This permits an upper test on a single comparison graph per scale with a loss summable over all scales. The remaining graph inequality is open.

[Transport estimate and official implications](local-transport.md) · [First cut construction](cut-flow.md) · [Replay](checks/cap_flux.py) · [Data](evidence/cap_flux.json) · [Handoff](handoffs/cap-flux.json)

## 1. A positive integral of octave means

Use the notation of [the transport argument](local-transport.md#1-target-and-definitions). For $g$ invariant on the internal edges of $[1,L]$ with $0\le g\le1$, write $D_g(v)$ for its mean on $[2^v,2^{v+1})$. Extend arbitrarily in $[0,1]$ outside the cap. We use the [local mean identity (3)](local-transport.md#2-a-uniform-local-mean-identity) with $u=h=1$, also [the renewal identity (6)](../atg/linear-anchors.md#6-repetition-and-a-cap-of-3x-for-the-relative-error-test). For increments $\Delta=-1,\gamma-1$ of equal probability, $\gamma=\log_2 3$, this gives
$$
 D_g(v)=\mathbb E D_g(v+\Delta)+O_A(v^{-A}+2^v/L). \tag{1}
$$

Let $S_j$ be the sum of $j$ independent such increments, $\tau$ the first $j\ge1$ with $S_j<0$, and $H=-S_\tau$. Thus $0<H\le1$ and $\Pr(H=1)\ge1/2$. With $\rho=(1+\sqrt3)/(2\sqrt2)<1$, one has $\Pr(\tau>j)\le\mathbb E 2^{S_j/2}=\rho^j$. Telescope (1) from $v$ until $\tau$. Before stopping every level is at least $v$. By boundedness cap errors can be limited to $O(\min(1,2^{v+S_j}/L))$. Their expected sum is at most $O(\sqrt{2^v/L}/(1-\rho))$. The other errors total $O_A(v^{-A}\mathbb E\tau)$. Thus
$$
 D_g(v)=\mathbb E D_g(v-H)+O_A(v^{-A}+\sqrt{2^v/L}).
$$

Define the nonnegative linear functional
$$
 \mathcal F_v(g)=\mathbb E\int_{v-H}^v D_g(w)\,dw.
$$
It is bounded by 1 and is absolutely continuous in $v$. Its derivative almost everywhere is $D_g(v)-\mathbb E D_g(v-H)$ by translation of bounded integrals. Hence, for large $v\le w$ and $A>1$,
$$
 |\mathcal F_w(g)-\mathcal F_v(g)|
  \ll_A v^{1-A}+\sqrt{2^w/L}. \tag{2}
$$
Also
$$
 D_g(v)\le12\big(\mathcal F_v(g)+\mathcal F_{v+1}(g)\big). \tag{3}
$$
Each integer of the octave at $v$ occurs in the octaves at $z\in[v-1,v+1]$ for a set of $z$ of length 1. Their denominators are at most $3\cdot 2^v$, while the denominator at $v$ is at least $2^{v-1}$. This gives the bound $6\int_{v-1}^{v+1}D_g(z)dz$. The atom $H=1$ supplies (3). Positivity is why we stop at a strictly descending level instead of integrating the original recurrence with opposite signs.

## 2. Changing the cap at a delayed date

Write $X=2^k$, $d_k=\lfloor k/4\rfloor$. Uniformly for $L\ge3X$ and $g$ as above, for all fixed $A>0$,
$$
 \mathop{\rm Avg}_{X\le x<2X} g(T^{d_k}x)
 \le C\,\mathcal F_{k/2}(g)+O_A(k^{-A}). \tag{4}
$$
Indeed repeat [the delay shortening in §3](local-transport.md#3-shortening-the-delay-and-transporting-the-mean) on the whole octave. Except for $O_A(k^{-A})$ of the inputs one can replace $d_k$ by $r=\lceil C_A\log_2 k\rceil$. The retained parity words have $s\le0.55r$ odd departures. Conditional on each word the values are $3^s j+c$ with $j\in[2^{k-r},2^{k-r+1})$ and $0\le c<2\cdot3^s$. By [the short progression estimate (4)](local-transport.md#2-a-uniform-local-mean-identity), its mean is $D_g(w)+O_A(k^{-A})$ at $w=k-r+\gamma s$. Take $C_A$ so large that $2^w/L\le k^{-2A-4}$. Apply (3) at $w$, then (2) with exponent $A+2$ between $k/2$ and $w$ or $w+1$. Average over the retained words to get (4).

Now let $k_i$ be **any** strictly increasing sequence of sufficiently large integers. For the stay bit use $M_L=1-b_L$, and for the cycle bit $M_L=c_L$. These functions are nonincreasing in $L$ pointwise, with the exit convention above $L$. For the cycle bit the event “a nontrivial cycle is reached without exiting” can only grow with the cap. Both $M_L$ are internally invariant.

For $h_i=M_{L_{k_i}}-M_{L_{k_{i+1}}}$, (4) shows
$$
 p_{k_i,k_{i+1}}\le C\mathcal F_{v_i}(h_i)+O(k_i^{-3}),\qquad v_i=k_i/2,
$$
where $p$ is the fraction in [the transport theorem](local-transport.md#1-target-and-definitions). Positivity, linearity and telescoping give
$$
 \sum_{i=1}^{n}\mathcal F_{v_i}(h_i)
 \le 1+\sum_{i=2}^{n}
  |\mathcal F_{v_i}(M_{L_{k_i}})-\mathcal F_{v_{i-1}}(M_{L_{k_i}})|.
$$
By (2) each summand is $O(v_{i-1}^{-2}+2^{-k_i/4})$. Therefore
$$
 \boxed{\qquad \sum_i p_{k_i,k_{i+1}}<\infty.\qquad} \tag{5}
$$

**Agreement in mean with the true bit.** Put $M_\infty=\lim_{L\to\infty}M_L$. For the stay test it records unboundedness. For the cycle test it records avoidance of every eventual nontrivial cycle. The difference $M_{L_k}-M_\infty$ is nonnegative and internally invariant. Apply (4) to it. By (2), for any large fixed $v$ the right side is bounded by
$$
 C\mathcal F_v(M_{L_k}-M_\infty)+O(v^{-2})+o(1).
$$
The first term tends to zero by pointwise convergence on a fixed finite interval. Let $v$ increase. Since $M_\infty$ is invariant everywhere, the mean absolute difference between $g_k$ and the corresponding true bit on the octave tends to zero. This supplies no unproved rate on the maximum of an individual trajectory.

## 3. Adaptive cut comparison with losses on selected scales

Use the lower octave $[X,2X)$ and upper octave $[2X,4X)$. Build the same copied-column comparison graphs as in [the cut construction, §3](cut-flow.md#3-a-constant-contraction-suffices-with-no-pair-law), now with the following precise changes.

1. The lower label is $g_k(y)=f_{L_k}(T^{d_k}y)$. Map each integer of its full window to its delayed endpoint. Fold endpoints by any paths internal to the cap $L_k$ or by other certified equalities of this actual bit. All delayed endpoints above the cap have the same known exit bit. The lower graph $Q_k$ is made from its width-16 comparisons normalized by $XN$. Retaining the original starts as separate vertices is allowed.
2. For each upper start $z\in[2X,4X+2N-2]$, run until the first $t\le\lfloor k/2\rfloor$ with $T^t z<2X$. Project to $y=T^t z\in[X,2X)$, then use the vertex of $y$ in the lower graph. Omit starts with no such $t$. In the upper graph $G_k$, omit comparisons touching those starts and give every other comparison weight $1/(4XN)$. The projection uses no information about the upper bit.
3. The upper bit is $g_{k+1}(z)=f_{L_{k+1}}(T^{d_{k+1}}z)$. The actual instance used in each graph comparison is therefore a **different** finite problem. Even the minimal schedule $L_k=3X$ is permitted.

**Cost of this projection.** Timeouts have exponentially small fraction in $k$ since $T^{\lfloor k/2\rfloor} z<2X$ for all large $k$ when the odd count is at most $0.55\lfloor k/2\rfloor$. Discard also those $z$ with any outside visit above $L_k$ at dates $d_k$ through $\lfloor k/2\rfloor+d_{k+1}$. Their fraction is exponentially small by a union of binomial tails as in [delay shortening](local-transport.md#3-shortening-the-delay-and-transporting-the-mean). Both assertions may be counted over the larger union of two full octaves $[2X,8X)$. The relevant times are below $k$, so all parity periods are available. In particular earlier excursions, even before $d_k$, are allowed.

On every remaining start, invariance gives
$$
 g_k(y)=f_{L_k}(T^{t+d_k}z)=f_{L_k}(T^{d_{k+1}}z).
$$
The fraction where the latter differs from $g_{k+1}(z)$ is summable in $k$ by (4) and (5) on the two larger octaves. For clarity, (4) holds unchanged up to constants on $[2X,4X)$ and $[4X,8X)$ with date $d_{k+1}$, cap $L_k$ and the same reference $v=k/2$. In its proof the location has increased by at most two binary digits, the delayed date differs from a quarter of the octave exponent by at most one, and the shortened scale $w$ still satisfies $2^w/L_k\ll_A k^{-2A-4}$. This fixed change in starting interval does not assume that cap losses transfer unchanged under doubling.

Denote by $S_k$ the cut of lower vertices with bit 1. Every exceptional upper integer occurs at most $2N$ times as a representative and $2N$ times as an ordinary column entry. Thus
$$
 E_k=Q_k(S_k),\qquad
 E_{k+1}\le G_k(S_k)+r_k,\qquad \sum_k r_k<\infty. \tag{6}
$$
The bound is for the **actual** delayed squared errors. The label exceptions in its proof do not need to be removed from the computed graph.

**Open upper estimate.** It suffices to construct, for every large $k$, numbers $0\le\alpha_k\le1$ and $e_k\ge0$ with
$$
 \begin{split}
 G_k(S)&\le(1-\alpha_k)Q_k(S)+e_k
                   \quad\text{for all quotient cuts }S,\\
 \sum_k e_k&<\infty,\qquad
 \sum_{k=K}^{2K}\alpha_k\gg \sqrt K\quad(K=4^i,\ i\text{ large}).
 \end{split}\tag{7}
$$
For example take a factor $1-c/\sqrt k$ at every large scale, or a fixed factor below 1 just at **square indices** $k$ with nonexpansion elsewhere. Other certified restrictions on the cuts can be imposed as long as $S_k$ is included. One may use the path or spectral certificates of [the earlier upper construction](cut-flow.md#4-a-polynomially-smaller-graph-and-sparse-corrections) after dropping a summable mass of demands.

Equations (6) and (7) imply $\sum_k\alpha_k E_k<\infty$ by telescoping. Choose $k_i$ in each displayed block minimizing $E_k$ among indices with $\alpha_k>0$. Then $\sqrt{k_i} E_{k_i}\ll\sum_{k=K}^{2K}\alpha_k E_k$. The sequence has consecutive ratios in $[2,8]$. Therefore [the transport theorem, (2)](local-transport.md#1-target-and-definitions) gives `noDivergentOrbit` using the stay bit or `noNontrivialCycle` using the cycle bit. The two constructions can use independent schedules. Thus (7) would give the corresponding [exact rank targets](../lean/ATG/Targets.lean) after the official step. It does not by itself furnish the generic determinant tolerance on the original undelayed matrix.

**Precision and cost.** The intermediate matrix at each scale has rank at most $N/16$, $b=0$ and zero divisible correction for every $q$. The generic target $\eta\le N^{1/3}/2$ corresponds to $E\le N^{2/3}/(4XN)$ on the original matrix. The proof here changes the target by controlling the specific transition from one copied error to the next. Computing the two delayed endpoint lists and projection clocks takes $O(Xk)$ arithmetic steps, plus $O(L_k)$ work if the entire lower cap graph is materialized. With $L_k=3X$ this is linear apart from the clocks. Computing the weighted graphs takes $O(16X)$ via the representative multiplicities. Checking the worst cut can be expensive on a large quotient. The remaining issue is a uniform construction of (7), not the validity of a fixed-size graph test.

## 4. Replay and failure modes

Run `python rigidity/checks/cap_flux.py --check`. The replay counts all first descending words through 24 steps by the integer test $3^j<2^i$, where $j$ counts upward choices. It also evaluates (6) directly at $k=11,12,13$. The following numbers are for $k=13$, with common denominator $4XN=8{,}388{,}608$ on the error columns. The first two rows use $L_k=3X$. The two plant rows use an uncapped bit with one deliberately omitted transition. The last rows are stress tests on other dynamics.

| Bit | Lower squared error scaled by four | Upper squared error | Projected error | Upper starts with a cap change | Actual unequal projected starts among those timed in |
|---|---:|---:|---:|---:|---:|
| $+1$ stay | 3666104 | 3649132 | 2310917 | 3765 | 2329 |
| $+1$ cycle | 0 | 0 | 0 | 0 | 0 |
| $+1$ avoid 3 | 1920 | 960 | 736 | 0 | 0 |
| $+1$ avoid 5 | 737584 | 738626 | 449708 | 0 | 0 |
| $-1$ cycle | 3452412 | 3429873 | 2170892 | 2590 | 1655 |
| $+5$ cycle | 3879528 | 3907769 | 2483248 | 3105 | 1871 |

At these modest sizes the major exceptional terms are quite large. The $+1$ projection omits 3243 starts and its conservative internal-path test flags 9013 starts in the finite-cap cases. These categories overlap. The table tests the cut of actual labels and the comparison accounting, and supplies no asymptotic bound for (7). The positive-shift label avoiding 5 has two positive-density classes because 5 and 21 have disjoint hitting sets. It can pass isolated projected contraction tests while failing the required series bound. The label avoiding 3 has only one zero per octave. A strategy that ignores all low-target edges must distinguish these cases before it can give the needed upper.
