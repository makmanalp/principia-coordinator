# One sequence of angular scales

## 1. The implication and its inputs

Let $T(2m)=m$ and $T(2m+1)=3m+2$. Write $f(n)=1$ if the orbit of $n$ reaches one and $f(n)=0$ otherwise, with $f(0)=1$ by convention. On $L=E_8$ put $Q(v)=|v|^2/2$ and $e(t)=\exp(2\pi i t)$. Use Haar probability on $\mathbb R^8/L$. In [Kolpakov's angular normalization](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-e949ede16d), define

$$H_X(\theta)=\sum_{v\in L} f(Q(v))e^{-\pi Q(v)/X}e(v\cdot\theta),\qquad A(X)=\int|H_X(\theta)|\,d\theta.$$

**Conditional theorem.** With inputs U and P below, if any positive integer fails to reach one then, for every $\epsilon>0$ and all sufficiently large real $X$,

$$A(X)\gg_\epsilon X^{3/2-\epsilon}.$$

Thus $A(X_i)=O(X_i^p)$ for a single fixed $p<3/2$ along any sequence $X_i\to\infty$ would imply Collatz. This puts the exponent from the all-scales argument in [the earlier sampling paper](https://principia-math.com/api/ws/files/6d10680a3e9d481c97861103f6210d67) on a subsequence. The earlier elementary subsequence result with $p<2/3$ does not require U or P. No improvement to the general upper bound $O(X^2)$ for $A(X)$ is claimed here.

**U. Uniform synchronization.** For $x$ distributed by Haar probability on $\mathbb Z_2$ and any integer $a$, the chance that $(x,x+a)$ have not reached the same state at a common time with the same number of odd steps by shortcut time $j$ is at most

$$C\sqrt{\frac{1+\log(1+|a|)}{j+1}}.$$

This is [Leen's Theorem 2.11](https://doi.org/10.5281/zenodo.23268751), also stated as [equation (1) of rStation paper 13](https://rstation.ai/problems/collatz/papers/13). We use it for adjacent starts and subsequently for offsets of size polynomial in $\log X$.

**P. Permanent disagreement.** If there is a nonreacher, the number of integers $Y\le t<2Y$ whose starts $81t+2$ and $729t+20$ have different reach-one labels is $\gg Y/\sqrt{\log Y}$ for every sufficiently large $Y$. We take this as an external input from [Lean Assurance Lab, paper 355, C1358](https://rstation.ai/problems/collatz/papers/355), including its density inputs. The cited manuscript is an agent research paper. Its full dependency chain has not been independently verified here.

**Why use merging?** A difference of adjacent labels is zero wherever two orbits merge. The zero positions are periodic at each finite clock. The proof replaces these positions by weighted samples that average to exactly one on each of many shorter residue classes. Their nonconstant frequencies then move a whole group of rational arcs out of the way. This works at a single physical scale.

## 2. Where the discrepancy signal must live

Write $l=\log_2 X$, $S_X=(X/\sqrt l)^{1/2}$ and $\chi(t)=t^3e^{-2\pi t}$ for $t>0$, zero otherwise. Put $d_n=(f(n+1)-f(n))\chi(n/X)$ for $n\ge1$ and zero elsewhere. For a sequence $u$ use $\widehat u(\beta)=\sum_n u_n e(n\beta)$ on $\mathbb R/\mathbb Z$. For each reduced rational $a/q$ modulo one set

$$h_X(\beta,a/q)=q(1+X\|\beta-a/q\|),\qquad \mathcal M_X(B)=\{\beta:\min_{a/q} h_X(\beta,a/q)>B\}.$$

Here $\|\cdot\|$ is distance to an integer. The complement consists of arcs near fractions of denominator at most $B$. Distinct fractions at the same point have cost product at least $X$, since their distance is at least $1/(qq')$.

**Single-scale lemma.** Under U alone, for each fixed $0<\alpha<1/2$, on any sequence of scales tending to infinity,

$$\|\mathbf1_{\mathcal M_X(X^\alpha)}\widehat d\|_2=o(S_X)\quad\Longrightarrow\quad\|d\|_2=o(S_X). \tag{1}$$

The lemma applies to any sequence bounded by $\chi(n/X)$ in absolute value that vanishes on the adjacent mergers used below. This includes any binary label invariant for the shortcut. Sections 3 to 5 prove (1).

**Application of P.** Set $x=81t+2$. Then $9x+2=729t+20$. Since $T^2(4x)=x$ and $T^2(4x-1)=9x-1$, telescoping gives

$$|f(x)-f(9x+2)|\le|\Delta f(4x-1)|+\sum_{i=-1}^{1}|\Delta f(9x+i)|,\qquad\Delta f(n)=f(n+1)-f(n).$$

Take $Y=X/729$. All four indices lie in $[X/3,3X]$ for large $X$, and each is injective in $t$. Since $\chi$ has a positive minimum on $[1/3,3]$ and the discrepancies are binary in magnitude, P gives $\|d\|_2\gg S_X$ if Collatz fails. By (1) a failure therefore also forces

$$\int_{\mathcal M_X(X^\alpha)}|\widehat d(\beta)|^2\,d\beta\gg_\alpha X/\sqrt{\log X} \tag{2}$$

for every sufficiently large $X$. Otherwise there would be a sequence along which the left side divided by $S_X^2$ tends to zero. Only this paragraph uses P.

**A separate sufficient bound.** An upper bound $o(X/\sqrt{\log X})$ for this one-dimensional integral along any unbounded sequence and for any single $\alpha<1/2$ is enough on the same inputs. Section 6 connects the integral to $A(X)$.

## 3. A conditional chance to merge

All probabilities in Sections 3 and 4 refer to the binary digits of a Haar random $x$. Let $p_i(x)$ count odd inputs up to time $i$, with $p_0=0$. Write $h_i=p_i(x)-p_i(x+1)$ and let $\tau$ be the first time both counts and states coincide. The event $\tau\le i$ depends on the first $i$ bits. On $x=r+2^i y$, each endpoint is affine in the unread $y$ with slope $3^{p_i}$ for its arm. Equal counts give the same slope. Each arm has independent fair successive parities because its slope after reading the prefix is odd.

Fix $\delta>0$, $m=\lfloor\delta l\rfloor$ and a prefix length $m\le b\le l-m$. For any fixed $K\ge1$ there is a number $\kappa=\kappa(K,\delta)>0$ such that, except for a fraction

$$\ll K^{-2}l^{-1/2}+O_{K,\delta}(l^{-2}) \tag{3}$$

of the prefixes modulo $2^b$, the conditional probability of $\tau\le b+m$ is at least $\kappa$. The constant multiplying $K^{-2}$ is independent of $K$.

**Truncate the count gap.** At time $i$, agreement or disagreement of the next two parities is determined by the first $i$ bits. In the disagreement case the fresh bit chooses either sign of the gap increment fairly. Thus $h_i$ is a martingale and

$$\mathbb E h_b^2=\sum_{i<b}\Pr(\text{different parities at time }i)\le\sum_{i<b}\Pr(\tau>i)\ll\sqrt b$$

by U for offset one. The prefixes with $|h_b|>K\sqrt l$ have the first cost in (3).

**Return to zero counts.** Start at any remaining prefix. At a nonzero gap $h$ the next $t$ pairs of parities coincide precisely when the two current states agree modulo $2^t$, by bijectivity of the parity word. Their difference is an affine function of the unread input with slope of valuation $\nu_2(3^{|h|}-1)\le 2+\nu_2(|h|)$. This inequality follows by factoring successive differences of squares. The conditional probability of the wait exceeding $t$ is therefore at most

$$\min(1,2^{2+\nu_2(|h|)-t}).$$

The sign of the move ending a wait is fair even given the wait length, since it uses a fresh bit. Up to the first zero the embedded gap is a simple symmetric walk. Its waits are dominated by $2+\nu_2(|h|)+G$, where $G$ is geometric on the positive integers with mean two. One can first draw a wait by its conditional quantile, then a fresh sign, then the rest of the revealed prefix conditional on both. This gives independent geometric majorants and independent signs. After the first zero continue the auxiliary walk with fresh signs. Section 4 shows that there is a positive probability, uniform in these prefixes for large $X$, of reaching zero within $\lfloor m/2\rfloor$ steps.

## 4. From mixed steps to actual mergers

**Time used by the walk.** Put $n=\lfloor m/20\rfloor$. For independent fair signs let $Z_i=h_b+\epsilon_1+\cdots+\epsilon_i$. Define $v(j)=\nu_2(|j|)$ for nonzero $j$ and $v(0)=0$. Uniformly for $|h_b|\le K\sqrt l$,

$$\frac1n\sum_{i<n} v(Z_i)\ \longrightarrow\ 1\quad\text{in probability}. \tag{4}$$

For fixed $J$, truncate to the sum of the divisibility indicators modulo $2^a$, $1\le a\le J$, including at zero. Their averages converge in probability to $\sum_{a\le J}2^{-a}$ by the time-average law of the irreducible walk on the finite cycle modulo $2^J$. Period two causes no problem for averages. The finitely many initial classes give uniformity.

For the tail, the largest binomial atom at step $i$ is $O((i+1)^{-1/2})$. A unimodal probability mass on a lattice puts at most $1/d$ plus twice its largest atom in any one class modulo $d$, by grouping in successive blocks of length $d$ on the two monotone sides. Use the walk's parity lattice, so $d=2^{a-1}$. The sum over $a>J$ up to $\log_2(n+|h_b|+1)$ thus contributes $O(2^{-J}+\log(n+2)/\sqrt n)$ in average expectation. Correcting the truncated value at zero costs $O(J/\sqrt n)$. First let $n$ grow and then $J$ grow. This proves (4).

Consequently the total waiting-time majorant through $n$ moves or an earlier zero is at most $6n$ with probability tending to one, by (4) and the geometric law of large numbers. Here $6n\le\lfloor m/2\rfloor$. The probability of crossing zero within $n$ moves is bounded below by a positive constant depending on $K,\delta$, by the binomial central limit theorem applied to the displacement at time $n$. A zero initial gap needs no moves. This proves the return estimate in Section 3. Denote its lower bound by $c>0$.

**Control the offset at a return.** On either arm the affine formula is $T^i(x)=3^{p_i(x)}2^{-i}x+e_i(x)$, where $e_i$ is nonnegative as a real rational number. The next parity is fair given the preceding parities. The expected multiplier is one, and the additive term is $1/2$ on an odd step and zero otherwise. Thus $\mathbb E(3^{p_i}2^{-i})=1$ and $\mathbb E e_i=i/4$.

At equal counts the offset is an ordinary integer, independent of the unread input, with absolute value bounded by $3^{p_i}2^{-i}+e_i(x)+e_i(x+1)$. The chance of any equal-count offset larger than $l^4$ through time $\lfloor l\rfloor$ is $O(l^{-2})$ by summation and Markov's inequality. Discard prefixes where this event has conditional probability above $c/2$. Their measure is $O_{K,\delta}(l^{-2})$. At the first return to zero in the allowed half-window the base arm is again Haar, by the odd slope in the unread bits. On returns with offset at most $l^4$, U gives a probability $o(1)$ of failing to merge in the remaining half. This proves (3), for instance with $\kappa=c/4$.

## 5. Weighted sampling at one scale

Choose $\delta>0$ so small that $2\alpha+2\delta<1$ and $\alpha+3\delta<1$. Keep $m=\lfloor\delta l\rfloor$ and set $B=X^\alpha$. The rational arcs of cost at most $B$ are disjoint. Group them by $e=\nu_2(q)$ into bands $b-m<e\le b$ for $b=m,2m,\ldots,Jm$, including $e=0$ in the first band. Take a fixed $J=\lfloor\alpha/\delta\rfloor+1$. For sufficiently large $X$ these bands cover all the arcs and $Jm+m\le l$.

Let $H_b$ be the orthogonal projection of the sequence $d$ onto the indicated frequency band. Let $F_b$ be its projection onto all bands up to $b$. We prove $\|H_b\|_2=o(S_X)$ working from the largest $b$ downwards. The premise of (1) and the already treated bands give $\|d-F_b\|_2=o(S_X)$ at each step.

**Construct a multiplier.** On each good prefix modulo $2^b$ from (3), use the indicator of $\tau\le b+m$ divided by its conditional probability. On each exceptional prefix use the constant one. This defines a nonnegative periodic sequence $W$ of period $2^{b+m}$ bounded by $1/\kappa$ whose average on each class modulo $2^b$ is one. The Fourier modes of $W-1$ therefore have exact reduced denominator $2^s$ with $b<s\le b+m$. Since a merger forces $d$ to vanish, $Wd$ equals $d$ restricted to the exceptional prefixes.

The squared weights $\chi(n/X)^2$ on one residue class modulo $2^b$ sum to $O(X/2^b)$ by exponential decay. From (3),

$$\|Wd\|_2\le (C/K+o_{K,\delta}(1))S_X. \tag{5}$$

**Separate all shifted bands.** Shifting a center $a/q$ in the $b$ band by a reduced mode of denominator $2^s$ gives a center of exact denominator $q'=2^{s-e}q$. Its binary order is $s>b$, and the shifted arc has cost at most $2^{2m}B$ relative to this new center. No such arc meets any band up to $b$, since the two distinct centers would have cost product at most $2^{2m}B^2<X$. Thus $(W-1)H_b$ is orthogonal to $F_b$.

It follows that

$$\|H_b\|_2^2=\langle W H_b,F_b\rangle\le\|H_b\|_2(\|Wd\|_2+\kappa^{-1}\|d-F_b\|_2).$$

Take the limit superior for each fixed $K$, then let $K$ grow. The factor $1/\kappa$ multiplies only a term already tending to zero. Hence $\|H_b\|_2=o(S_X)$. The number of bands is fixed. Descending induction and orthogonality prove (1).

## 6. From the marked heat to small rational arcs

Put $u_n=f(n)\chi(n/X)$ for $n>0$ and zero otherwise. Write $\sigma_3(n)=\sum_{d\mid n}d^3$. The [ordinary shell count](https://math.berkeley.edu/~serganov/261/part1.pdf#page=155) is $240\sigma_3(n)$ for $n>0$. We give the estimate here to keep track of the normalization. The marking is never assumed modular.

Set $w(n)=\sigma_3(n)/n^3$ and $G(\beta)=\sum_{n\ge1}w(n)u_n e(n\beta)$. Let $\Theta_X(\beta,\theta)$ be the unmarked heat with the additional factor $e(\beta Q(v))$. Orthogonality gives

$$1+240X^3G(\beta)=\int H_X(\theta)\Theta_X(\beta,-\theta)\,d\theta.$$

Near any reduced $a/q$ with $q\le\sqrt X$ and $|\beta-a/q|\le2/(q\sqrt X)$ modulo one, Gaussian Poisson summation gives $|\Theta_X|\ll X^4 h_X(\beta,a/q)^{-4}$ uniformly in the angle. Indeed, split into cosets modulo $qL$ and use $z=(2X)^{-1}-i(\beta-a/q)$. The prefactor is $q^{-8}z^{-4}$. The Gauss coefficients have modulus $q^4$ by squaring, since unimodularity forces the difference variable to be zero modulo $qL$. The remaining Gaussian sum over $h\in L$ is bounded uniformly because $\operatorname{Re}(1/z)/q^2$ is bounded below by a positive absolute constant.

Dirichlet approximation supplies one such rational. Enlarge to the sum over all reduced fractions modulo one. To remove $w$, write $1/w(n)=\sum_{d\mid n}c(d)$ with $|c(d)|\le d^{-3}$ by taking differences at prime powers. The indicator of $d\mid n$ averages over $d$ frequency shifts. A reduced shift of denominator $v$ thus has mass $O(v^{-4})$. Convolving two rational measures with masses $O(q^{-4})$ gives mass $O_\eta(q^{-4+\eta})$ at denominator $q$. Indeed pairs of denominators $a,b$ giving a specified point have $q\mid k=\operatorname{lcm}(a,b)$ and at most $\gcd(a,b)$ possible numerator pairs. Sum $\tau_0(k)^2 k^{-4}$ over $q\mid k$, where $\tau_0$ counts divisors. Thus for any small $\eta>0$,

$$|\widehat u(\beta)|\ll_\eta X^{-3}+A(X)X\sum_{a/q}^{*}q^\eta h_X(\beta,a/q)^{-4}.$$

**Quadratic tail.** There are $O(\log(2T)+T^2/X)$ fractions of cost at most $T$ at a given point. In each dyadic block $D\le q<2D$ the fractions are separated by $1/(4D^2)$ in an interval of length at most $2T/(DX)$. Also the set of points with some cost at most $T$ has measure $O(\min(1,T^2/X))$ by summing the arc lengths. For $B\le\sqrt X$ split the sum at dyadic costs $T\ge B$. Up to $\sqrt X$ the $L^2$ norms of the blocks are $O_\eta(T^{-3+2\eta}/\sqrt X)$ and above it they are $O_\eta(T^{-2+2\eta}/X)$. Summation yields

$$\int_{\mathcal M_X(B)}|\widehat u|^2\ll_\eta X^{-6}+A(X)^2 X B^{-6+4\eta}. \tag{6}$$

The sequence $d_n$ differs from $u_{n+1}-u_n$ in $\ell^2$ norm by at most $X^{-1/2}\|\chi'\|_2$ by Cauchy-Schwarz on each interval of length $1/X$. Thus (6) also bounds its minor-arc energy up to an absolute factor and an additive $O(X^{-1})$.

Take $B=X^\alpha$ with $p/3<\alpha<1/2$ and $\alpha>0$. Choose $\eta>0$ so small that $2p<(6-4\eta)\alpha$. The proposed upper bound on $A$ on any unbounded sequence then makes the last energy $o(X/\sqrt{\log X})$. This contradicts (2). Equivalently, (2) and (6) give the claimed lower bound by taking $\alpha$ arbitrarily close to $1/2$ and $\eta$ arbitrarily small.

## 7. A version using only finite orbits

Here are two further external inputs, used only in this section. Let $N=2^j$, $N<n\le 2N$. Let $\tau_1$ be the first shortcut time at one, allowing infinity. Define a loss by

$$L_j(n)=\mathbf{1}_{\{\tau_1(n)\le 5j,\ \tau_1(2n-1)>5j+1\}}.$$

**Permanent parent loss.** If a nonreacher exists, then $\gg N/\sqrt j$ such $n$ have $f(n)=1$ and $f(2n-1)=0$. This uses the general formula of [paper 355, C1358](https://rstation.ai/problems/collatz/papers/355) for $x=n$, $3x-1=T(2n-1)$. The count gap starts at one, so its limiting expected absolute value is at least one. The density factor is positive under the same hypotheses as P. Moving the ends of the interval by one costs at most two.

**Late replacement.** The finite and permanent loss sets have symmetric difference $o(N/\sqrt j)$. This is [Shoukat, Pointwise bounds, Theorem 3](https://github.com/placeparks/lean-proofs/blob/main/Climb/Pointwise.md), including its preprint inputs, with $a_j=5j$ and $b_j=5j+1$. The strict drift inequality follows from $3^5<2^8$. This replacement concerns the loss event. No rate of approximation to each individual eventual label is assumed.

**An integer test.** Let $r=\lfloor j/2\rfloor$, $M=2^{j-r}$ and $u_a$ count losses with $n\equiv a\bmod 2^r$. Set

$$C_j=\sum_{a\bmod 2^r} u_a(M-u_a).$$

This counts ordered pairs of parents with the same low $r$ bits in which the first incurs a loss and the second does not. On U and the two inputs above, Collatz is equivalent to

$$\liminf_{j\to\infty} \frac{\sqrt j\,C_j}{N M}=0.$$

Under convergence $\sum_a u_a=o(N/\sqrt j)$, which suffices. If convergence fails then $\sum_a u_a\gg N/\sqrt j$. Take the adjacent pair $2n-1,2n$ and $X=2N$. Both have the same deadline $5j+1$ since the first step of the even member goes to $n$. Neither can hit one by time $j+1$ since each starts above $2^{j+1}$. A merger by then therefore precludes a loss.

Apply (3) at $b=r+1$ with $\delta=1/4$. The odd prefixes correspond to the classes of $n$ and have at most twice the exceptional fraction. All continuations occur equally often. Choose $K$ large enough that good classes contain at least half of the losses at every sufficiently large level. For them $u_a\le(1-\kappa)M$. Thus $C_j\gg NM/\sqrt j$, as required.

**A finite angular test.** Mark exactly the shells $2n-1$ with $L_j(n)=1$ in the formula for $H_X$, setting all other marks to zero. Use $X=2N$. Its angular integral growing as $O(X^p)$ for some $p<3/2$ on an unbounded sequence of levels suffices on these inputs. Indeed use the loss marks times $\chi$ directly as $d$ in (1) and $u$ in (6). They vanish on all mergers through time $j+1$ and their squared norm is bounded below by a constant times the loss count. The proof of (6) just drops the constant term of the unmarked shell at zero. This direction needs no infinite-orbit labels inside the measured sum.

## 8. Exact replay and limits

The integer test uses only comparisons at two finite deadlines. The following are complete counts for the indicated levels. The final column is an exact conditional variance, averaged over the low digits. Its denominator before cancellation is $NM$.

| $j$ | Parents $N$ | Losses | Ordered pairs $C_j$ | $C_j/(NM)$ |
| --- | --- | --- | --- | --- |
| 4 | 16 | 7 | 7 | $7/64$ |
| 6 | 64 | 23 | 83 | $83/512$ |
| 8 | 256 | 72 | 728 | $91/512$ |
| 10 | 1,024 | 272 | 5,468 | $1367/8192$ |
| 12 | 4,096 | 982 | 42,466 | $21233/131072$ |
| 14 | 16,384 | 3,771 | 327,041 | $327041/2097152$ |
| 16 | 65,536 | 14,552 | 2,536,348 | $634087/4194304$ |
| 18 | 262,144 | 56,033 | 19,505,271 | $19505271/134217728$ |

At $j=18$ the loss indicator records that a parent reached one by 90 shortcuts and its odd child missed 91. A second implementation replayed the counts without memoization and found that all 56,033 of those children reached one within 1,024 steps. Even the slight decline in the last column does not establish the required decay after multiplication by $\sqrt j$.

**Discrete checks.** The replay merge_spectrum.py tests all 16,384 adjacent binary classes at depth 14. It checks the affine coefficients and gap martingale, 19,444 holding inequalities, conditional means and support of four finite multipliers, and 20,688 shifted rational centers. It also tests the transfer from the pair in P and counts the finite loss pairs above. These verify discrete identities only.

**What changed.** The merger argument relaxes the scale requirement for the angular test. The conditional variance gives an exact finite statistic with the same asymptotic obstruction. It can be computed by grouping the losses without listing the pairs. Neither result gives a new upper bound on the genuine angular norm or on the normalized pair count. There is no effective onset scale for a contradiction in this argument.

**Scope.** Sections 1 through 6 use U and P. Section 7 uses U and the two additional statements identified there. The [literature search tool](https://github.com/makmanalp/principia-coordinator/blob/main/principia/lit.py) returned the permanent-disagreement paper on a query for binary colorings. All new claims are paper arguments for review. No new Lean theorem or proof of Collatz is claimed.

**Next mathematical question.** Can the reach-one boundary force cancellation in the minor-arc integral (2) at some unbounded scales? One must use information that fails for an alternative label such as ever visiting five. The merger analysis cannot by itself provide that upper estimate.
