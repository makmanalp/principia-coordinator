# A split lattice for the angular test

## 1. The result and the gap

Take $T(2m)=m$ and $T(2m+1)=3m+2$, where $m$ is a nonnegative integer. For $n\ge1$ let $f(n)$ be one if some iterate reaches one and zero otherwise. Set $f(0)=1$. Write $L=E_8$, $Q(v)=|v|^2/2$, $e(t)=\exp(2\pi i t)$. Integrate on $\mathbb R^8/L$ with Haar probability. The test at $y=1/(2X)$ in [Alexander Kolpakov's notation](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-e949ede16d) uses

$$H_X(\theta)=\sum_{v\in L} f(Q(v))e^{-\pi Q(v)/X}e(v\cdot\theta),\qquad A(X)=\int |H_X(\theta)|\,d\theta.$$

**Paper theorem.** Fix $p<12/7$. If $A(X)=O(X^p)$ on a sequence of scales $X\to\infty$, then at those scales there exists $\gamma>0$ independent of $X$ such that

$$\#\{X/3\le n\le3X:f(n)\ne f(n+1)\}\ll X^{1-\gamma}.\tag{1}$$

This claim needs no predecessor-density or synchronization result. It also holds with any binary $T$-invariant label on the positive integers. No estimate of the onset of (1) is intended.

**Three versions.** Sections 9 and 10 separate the required external inputs.

- If the angular bound holds at every sufficiently large dyadic $X$, then (1) implies Collatz by [Mazur's positive lower density theorem](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html).
- The same conclusion follows on any unbounded sequence if we assume the permanent disagreement result P stated in Section 9, including its own inputs. This version uses a recent research preprint.
- One can instead use finite sums at all large dyadic levels. At $X=2^j$ mark only arrivals within $5j$ shortcuts and include only shells up to $jX$. This uses two positive-density theorems.

**What changes.** The [previous angular estimate](https://principia-math.com/api/ws/files/066c9cc448b7c775ef0b8b485734de30) used a pointwise bound on an auxiliary theta series and yielded $p<3/2$ with more dynamical inputs. Here we average the exact phases. Two copies of $E_8$ and a hyperbolic plane produce an integral quadratic form of signature $(9,9)$. A uniform moment bound in one of the two angles is what improves the power. A direct construction then gives a quantitative form of the binary sampling argument.

**What remains.** Plancherel gives only $A(X)\ll X^2$. The upper bound with $p<12/7$ for the reach-one marking remains open. No universal convergence or Lean result is claimed.

## 2. Reading the label frequencies

Put $\chi(t)=t^3e^{-2\pi t}$ for $t>0$, zero otherwise. Let $u_n=f(n)\chi(n/X)$ on positive integers, zero elsewhere. Use $\widehat u(\beta)=\sum_n u_n e(n\beta)$ on the unit circle. For a reduced fraction $a/q$ modulo one write

$$h_X(\beta,a/q)=q(1+X\|\beta-a/q\|),\qquad \mathcal M(B)=\{\beta:h_X(\beta,a/q)>B\text{ for all }a/q\}.$$

The norm in this formula is distance to the nearest integer. We need to show that for some fixed $\alpha<1/2$ the integral of $|\widehat u|^2$ over $\mathcal M(X^\alpha)$ saves a power over $X$.

**First keep the divisor weight.** The [ordinary theta identity](https://arxiv.org/pdf/1910.05226#page=5) gives $240\sigma_3(n)$ vectors of energy $n\ge1$. Let $w(n)=\sigma_3(n)/n^3=\sum_{d\mid n}d^{-3}$ and $G(\beta)=\sum_{n\ge1}w(n)u_n e(n\beta)$. Write $\Theta_X(\beta,-\theta)$ for the sum defining $H_X(-\theta)$ with $f(Q(v))$ replaced by $e(\beta Q(v))$. Orthogonality gives

$$1+240X^3 G(\beta)=\int H_X(\theta)\Theta_X(\beta,-\theta)\,d\theta.\tag{2}$$

For $\beta=a/q+t/X$, set $z=(1/2-it)/X$ and $R=\sqrt X$. By splitting into residue classes modulo $qL$ and using Gaussian Poisson summation,

$$\Theta_X(\beta,-\theta)=\frac{\omega(a,q)}{q^4 z^4}\sum_{h\in L} e(-\bar a Q(h)/q)\exp\left(-\frac{\pi |h-q\theta|^2}{q^2 z}\right).\tag{3}$$

Here $\bar a$ is inverse to $a$ modulo $q$, with zero used modulo one. Translation by $\bar a h$ completes the square in the finite sum over $L/qL$. The remaining Gauss sum has modulus $q^4$ by squaring and summing first in one lattice variable. Unimodularity forces the difference variable to vanish modulo $qL$. This proves $|\omega|=1$, including for even moduli. Evenness makes all the phases well defined.

**Average over numerators.** Take $q\le R$, $|t|\le 2R/q$ and put $D\le q(1+|t|)<2D$. Then $D\ll R$, the prefactor in (3) is $O(X^4/D^4)$, and the Gaussian in absolute value is at most $e^{-c|h-q\theta|^2}$ for an absolute $c>0$. Set

$$M_{q,b}=\int |H_X(\theta)|\sum_{\substack{h\in L\\Q(h)\equiv b\bmod q}} e^{-c|h-q\theta|^2}\,d\theta.$$

Inserting (3) into (2), group terms by $b$ before taking absolute values. The coefficient of $e(-\bar a b/q)$ inside the common prefactor is independent of $a$ and has modulus at most $M_{q,b}$. In the squared integral from (2), discard the unit scalar, extend the sum over $\bar a$ to all residues and use finite Parseval. This gives

$$\sum_{a\bmod q}^{*}|1+240X^3G(a/q+t/X)|^2 \ll X^8 D^{-8}q\sum_{b\bmod q} M_{q,b}^2.\tag{4}$$

## 3. The split quadratic form

For a dyadic $S\ge1$ put

$$K_S(\theta,\phi)=\sum_{S\le q<2S}\ \sum_{\substack{h,j\in L\\ Q(h)\equiv Q(j)\bmod q}} \exp(-c(|h-q\theta|^2+|j-q\phi|^2)).$$

**Moment lemma.** For every $1<r<8$,

$$\sup_{S\ge1}\sup_\theta \int K_S(\theta,\phi)^r\,d\phi<\infty.\tag{5}$$

The proof occupies Sections 3 to 5. Uniformity in the first angle matters. It will let us use the full $L^1$ bound for the first copy of $H_X$.

**Encode an equality of residues by a null vector.** Put $F(h,j)=Q(h)-Q(j)$ with polar form $B$. On the Euclidean space $\mathbb R\oplus\mathbb R^{16}\oplus\mathbb R$ use the lattice and form

$$\Lambda_0=\mathbb Z\oplus L\oplus L\oplus\mathbb Z,\qquad \mathcal Q(q,v,m)=F(v)-qm.$$

The form has nine positive and nine negative directions. Its polar form is integral on $\Lambda_0$. For $z=(\theta,\phi)$ and $Y>0$ set

$$u_z(q,v,m)=(q,v-qz,m-B(z,v)+qF(z)),\qquad a_Y(q,v,m)=(q/Y,v,Ym).$$

Both preserve $\mathcal Q$. Also $u_z u_w=u_{z+w}$, $a_Y u_z a_Y^{-1}=u_{Yz}$, and $u_z$ preserves the lattice when $z\in L\oplus L$.

Each term of $K_S$ determines the lattice vector with $v=(h,j)$ and $m=F(v)/q$. Its image under $a_Su_z$ is

$$\left(q/S,v-qz,(S/q)F(v-qz)\right).\tag{6}$$

Consequently, terms with $|v-qz|\le T$ give distinct vectors of norm $O((1+T)^2)$ in the transformed lattice. We can bound these by the full count in a Euclidean ball, including vectors outside the cone. The Gaussian will sum any fixed polynomial growth in $T$.

**The geometric fact behind the exponent.** In the second angle alone a contracting direction can approach a fixed totally isotropic subspace only on a set of volume $O(t^8)$ at tolerance $t$. A subspace is totally isotropic if the form vanishes there identically. The fact uses the definiteness of the second $E_8$ block. It explains why we restrict $r$ to be strictly below eight.

## 4. Contraction on one subspace

Let $x$ range over a bounded fundamental cell of $L$ with probability volume. Set $g_M(x)=a_Mu_{(0,x)}$ for $M\ge1$. For a $k$-dimensional subspace $W$, let $J(g,W)$ be its Euclidean volume expansion under $g$, the norm of the image of a unit simple $k$-vector spanning $W$.

**Claim.** For $1<r<8$,

$$\lim_{M\to\infty}\ \sup_W\int J(g_M(x),W)^{-r}\,dx=0,\tag{7}$$

where $W$ ranges over all nonzero totally isotropic subspaces, of dimensions one through nine.

**The small values.** Write $e_0=(1,0,0)$ in block coordinates. On the exterior power the map $a_M$ expands or preserves all coordinate wedges without $e_0$. The norm of the projection of a unit simple vector onto those wedges is $\operatorname{dist}(e_0,U)$, where $U$ is its subspace. Indeed the squared projection is the determinant of the Gram matrix of an orthonormal basis after orthogonal projection to $e_0^\perp$, equal to $1-|P_Ue_0|^2$.

The maps $u_{(0,x)}$ and their inverses are bounded uniformly. Hence $J(g_M(x),W)<t$ implies

$$\operatorname{dist}(\ell(x),W)\ll t,\qquad
 \ell(x)=u_{(0,-x)}e_0=(1,(0,x),-Q(x)).$$

If this holds for $x,y$, their difference vector $\ell(x)-\ell(y)$ lies within $O(t)$ of $W$, has norm $O(|x-y|)$ on the cell, and has quadratic form $-|x-y|^2/2$. Subtract the value zero of the form on the nearby vector in $W$. Bilinearity gives $|x-y|^2\ll t|x-y|+t^2$. Thus $|x-y|\ll t$. The entire small-value set has measure $O(t^8)$, uniformly in $M,W$. In particular the integral of $J^{-r}$ on $J<t$ is $O_r(t^{8-r})$ by dyadic summation.

**Expansion almost everywhere.** The expanding exterior component consists of wedges containing the last coordinate and omitting $e_0$. It is nonzero on $u_{(0,x)}W$ unless that subspace contains $e_0$ or has zero last coordinate throughout. Indeed projecting away $e_0$ preserves dimension when the projection is injective, and then a nonzero last coordinate supplies such a wedge. Containment of $e_0$ happens at most once by the same difference argument with $t=0$. For any nonzero $(q,(h,j),m)\in W$ its transformed last coordinate before scaling is

$$m+x\cdot j-qQ(x).$$

It cannot vanish identically, since $q=j=m=0$ would force $Q(h)=0$ by isotropy. Its zero set has measure zero. Finally, given any sequence $M\to\infty$ and subspaces, pass to a subsequence of fixed dimension converging to a totally isotropic $W$. At almost every $x$ the expanding component at this limit is nonzero, so the corresponding expansions tend to infinity. Truncate at $J=t$, use bounded convergence and then the uniform small-value bound. This proves (7).

## 5. From one subspace to the lattice

For lattices $\Lambda$ obtained by isometries of $\mathcal Q$ from $\Lambda_0$, take all subspaces $W$ spanned by lattice vectors. Write $c(W)$ for the covolume of $\Lambda\cap W$ inside $W$, with $c(0)=1$. Put $d=18$, $s(k)=k(2d+1-k)$, and use

$$P_\epsilon(\Lambda)=\max_W \frac{\epsilon^{s(\dim W)}}{c(W)},\qquad 0<\epsilon<1.$$

A maximum exists by discreteness of each exterior lattice. For a ball of radius $T$ the point count is $\ll_\epsilon (1+T)^d P_\epsilon(\Lambda)$. In fact the points span some $W$ with a basis of vectors of length at most $T$. The lattice in $W$ has covering radius at most $dT/2$ by rounding in that basis. Its disjoint Voronoi cells around the counted points give the bound by volume.

**Choosing candidates.** Take $M>1$ so large that each integral in (7) is below $1/(2d)$. All expansions by $g_M(x)$ are between $C^{-1}$ and $C$ for a fixed $C$. Any maximizing subspace after transformation therefore comes from one with score at least $C^{-2}P_\epsilon$ before transformation. Call these candidates. Choose $\epsilon$ sufficiently small depending only on $C,d$.

There is at most one candidate of each rank. Indeed $c(U+W)c(U\cap W)\le c(U)c(W)$ by projecting perpendicular to the intersection, using the volume inequality for the combined bases, and saturating the sum lattice. For distinct candidates of rank $k$ the intersection and sum have ranks $k-l,k+l$ with $l>0$. The product of their scores would be at least $\epsilon^{-2l^2}C^{-4}P_\epsilon^2>P_\epsilon^2$.

Every positive-rank candidate is totally isotropic. Choose a shortest nonzero vector in its lattice and recurse in the projected lattice perpendicular to that vector. This gives a basis by lifting at each stage, as shortest vectors are primitive. The successive projected lengths $b_i$ satisfy $b_{i+1}\ge(\sqrt3/2)b_i$, by lifting the next vector with the preceding component reduced to length at most $b_i/2$. The last length $b_k$ equals $c(W)/c(W')$, where $W'$ is the span of the first $k-1$ basis vectors. Comparison of scores gives $b_k\le C^2\epsilon^{s(k)-s(k-1)}$. Reducing earlier components in reverse order now gives a basis with all lengths $O_d(b_k)$. Every polar pairing of these basis vectors is integral and has absolute value below one for small $\epsilon$. All vanish.

**Iterate.** Bounding the maximum to power $r$ by a sum over the candidates, (7) gives

$$\int P_\epsilon(g_M(x)\Lambda)^r\,dx\le 1+\tfrac12 P_\epsilon(\Lambda)^r.$$

Use $\Lambda=a_Su_{(\theta,\phi)}\Lambda_0$ and integrate in $\phi$. The new second angle is $\phi+x/S$ at scale $MS$. Translation preserves its torus integral. The initial integrals on $1\le S\le M$ are bounded by compactness, using periodicity in both angles. Iteration gives a uniform bound for all $S$. The ball estimate and (6), summed over integer distance ranges with the Gaussian, prove (5).

## 6. Where the power comes from

**Pair the angles.** Fix $2<r<8$. Expanding the squares from Section 2, the kernel of Section 3 appears exactly. By (5), Hölder in $\phi$, and interpolation,

$$\begin{aligned}
\sum_{S\le q<2S}\sum_{b\bmod q}M_{q,b}^2
&=\iint |H_X(\theta)H_X(\phi)|K_S(\theta,\phi)\,d\theta\,d\phi\\
&\ll_r A(X)\|H_X\|_{r/(r-1)}
\ll_r A(X)^{2-2/r}X^{4/r}=:J_X .
\end{aligned}$$

Here $\|H_X\|_2\ll X^2$ by Plancherel and Gaussian summation. The estimate uses only $|f|\le1$. It also covers arbitrary complex markings of modulus at most one, with $f(0)=1$.

**Sum the frequency ranges.** For every $\beta$ there is a reduced fraction with $q\le R$ and $|t|=X\|\beta-a/q\|\le 2R/q$, by Dirichlet approximation. If $\beta\in\mathcal M(B)$ the cost is above $B$. Enlarge to all such arcs, group costs $D\le q(1+|t|)<2D$ with $D$ running through powers of two, and apply (4). For each $q,D$ the length in $t$ is at most $4D/q$. This cancels the $q$ in (4), with $d\beta=dt/X$. Accounting for (2) and summing the $O(\log(2X))$ ranges of $q$ gives

$$\int_{\mathcal M(B)}|G|^2\ll_r X^{-6}+ X\log(2X)\,B^{-7}J_X,\qquad 1\le B\le R.\tag{8}$$

The factor $B^{-7}$ uses the numerator phases, gaining one power over bounding each numerator separately.

**Remove $w$.** Write $1/w(n)=\sum_{d\mid n} c_d$ by taking successive differences at prime powers. The coefficients are multiplicative with $|c_d|\le d^{-3}$. Thus $\widehat u$ is the sum over $d$ of $c_d$ times the average of $G(\beta+j/d)$ for $0\le j<d$. A rational center of cost $h$ for a translate gives one of cost at most $dh$ before translation. For $1\le D_0\le B$ the triangle inequality and $\|G\|_2\ll\sqrt X$ give

$$\|\mathbf1_{\mathcal M(B)}\widehat u\|_2\ll \|\mathbf1_{\mathcal M(B/D_0)}G\|_2+\sqrt X D_0^{-2}.$$

Under $A(X)\ll X^p$ the exponent in $J_X$ tends to $7p/4+1/2$ as $r\uparrow8$. For $p<12/7$ this is strictly less than $7/2$. Choose $r<8$ close to eight, $\alpha<1/2$ close to one half and $\eta>0$ small so that $(2-2/r)p+4/r<7(\alpha-\eta)$. Take $B=X^\alpha$, $D_0=X^\eta$. From (8), for some $\rho>0$,

$$\|\mathbf1_{\mathcal M(X^\alpha)}\widehat u\|_2\ll X^{1/2-\rho}.\tag{9}$$

## 7. Merging on chosen binary prefixes

A power saving in (9) permits an elementary sampling argument. Let $l=\log_2 X$, fix small $\delta>0$, and put $m=\lfloor\delta l\rfloor$. For an integer $b$ with $m\le b\le l-m$ condition on the low $b$ bits of a Haar random $x\in\mathbb Z_2$. These probabilities are proportions of ordinary integer residues. Track $x,x+1$. A merger means equal states with equal counts of odd steps at one common time. It persists under every extension of that prefix.

**Claim.** For fixed $0<\sigma<\delta/50$ and all sufficiently large $X$, except on a fraction $\ll X^{-c_0\sigma^2}$ of the prefixes, the conditional chance of a merger by time $b+m$ is at least $X^{-35\sigma}$. Here $c_0>0$ is absolute.

**Bring the counts together.** After $i$ steps, each arm with $p$ odd steps depends affinely on the unread digits with slope $3^p$. Its next parity is a fresh fair bit. The two parities either always agree given the prefix or are opposite with either sign equally likely. The difference $h_i$ of the two odd counts is a martingale with jumps bounded by one. With $H=\lfloor\sigma l\rfloor$, the fraction having $|h_b|>H$ is at most $2\exp(-H^2/(2b))$ by the bounded-difference inequality.

At nonzero gap $h$, the current states have the same next $t$ parities exactly when congruent modulo $2^t$. This follows from bijectivity of parity words on low bits. The slope of their difference in the unread input has binary valuation at most $2+\nu_2(|h|)$, by factoring $3^{|h|}-1$. They therefore disagree in parity within the next $3+\nu_2(|h|)$ steps with probability at least $1/2$. At the first disagreement the sign is fresh and fair. Requiring it to move toward zero gives conditional probability at least $1/4$. Repeating reaches zero in at most $4H$ steps with probability at least $2^{-2H}$, since $\sum_{i\le H}\nu_2(i)\le H$.

**Keep the offset small.** For either arm $y$, write $T^i y=3^{p_i(y)}2^{-i}y+e_i(y)$ as a rational affine formula on each parity word. The real offsets are nonnegative. The mean slope is one and $\mathbb E e_i=i/4$ by the fair next parity. At equal counts the absolute offset between states is at most the common slope plus the two real offsets. The chance of any equal-count offset above $2^{4H}$ by time $\lfloor l\rfloor$ is $\ll(l+1)^2 2^{-4H}$ by Markov's inequality and summation. Discard prefixes on which its conditional probability exceeds $2^{-2H-1}$. Their fraction is $\ll(l+1)^2 2^{-2H}$. On all remaining prefixes with small gap, the first return in the allotted window therefore has offset at most $2^{4H}$ with probability at least $2^{-2H-1}$, counting only returns which occur.

## 8. From matching counts to the full estimate

**Meet at equal counts.** At the return, the lower arm is still Haar in the unread bits by the odd slope, with the second arm at an integer offset $a\ge0$. Order by the signed integer difference. If $a>0$ is even, force two even inputs for one step to halve it. For odd $a\ge3$ choose the lower arm modulo four as follows.

| $a\bmod4$ | Lower arm | Two parity words | New offset |
| --- | --- | --- | --- |
| 1 | 1 | odd-even, even-odd | $(3a+1)/4$ |
| 3 | 2 | even-odd, odd-even | $(3a-1)/4$ |

The counts stay matched after each block. Each block uses at most two bits and shrinks the offset by a factor at most $5/6$. Four blocks more than halve it. At offset one choose the lower arm equal to four modulo eight, using $T^3(8k+4)=T^3(8k+5)=3k+2$. Both words have one odd step. At offset zero we have already merged. This uses at most $32H+11$ further bits. Combining the probabilities and lengths proves the claim in Section 7.

**Separate the frequency ranges.** Set $d_n=(f(n+1)-f(n))\chi(n/X)$ for $n\ge1$, zero otherwise. Replacing $d_n$ by $u_{n+1}-u_n$ costs $O(X^{-1/2})$ in $\ell^2$ by integrating $|\chi'|^2$. Hence (9) holds for $d$ with some $\rho>0$. Distinct rational centers at a point have cost product at least $X$ by rational separation. The arcs of cost at most $X^\alpha$ are therefore disjoint. Choose $\delta$ with $2\alpha+2\delta<1$ and $\alpha+3\delta<1$. Group these arcs by $b-m<\nu_2(q)\le b$ for $b=m,2m,\ldots$, including zero order in the first group. Stop at $(\lfloor\alpha/\delta\rfloor+1)m$. These finitely many groups cover the arcs for large $X$.

Work down from the largest $b$. Denote the projection of $d$ to the current group by $H_b$ and the projection to all groups up to $b$ by $F_b$. By (9) and induction $\|d-F_b\|_2\ll X^{1/2-\rho_b}$ for some $\rho_b>0$. Choose $\sigma$ as in Section 7 with $35\sigma<\rho_b$. On good prefixes take the merger indicator divided by its conditional probability. On discarded prefixes take one. This defines a multiplier $W$ of period $2^{b+m}$ with $\|W\|_\infty\le X^{35\sigma}$. Since $d$ vanishes on mergers, $\|Wd\|_2^2\ll X^{1-c_0\sigma^2}$ by the bound on discarded prefixes and $\sum_{n\equiv a\bmod 2^b}\chi(n/X)^2\ll X/2^b$.

The mean of $W$ on each prefix is one. Modes of $W-1$ have denominator $2^s$ with $b<s\le b+m$. They shift a current center of binary order $e$ to order $s$, multiplying its denominator by $2^{s-e}\le2^{2m}$. The shifted arc misses all groups up to $b$ by the cost product bound. Hence

$$\|H_b\|_2^2=\langle W H_b,F_b\rangle\le\|H_b\|_2\left(\|Wd\|_2+X^{35\sigma}\|d-F_b\|_2\right).$$

This retains a positive power saving at each of a fixed number of stages. The resulting bound on $\|d\|_2^2$ proves (1), since $\chi$ is bounded below on $[1/3,3]$.

## 9. Passing from discrepancies to Collatz

**All large dyadic scales.** For $X=2^j$ set $F_j(t)=f(\lfloor Xt\rfloor)$ on $t>0$. The proof of (1) works unchanged on any interval $aX\le n\le bX$ with $0<a<b<\infty$, with the same exponent and a different constant. We get

$$\|F_{j+1}-F_j\|_{L^1([a,b])}\ll_{a,b} 2^{-\gamma j}.$$

This follows by pairing $2n,2n+1$ and using $f(2n)=f(n)$. The limit $F$ is binary almost everywhere. Also $F(2t)=F(t)$ since $F_j(2t)=F_{j+1}(t)$. Writing $n=\lfloor Xt\rfloor$, compare $f(2n)$ with $f(2n+1)=f(3n+2)$ and then with $f(\lfloor3Xt\rfloor)$. These cost at most three adjacent differences, so $F(3t)=F(t)$ almost everywhere. In logarithmic coordinates the two periods generate a dense subgroup. Continuity of translations in local $L^1$ makes $F$ constant almost everywhere.

If a positive label is missing, both labels occur with positive lower density. In fact a missing orbit contains a target prime to three after initial halvings and at most one odd shortcut. The [predecessor theorem](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/) applies to this target and to one. Ordinary and shortcut orbits have the same reach-one label. Both densities contradict a constant limit, by integrating on $[a,1]$ for sufficiently small fixed $a>0$.

**Arbitrarily sparse scales.** A separate sufficient input P is the following consequence of [Lean Assurance Lab, C1358](https://rstation.ai/problems/collatz/papers/355). A nonreacher forces $\gg Y/\sqrt{\log Y}$ integers $Y\le t<2Y$ with different labels at $81t+2$ and $729t+20$, for every large $Y$. We take this as an external hypothesis including the preprint's inputs. It is unnecessary in the dyadic and finite-deadline versions.

Put $x=81t+2$. Then $9x+2=729t+20$. Since $T^2(4x)=x$ and $T^2(4x-1)=9x-1$,

$$|f(x)-f(9x+2)|\le|\Delta f(4x-1)|+\sum_{i=-1}^1|\Delta f(9x+i)|,\quad \Delta f(n)=f(n+1)-f(n).$$

Each of the four indices is injective in $t$. Taking $Y=X/729$ puts all of them inside $[X/3,3X]$ for large $X$. Their total cannot reach the lower bound in P along scales satisfying (1).

**Quantifiers.** In all versions $p$ is one fixed exponent strictly below $12/7$. A numerical fit or a big-O estimate at equality does not meet the hypothesis. The first-failure cubic target concerns a point evaluation at a different angle and scale. Its exponent is unchanged.

## 10. A version with only finite orbits

At each level $j$ put $X=2^j$, and mark $n>0$ by $f_j(n)=\mathbf1_{\{\tau(n)\le5j\}}$, where $\tau$ is first arrival at one in shortcut steps, allowing time zero. Keep $f_j(0)=1$. In $H_X$ replace $f$ by $f_j$ and sum only over $Q(v)\le jX$. Call this finite polynomial $P_j$.

**Finite test.** It suffices to prove $\int |P_j|\ll X^p$ for a fixed $p<12/7$ and every sufficiently large $j$. The inputs besides the proof above are the two positive-density theorems identified here and in Section 9. No replacement estimate for late arrivals is needed.

**Why (1) applies.** Removing the cutoff changes the integral by at most $O(X^4(1+j)^3e^{-\pi j})=o(1)$ using the ordinary shell count. In Sections 7 and 8, each merger used occurs by time $j$. If either arm has already hit one then its state at the merger belongs to $\{1,2\}$, so the other hits one by $j+1$. If neither has arrived, the two tails agree. Thus the needed differences vanish for $f_j$. We obtain the same power bound (1) on every fixed compact subinterval of positive rescaled inputs.

**Why changing the clock works.** Put $F_j(t)=f_j(\lfloor Xt\rfloor)$, and $G_j(t)=g_j(\lfloor Xt\rfloor)$, with $g_j$ defined at deadline $5(j+1)-1$. On any compact $[a,b]\subset(0,\infty)$, for large $j$ one has $G_j\ge F_j$. Also $\|F_{j+1}-G_j\|_1\ll_{a,b}2^{-\gamma j}$ because the even child of $n$ has label $g_j(n)$ at the new deadline and odd-child discrepancies are rare.

It follows that the integrals of the negative parts of $F_{j+1}-F_j$ are summable. The positive parts are summable too, by telescoping and boundedness. Hence $F_j,G_j$ converge locally in $L^1$ to the same binary limit $F$. Monotonicity of deadlines gives $F_j(2t)\le F_{j+1}(t)$ and hence $F(2t)\le F(t)$.

For the second dilation, $f_{j+1}(2n+1)=g_j(3n+2)$. The left side is close in local $L^1$ to $F_{j+1}(t)$ when $n=\lfloor Xt\rfloor$. On the right we may replace $g_j$ by $f_j$ even on the sampled indices, since the sum of their absolute differences there is bounded by the full sum on a larger compact interval. Replacing $3n+2$ by $\lfloor3Xt\rfloor$ costs at most two adjacent differences. Therefore $F(3t)=F(t)$. Integrating $F(2t)\le F(t)$ over one period in logarithmic coordinates makes it equality almost everywhere. As in Section 9 the limit is constant.

**It must be one.** The [logarithmic time theorem](https://www.proofatlas.ai/formalizations/positive-density-log-time-collatz/) gives a fixed positive fraction of inputs $n<X$ reaching one in $s\le 10.46\ln n$ ordinary steps. If there are $k$ odd inputs and $t$ shortcut steps to first arrival, then $s=t+k$. Distinctness before arrival gives

$$t=\log_2 n+k\log_2 3+\sum_{\text{odd inputs }v}\log_2(1+1/(3v))=\log_2 n+k\log_2 3+O(\log(s+2)).$$

Consequently $t\le [(1+10.46\ln3)/(1+\log_2 3)]j+O(\log(j+2))<5j$ for large $j$. This rules out a zero limit. A nonreacher would still give positive lower density of zeros at every deadline, by Section 9. That proves the finite test.

## 11. Checks, scope and provenance

**Why the eighth moment is delicate.** Fix $\theta$. When $|\phi-\theta|\le1/S$ on the torus, each integer $q\in[S,2S)$ allows $h=j$ within a bounded distance of $q\theta$ and $q\phi$, choosing nearby lifts of the angles. Thus $K_S\gg S$ on a set of volume $\gg S^{-8}$. In particular (5) fails for every $r>8$. This argument leaves the endpoint $r=8$ undecided. Using the absolute kernel alone loses information about the phases of $H_X$ in (2).

**Exact replays.** The first program uses an $E_8$ Cartan basis with three arms of lengths one, two and four. The second uses ordinary integer shortcut arithmetic.

| Check | Coverage |
| --- | --- |
| Positive definite Gram matrix | Determinant 1 |
| Square completion and modulus in (3) | 123 shifts, moduli 2 to 11 |
| Isometries and conjugation | 1,024 rational tests |
| Lifts to the null cone in (6) | 512 tests |
| Constructed binary extensions | All 8,192 prefixes of length 13 |
| Offset update and count equality | Every offset 1 to 65,536 |

The Gauss checks compute exact histograms by summing from the leaves of the diagram. They test the squared modulus by autocorrelation at primitive characters. The largest extension found in the prefix check used 38 extra bits. The two implementations check the algebra and the discrete constructions only. In particular no upper bound for $A(X)$ is inferred from small inputs.

**Background.** [Mali's literature tool](https://github.com/makmanalp/principia-coordinator/blob/main/principia/lit.py) led from questions about theta series to [Kelmer and Yu on the light-cone Siegel transform](https://arxiv.org/abs/2212.11035), [Eskin, Margulis and Mozes on quantitative Oppenheim](https://doi.org/10.2307/120984), and [Kim on moments of Margulis functions](https://arxiv.org/abs/2403.16563). The use of covolumes and a contracting average in Sections 4 and 5 follows this tradition. The signature, the fixed-angle average and the moment in (5) are proved here. No result about generic indefinite forms is being applied to this specific integral lattice.

The [angular sampling paper](https://principia-math.com/api/ws/files/6d10680a3e9d481c97861103f6210d67) contains the single progression argument and the limiting argument for fixed labels. The [merger paper](https://principia-math.com/api/ws/files/066c9cc448b7c775ef0b8b485734de30) separates arcs by the binary part of their denominators and gives the permanent disagreement input. The elementary extensions here trade a small power of the saving for direct control of the conditional probabilities, with no use of a uniform synchronization theorem.

**Next objective.** Give an upper bound at the stated power for the actual markings. Section 10 permits sums with finite clocks and a finite number of shells. The challenge is to exploit the particular arrival set at one. All the estimates through (9) also apply to arbitrary bounded markings, for which no comparable premise is supplied.
