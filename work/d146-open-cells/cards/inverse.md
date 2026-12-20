# 2 · Inverse trees with an endpoint reward

**Goal** · Both official steps through S52 and [S51](crossing.md).  
**Verdict** · The published inverse path results control the number of odd steps. We need one cheaper terminal value, on the same rejected predicate. A fixed-depth backward search for a cheaper cofactor fails on unrestricted large roots. The two-clock criterion below remains open for the actual sites.

## Start with the correct minimum

Fix any [`U s`](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerPairedGapSite.lean&raw=1) and write $P$ for that site's tree. Use [`PowerPairedPropagation.strict_pair`, lines 84–95](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerPairedLogStrict.lean&raw=1) and [`FirstColumn.positive` and `physical`, lines 78–95](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerPairedLogFirst.lean&raw=1). Use $h=k+1\ge2$ and $Z=\mathrm{toll}(t)=\mathrm{weight}(a)$. For a positive integer $n$ put $d(n)=(n+1)/[2^{v_2(n+1)}3^{v_3(n+1)}]$.

* Every rejected positive $n$ satisfies $n\ge m$ and $d(n)\ge Z$. The former uses `U.frame.first`, the latter uses the last clause of `strict_pair`.
* $2^hZ-1$ is rejected. It is the least **positive** rejected value of the form $2^jZ-1$. Consequently $Z$ is coprime to 6, by minimality of the stripped cofactor of that very value.
* The even value $x=3^h Z-1$ is rejected by the first $h$ odd steps. This $x$ denotes a new orbit point here. The site's coordinate named `x` is unchanged.

This formulation covers all branches of the retained failure, including the seven case. No identity $m=3a$ is assumed.

## Sufficient extension of an inverse path theorem

For **every** failure above, choose its indicated minimum and find $u,v\ge0$ and a **positive even** $y$ with $z=T^u x=T^v y$. Put $b=v_3(y+1)$ and let $e$ count odd inputs on the $v$ steps from $y$. Prove at least one of

$$
 y<m,\quad
 3^{e+b} Z \ge 2^v(z+1)\ \text{with }v>0,\quad
 d(y)<Z,\quad
 (d(y)=Z\ \text{and}\ b<h).
 \tag{1}
$$

**Why it finishes.** The meeting forces the same label by [`Common.labels`, lines 79–81](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerPairedGapSite.lean&raw=1). Thus $y$ is rejected. The first and third cases violate the minima. The second implies the third by the strict even-step factor below. In the last case $T^b(2^bZ-1)=y$ and $2^bZ-1>0$ since it maps to $y>0$. This contradicts the first column. In particular the price-one case has a route even though no smaller positive price exists.

**What the odd count must pay for.** Each odd step multiplies $n+1$ by $3/2$. Each even step multiplies it by $(n+2)/(2(n+1))$. Thus with $D_y=\prod_{r\ {\rm even}}(r+1)/(r+2)$ over the $v$ inputs,

$$
 d(y)=\frac{2^v(z+1)}{3^{e+b}}D_y .
$$

Here $D_y<1$ when $v>0$ because the first step is even. The test can use the full product. On the forward leg define $e_x,D_x$ the same way, with $u$ inputs. Then

$$
 \frac{d(y)}Z=\frac{2^{v-u}3^{h+e_x}}{3^{e+b}}\frac{D_y}{D_x}.
$$

The denominator $D_x$ matters. With both legs rejected, $D_x\ge1-(u-e_x)/(m+2)$ by the product inequality. Keeping the exact endpoint $z+1$ avoids error accumulation. A meeting alone or a second visit carrying the same cofactor at a later exponent gives no contradiction by this argument.

## What the search found

| Primary source read | Available statement | Exact mismatch |
|---|---|---|
| [Applegate–Lagarias, Theorems 3.1(i), 4.1, pp. 10 and 14](https://arxiv.org/pdf/math/0103054#page=10) | At any fixed noncyclic positive target prime to 3, infinitely many predecessors have odd fraction at least $14/29$. A prefix code gives an inverse path by repeated selection. | The target here might be cyclic. Even at $u=0$, the score test requires $e+b\ge h+v\log_3 2$. |
| [Fingal-Surma, Lemma 2.2, Definition 3.1 and Theorem 3.4, pp. 3–4](https://doi.org/10.5281/zenodo.24880706) | A bounded potential on unit residues, a starting margin, and admissible backward steps for all units $\ge5$ produce arbitrarily large convergent integers with odd fraction at least $p/q$. The application uses $15/29$. A lower envelope over unknown digits keeps the inference sound. | Its hypothesis $p\log3<q\log2$ keeps the path drift below the required unadjusted rate. Preserve the lower envelope, replace the drift objective by (1) and keep a forward leg. |
| [Leen, Lemma 3.1, Theorem 4 and §5](https://doi.org/10.5281/zenodo.23268828) | The best eventual inverse-path odd fraction is almost surely a constant between $0.56124$ and the entropy root $0.60909\ldots$ on 3-adic units. | Even that upper endpoint lies below $\log_3 2$. This rules against an almost-everywhere **asymptotic slope** strategy. It gives no ban on an isolated good path at a selected root. |
| [Winkler, Theorems 1–2 and Corollary 3, pp. 2–3, 9](https://doi.org/10.5281/zenodo.25106985) | For each fixed $C$, a joint lower bound on units in the moderate window $\lvert A-2d\rvert\le C\sqrt{d\log d}$ gives many convergent odd starts with exactly $d$ odd steps in $A$ steps at the associated scale. | The final target is 1. Moving the terminal congruence, scale and reward together to a prescribed rejected root is extra work. |

The last three are recent manuscripts. We inspected the proofs and their stated inputs. We have not rerun their large certificates. [The finite-depth obstruction and a way around it](../docs/arguments/inverse-barrier.md) explain why a universal improvement of an inverse slope is a poor target. The useful question is whether the other `U` hypotheses force a choice of $u$ that releases the missing endpoint reward.

