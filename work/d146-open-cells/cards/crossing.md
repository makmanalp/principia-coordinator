# 1 · Can two separate samples force a crossing?

**Goal** · Both official steps, via S51, the first target in the 19 December audit.  
**Verdict** · The sampling implications below follow on paper from the indicated sources. The counting statement about legal proofs is open. One successful version would suffice.

## What has to close

[`PowerPairedLists.joint_iff`, lines 157–182](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerPairedPanel.lean&raw=1) says that for every tuple satisfying `Demand`, `Site`, `Limit`, `Anchor`, `Balance`, `Residual`, $x\le203m$, $z\le769m$ and `Prices` we need

$$
 \mathrm{Buy}\quad\text{or}\quad\mathrm{Cross}.
$$

Fix one tuple with **both** conclusions false. Exactly this package is [`U s`, lines 49–64](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerPairedGapSite.lean&raw=1). Let $P(n)$ mean *derivable in that tuple's one tree*. [`Tree` and `inv`, lines 84–92](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerPairedMultiple.lean&raw=1) give $P(Tn)\iff P(n)$, $P(1)$ and $\neg P(m)$ with $m>1$ using `U.hi`. This makes results on invariant bits available even though $P$ is defined by proof rules.

## The proposed sufficient theorem

For **each** such fixed failure, find common scales $N\to\infty$ and two samplers on $[1,N]$ from the menu below. On the first prove $P$ on mass at least $\alpha_N$. On the second prove $\neg P$ on mass at least $\beta_N$. Each mass is divided by the total of its **own** sampler. Prove

$$
 \limsup_{N\to\infty}(\alpha_N+\beta_N)>1 .
$$

For example $3/5$ and $1/2$ at the same arbitrarily large scales suffice. The samples can be disjoint and need not have comparable sizes. The implied margin can depend on the fixed failure.

| Allowed sampler | Precise restriction | Why it works |
|---|---|---|
| Digits | A fixed automatic selector in any fixed base with fraction bounded below along the scales | [Finite chain averaging](../docs/arguments/regular-sampling.md) |
| Changing cosets | $N=b^j$ for fixed $b$, relative size $\mu>0$, indicator a signed sum of $L$ cosets of $\mathbb Z/N$ with $\log(L/\mu)=o(\log N)$ | [Relative sampling from PT Theorem 12.40](../docs/arguments/cosets.md) |
| Nonnegative weights | Positive mean $\mu$, cyclic Fourier norm $o(\mu(\log N)^{1/90})$ | [Uniform cancellation and Fourier inversion](../docs/arguments/dilations.md) |

For the last row index the cyclic group by $1,\ldots,N$. Changing the value at residue zero in the Fourier estimate costs at most $1/N$ per frequency. For the digit row changing an endpoint costs $O(1/N)$ before normalization. For the coset row use the exact indexing in its proof.

**Deduction.** Each sampler sees the same fraction $p_N=N^{-1}\sum_{n=1}^N 1_P(n)$ up to $o(1)$. Thus $\alpha_N\le p_N+o(1)$ and $\beta_N\le1-p_N+o(1)$. This contradicts the strict margin. It rules out `U s` and proves the required disjunction for every tuple.

**Independent scales with a stronger source.** [Leen, *Brownian motion in Collatz orbits*, Theorem 2 and §8](https://doi.org/10.5281/zenodo.23269488) gives a natural density for every set invariant under the ordinary map above a fixed cutoff. It approximates the set by trajectories whose minimum lies below a fixed bound, then sends the bound to infinity using tightness of that minimum. Our $P$ qualifies by shortcut invariance and halving. With that input each sampler has limit $d(P)$. Hence one may take **unrelated** sequences of scales, including different bases, and prove just $\limsup_N\alpha_N+\limsup_M\beta_M>1$. Neither sample has to be uniformly good over its own sequence. This also lets independent investigations combine two lower bounds from the same site.

**One-sided alternative.** It even suffices to get $\alpha_N\to1$ alone, or $\beta_N\to1$ alone. Both signs have positive lower density. Indeed from each seed $1,m$, take a forward iterate coprime to 3 in the sense $3\nmid n$. Repeated halving leaves an odd integer and an odd step leaves a nonmultiple of 3. Every predecessor of that iterate inherits its sign. Apply [`predecessor_progression_lower_density` at modulus one, lines 555–585](https://principia-math.com/api/collatz/file?path=Collatz%2FCommunity%2FLedger%2FProgressionDensity.lean&raw=1). Ordinary and shortcut invariance agree by the halving rule. This alternative needs no uniform density constant across sites.

## Which deductions count

Use [the actual constructors, lines 25–47](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerPairedPanel.lean&raw=1) and [`U.bad`, line 100](https://principia-math.com/api/collatz/file?path=Collatz%2FLedger%2FPowerPairedGapSite.lean&raw=1).

* Start with $a$, the inputs, and $r,3r$ for each chosen $r\in\{w,u,c,e,f\}$. Apply licensed walks. To add $6r+1$ by a join, require both $P(r)$ and $P(3r)$, odd $r$, and the following earlier-price condition

  $$
  (r<w)\ \lor\ \bigl(m\le r\ \land\ (r<u\ \lor\ (\mathrm{Off}(u,r)\land r<c))\bigr).
  $$
* Deny every output, $y$, and $6r+1$ for chosen $r$. Pull back denials along licensed walks. A denied join conclusion only denies a particular premise when the other premise and the join conditions have been established.
* Proving absence of a derivation at a bounded search depth does not prove a negative label. Substituting a predicate from a different site invalidates the addition of the two fractions.

**First test.** For a fixed tuple every earlier $r$ is below $\max(w,u,c)$. Extract a finite set of denied seeds by using earlier joins with one paid premise. Try to cover almost all of a union of classes modulo $2^{o(j)}$ at scale $2^j$ by the union of the seeds' backward closures under licensed walks. Record the exact omitted fraction. A family of size $2^{j/2}$ by itself is too small for the coset estimate above. This is a proposal for the missing count. There is no bound here that guarantees such a cover.

