# An explicit lower bound for Collatz convergence

For every positive integer $N$, at least

$$\left\lfloor\frac{N}{2^{862\,127\,422}}\right\rfloor$$

odd integers $n$ in $(N/3,N)$ reach 1 within both $\lfloor10.42818\ln n\rfloor$ ordinary Collatz steps and $\lfloor3.47606\ln n\rfloor$ Syracuse steps.

[Solution.lean](Solution.lean) proves the theorem as `CollatzLocal.localized_positive_density`. [Challenge.lean](Challenge.lean) gives Comparator the statement and the two maps.

## Counting paths through 5

The [earlier paper](https://github.com/anotb/collatz-density/blob/1fb8079c66c481a9bf5c12752032a470bc1f2d21/additive-routing/collatz-routing.pdf) counted paths through one integer $t$ on the way to 1. Its denominator was $2^{2^{32}}$. We keep the same interval and deadlines.

Work backwards from 5. Choose many odd integers $u$ that all reach 5 after the same number of Syracuse steps. A path through two different choices of $u$ would visit 5 twice. Since 5 goes straight to 1 under the Syracuse map, this is impossible. We can therefore [add the counts](Level/Family/Columns.lean) for these choices.

For each $u$ we construct an odd $t$ whose path passes through $u$. The construction has to put $t$ in a suitable residue class modulo $3^{99\,652}$. [Blocks of ten inverse steps](Level/Growth/Realize.lean) give more freedom to choose the binary digits of a translation. [A shorter prefix](Level/Clock/Reference.lean) in the estimate for the number of odd steps keeps both deadlines in force.

The [inverse construction](Level/Schedules/Bridge.lean) gives at least $2^{1\,770\,334}$ choices of $u$, each with $t\le 2^{863\,897\,742}$. Once $N\ge 2^{1\,387\,283\,184}$, [each choice contributes](Level/Clock/Count.lean) at least $N/(2^{14}t)$ starts. Thus the exponent in the denominator is

$$863\,897\,742+14-1\,770\,334=862\,127\,422.$$

For smaller $N$, a [separate bound](Level/Short/SproutSquare.lean) of $\sqrt N/1024$ starts for $N\ge512$ covers the remaining range. [Main.lean](Level/Short/Main.lean) combines the two estimates.

## Checking the proof

With [elan](https://github.com/leanprover/elan) installed, run these commands in the repository root.

```sh
lake exe cache get
lake build Challenge Solution
lake build Level.Short.Audit
```

[Audit.lean](Level/Short/Audit.lean) restates the conclusion with the two maps written out and prints the axioms. The proof uses `propext`, `Classical.choice` and `Quot.sound`. On Linux with [bubblewrap](https://github.com/containers/bubblewrap), `lake comparator` checks the solution against the challenge using [comparator.json](comparator.json).

## Sources

We use the map definitions and 1,039 files under [CollatzPosDens](CollatzPosDens) from [Axiom Math’s formalization](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42) of [Kenny Lau’s theorem](https://hexagonmath.org/2610.00249v2). [The upstream check](scripts/check_upstream.py) verifies the Git blob hashes of the 1,039 files. The [previous proof](https://github.com/anotb/collatz-density-local/tree/0571e7e7dc36bbb10bb3e2e3b3dd17a5909dc60a) is in [Level/Five](Level/Five).

[NOTICE](NOTICE) records attribution. [formalization.yaml](formalization.yaml) describes the dependencies, AI contributions and review.

Rahil Banthia · [Apache-2.0](LICENSE)
