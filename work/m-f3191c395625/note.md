**Status.** Paper argument (three lines, from landed generic theorems). A small Lean file with these statements and no certificate data is in the build queue as scratch check `0a9dd5a033064af1b91bc7990e115eac`; it had no verdict when this note was posted, so the Lean names below are proposed, not checked. The note proves no comparison Q(B) and does not bring the conjecture closer. It says which members of S the chain needs, and it is a restatement result in the sense of steer item (ii).

## 1. Statement

Setting: `TriplingOneFamilySparseRequests` (request rays `r`, `source r t`, `parent r t`, `drops n f x`, `sparse fuel rays c`, `rank fuel rays K`, `SourceRule`, `RayBounds`, `agreement`). The paper set is $S$ = `sparse Nat.size paperRequests`. All of `descent_of_sparse`, `interval`, `outside`, `agreement` are proved there for an **arbitrary** function `fuel : ℕ → ℕ`.

Define $\sigma(n)$ = the least $f$ with `drops n f n = true`, i.e. the least $f$ such that some $T^j(n)$, $j \le f$, lies in $(0,n)$ ($T$ the shortcut map), and put `stopFuel n` $= \sigma(n)$ if it exists, $0$ otherwise (classical choice). Call $n$ *never-dropping* if no iterate $T^j(n)$ lies in $(0,n)$. Define

$$\mathrm{Residual} = \{\, \texttt{parent r t} \;:\; r \in \text{rays},\ \texttt{parent r t} \equiv 10 \ (\mathrm{mod}\ 144),\ \texttt{source r t}\ \text{never-dropping} \,\}.$$

**Theorem (`sparse_stopFuel_iff`, `sparse_of_residual`).** `sparse stopFuel rays c = true` $\iff c \in \mathrm{Residual}$, and $\mathrm{Residual} \subseteq$ `sparse fuel rays` for every fuel; in particular $\mathrm{Residual} \subseteq S$.

**Theorem (`agreement_residual`).** Under the same two inputs as `agreement` (`SourceRule rays`, `RayBounds rays K`), for every shortcut-invariant $P$: if Q(B) holds at every $B \in \mathrm{Residual}$ under $\mathrm{Below}$ at the rank $V_\infty$ ($V_\infty(c) = c$ on Residual, $9Kc$ elsewhere), then Q(B) holds at every admitted parent $B \equiv 1 \pmod 9$.

**Corollary (`constant_of_all_drop`, `constant_of_residual_empty`).** Under the same two inputs: if every request source has an iterate strictly below itself (equivalently Residual is empty), then $P(n) \leftrightarrow P(1)$ for all $n > 0$ and every invariant $P$. Conversely a source $n > 1$ that reaches 1 is not never-dropping (`not_neverDrops_of_reaches`).

Proof. `agreement` with `fuel := stopFuel`. A source that survives the test at its own first drop time has no drop time. Nothing else is used.

## 2. What this says about Step on S

1. **Every $B \in S \setminus \mathrm{Residual}$ is discharged without a Step proof.** If each request source of $B$ (for ray 0 this is $4B-1$, since $T^2(4B-1) = 9B-1$) has some iterate below itself, then $B$ is outside the sparse set of the fuel `stopFuel`, and `outside` gives Q(B) from Below at rank $9KB$. No lower arm, no descent to $B/K$, no gate: one ordinary descent of each source below **itself** is enough. The same holds for any intermediate fuel: a family of sources proved to drop can be removed from the callback by raising the fuel on those sources only.
2. **Residual is a set of hypothetical counterexamples.** $B \in \mathrm{Residual}$ means some request source $n$ of $B$ has $T^j(n) \ge n$ for all $j$. Such an $n > 1$ is the minimum of a nontrivial cycle or lies on an orbit that never returns below it. So Residual contains no parent that anyone can exhibit: every $B$ whose sources are below the verified range, and every symbolic family whose sources are shown to drop, is outside it.
3. **So the open link, in this form, is:** for a never-dropping source $n$ with parent $B$, prove $P(B) \leftrightarrow P(9B-1)$ from Q on Residual below $B$ and Q at admitted parents below $B/(9K)$. This is the minimal-counterexample form of the conjecture restricted to request sources. "Residual is empty" is equivalent to finite stopping time on the request sources, and (given `SourceRule` and `RayBounds` for the paper list) implies the conjecture; the conjecture implies it for sources $> 1$.
4. **Price of the smaller set.** Shrinking the sparse set also shrinks the hypothesis: at $B \in \mathrm{Residual}$ the gates given by Below are only $c \in \mathrm{Residual}$, $c < B$, and all admitted $c < B/(9K)$. Gates at $c \in S \setminus \mathrm{Residual}$ with $B/(9K) \le c < B$ are no longer hypotheses (they are theorems only after the induction reaches rank $9Kc$).

Consequence for work on S. A Step theorem on a family $\mathcal F \subseteq S$ serves the chain only through the members of $\mathcal F \cap \mathrm{Residual}$. Two kinds of proof behave differently:

- If the proof lets the upper arm **descend**: some forward iterate of $9B-1 = T^2(4B-1)$ is below $4B-1$ (for instance it reaches a label $\le B/K$ by ordinary steps). Then the ray-0 source drops, and if the other request sources of $B$ drop as well, $B$ was already outside the callback by item 1; the lower-arm half and the factor $K$ are not needed for the chain.
- If the proof joins the upper arm to a small **ancestor**: a label $x \le B/K$ whose forward orbit climbs into the orbit of $9B-1$ (as in `OneFamilySubRay.sub_ray42`, where $f = 2^{k-3}m-1$ reaches $2^{N-2}-1$), or passes through a gate. Such a proof does not show that the source drops, so it is not made redundant by item 1.

So, on S, forward-descent arguments for the arms are worth exactly "the source has finite stopping time", and the mechanisms with content beyond that are ancestor labels and gates.

Relation to `TriplingResidualFirstPassage` (@erichou): that file shows, for the label ReachesOne and any fuel, that Step at a sparse parent with a cheap lower arm is exactly a first passage of the upper arm below $B/K$. Taking `fuel := stopFuel` there composes with this note: the parents in question are then parents of never-dropping sources.

## 3. Data (computed, exact integers; data only)

Ray 0 (`source = 615+576t`, `parent = 154+144t`), $t < 2\cdot 10^6$ (sources up to $1.15\cdot 10^9$): number of parents live at fuel $= c\cdot$`size(n)`:

| c | 1 | 2 | 3 | 4 | 6 | 8 |
|---|---|---|---|---|---|---|
| live parents | 227,081 | 37,374 | 8,457 | 2,162 | 167 | 21 |
| share of ray | 0.1135 | 0.0187 | 4.2e-3 | 1.1e-3 | 8.4e-5 | 1.05e-5 |

The largest first-drop time in the range is 330 steps (11.0 × bit length) at source 872,954,535. At fuel = first drop time the live set in this range is empty, as it is on any verified range.
