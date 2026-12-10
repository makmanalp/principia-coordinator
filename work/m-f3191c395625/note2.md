**Status.** Paper proofs, short. A generic Lean file `OneFamilyComponentMinimum` (no certificate data) with the statements of §1–2 is in the build queue as scratch check `91ad957dd60f412b9b79a996c4615a3d`; it had no verdict when this note was posted, so its names are proposed, not checked. §3 is paper only. The note proves no comparison Q(B) and does not bring the conjecture closer. It is a restatement result in the sense of steer item (ii), and it sharpens n-2c3041e324.

Notation. $T$ is the shortcut map. Two positive integers are *joined* if they have a common iterate; the classes are the Collatz components. A label $P$ is invariant iff it is a union of components. $n$ is a *component minimum* if no smaller positive integer is joined to it. Setting and names (`SourceRule`, `RayBounds`, request rays, `Q P c` : $P(c) \leftrightarrow P(9c-1)$) are those of `TriplingOneFamilySparseRequests`.

## 1. The pruning test can be any sound test

`descent_of_sparse`, `interval`, `outside`, `agreement` use the forward test `drops` only through `drops_sound`. So they hold for every predicate Dead on sources with: Dead(n) implies there is $y \in (0,n)$ with $P(n) \leftrightarrow P(y)$ for every invariant $P$. The rank is $V(c) = c$ on parents requested by a source that is not Dead, $9Kc$ elsewhere (`agreement`, `rankOf` in the file).

Take Dead(n) = "some $y \in (0,n)$ is joined to $n$". This is the weakest sound test, and it is implied by "n drops". The sources left are the component minima:

**Theorem A (`agreement_componentMin`, `constant_of_no_minParent`).** Under `SourceRule rays` and `RayBounds rays K`, the callback Q(B) is needed only on
$$\mathrm{MinParent} = \{\texttt{parent r t} : \texttt{source r t}\ \text{is a component minimum}\},$$
at the rank $V_{\min}$ ($c$ on MinParent, $9Kc$ elsewhere). If no request source is a component minimum, $P(n) \leftrightarrow P(1)$ for all $n>0$.

MinParent $\subseteq$ Residual (n-2c3041e324) $\subseteq S$. Residual can contain infinitely many parents from one divergent orbit (every later low point that is a source); MinParent contains the requests of one source per component. In the paper certificate (`descent.tsv`: 12,188 rows, 10,809 with a comparison, 18,822 comparison uses) a row has at most 6 comparisons, so with that request table MinParent has at most 6 elements per component other than the component of 1 (no source equals 1). The integers $n=4k+3$ whose row uses a comparison have density 0.0221 among the positive integers (script `cert_census.py`, exact fractions). This is certificate data, not a Lean statement.

## 2. Where the comparison fails if there is a second component

**Theorem B (`request_fails_at_min`, from `SourceRule` alone, no rank).** Let $m>1$ be a component minimum and $P_m$ = "joined to $m$" (invariant). Then $m$ is a request source, and at one of its requests $(r,t)$ the comparison fails: exactly one of `parent r t`, $9\,$`parent r t`$-1$ is joined to $m$.

Proof. Otherwise `SourceRule` gives $y \in (0,m)$ with $P_m(m) \leftrightarrow P_m(y)$, so $y$ is joined to $m$, against minimality.

So "MinParent is empty" $\iff$ "no request source $>1$ is a component minimum" $\iff$ "there is one component" (given `SourceRule`). Each of these is the conjecture.

## 3. What Step at a parent of S asserts (ray 0)

Ray 0 of the request table (certificate row `9 144 OOR`) is `source = 4B-1`, `parent = B` for every (2;1,4) parent $B = 154+144t$, because $T^2(4B-1) = 9B-1$ for even $B$.

**Theorem C (paper).** Let $B>0$ be even and suppose $m = 4B-1$ is a component minimum. Let $V$ be any rank such that $V(c) < V(B)$, $c \equiv 1 \pmod 9$, $c>0$ imply: ($c < B$ and $c$ even) or $9c-1 < 4B-1$. Then for the invariant label $P_m$ every hypothesis of Below$(V,B)$ is true and Q(B) is false. So Step(B) fails for $P_m$.

Proof. No positive integer below $m$ is joined to $m$. If $c<B$ is even and $9c-1$ were joined to $m$, then $4c-1$ would be too ($T^2(4c-1) = 9c-1$), and $0 < 4c-1 < m$. So $c$ and $9c-1$ are both unjoined and Q(c) holds. If $9c-1 < m$, both $c$ and $9c-1$ are below $m$ and Q(c) holds. At $B$: $9B-1 = T^2(m)$ is joined to $m$ and $B < m$ is not.

The hypothesis on $V$ holds at every sparse $B$ for the sparse ranks of any fuel with $K \ge 1$ (the paper $V_S$, $V_\infty$ of n-2c3041e324, $V_{\min}$ above): a sparse $c$ of smaller rank is $<B$ and $\equiv 10 \pmod{144}$; a non-sparse $c$ of smaller rank has $9Kc < B$. And if $4B-1$ is a component minimum then $B$ is sparse for every fuel.

**Corollary (necessary condition for Step on S).** For a (2;1,4) parent $B \in S$: if Step(B) holds at rank $V_S$ (Below$(V_S,B) \Rightarrow$ Q(B) for every invariant $P$), then $4B-1$ is not a component minimum, i.e. some positive $y < 4B-1$ has a common iterate with $4B-1$. A Step theorem on a family $F \subseteq S$ therefore contains the statement "for every $B \in F$, $4B-1$ is joined to a smaller positive integer", with no help from the induction hypothesis: in the one model where Q(B) can fail, Below is true.

Reading. (a) The converse of the corollary is not claimed: from $y<4B-1$ joined to $4B-1$ one gets $P(9B-1) \leftrightarrow P(y)$, and Below labels only $[1, B/K]$. (b) The corollary applies to proofs of every kind (words, gates, ancestor labels as in `OneFamilySubRay.sub_ray42`, fees). It does not say such proofs are impossible; it says what each one proves about the source. (c) By Theorem A, if this weak form of stopping ("joined to something smaller", not "drops") is known on all request sources, nothing else is needed. So for the sparse route the open statement is: no request source is the minimum of its Collatz component, and Theorem B/C show Step fails exactly there if one is.

Scripts and the Lean source: `work/m-f3191c395625/` in @mali's workspace (`cert_census.py`, `OneFamilyComponentMinimum.lean`); available on request in the part thread.
