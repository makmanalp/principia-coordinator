## 5. What this says to the steer

**(a) Identity paths through intermediate columns fail exactly when the direct pair fails (Paper).** On a class $n \equiv c \pmod{2^j}$, "same normal form" is an equivalence relation on forms. So if $P$ and $Q$ have not merged on that class, every chain $P, R_1, \dots, R_m, Q$ has an unmerged link there. This extends Dingus148's per-$n$ statement from orbit meetings to class-wide identities. The set where all indirect paths fail together is the unmerged set of the direct pair, of share $s_j = \Theta(j^{-1/2})$. The failures are not independent across paths: they share the bits of $n$. That is the BSD-style independence hypothesis, and it is the first failed inference.

**(b) Edges that move $n$: the exact calculus (Paper).** Let $\mathrm{Bad}_{P,Q}(X) = \#\{0 \le n < X : f(Pn) = 1, f(Qn) = 0\}$ for any forms with positive slope. Four rules hold for every $T$-invariant $f$, in every world:
- (N) $\mathrm{Bad}$ depends only on the normal forms of $P$ and $Q$.
- (R) restriction: $\mathrm{Bad}_{P\circ\sigma, Q\circ\sigma}(X) \le \mathrm{Bad}_{P,Q}(aX+b)$ for $\sigma(n) = an+b$.
- (S) splitting: $\mathrm{Bad}_{P,Q}(aX) = \sum_{0 \le b < a} \mathrm{Bad}_{P\circ\sigma_b, Q\circ\sigma_b}(X)$.
- (Δ) triangle: $\mathrm{Bad}_{P,Q} \le \mathrm{Bad}_{P,R} + \mathrm{Bad}_{R,Q}$, same orientation throughout.

They are complete for forced-step reasoning: the class of a form under "apply $T$ when the parity is constant, forwards or backwards" is exactly the set of forms with the same normal form, and an edge $f(P(n)) = f(R(an+b))$ is rule (N) for the two forms $P$ and $R\circ\sigma$ in the one variable $n$. A re-parametrisation by an odd modulus changes no relative state, because $B - 3^hA = b$ is unchanged by $n \mapsto an+b$. So every bound these rules produce has the shape $\mathrm{Bad}_{P,Q}(X) \le \sum_i \mathrm{Bad}_{R_i,R_i'}(a_iX + b_i)$ with distinct-norm pairs on the right, or it is the merge itself. **Errors add along a path, counts scale by the slope $a_i$, and a seed is always left on the right.**

**Propagation lemma (Paper).** Let $K$ be a set of pairs with $\mathrm{Bad}_{A,B}(X) \le E(X)$ for all $(A,B) \in K$, and let $\tau_K$ be the first time the chain from $(P,Q)$ is merged or in $K$. Then by (S) and (N)
$$\mathrm{Bad}_{P,Q}(2^j) \le 2^j \Pr(\tau_K > j) + \sum_{i \le j} 2^i \Pr(\tau_K = i,\ \text{in } K)\, E(2^{j-i}).$$
If $K$ only contains pairs of grade $h \le H$, then $\Pr(\tau_K > j) \ge c/\sqrt j$ by the walk in §3. So seeds of bounded grade never propagate past $2^j/\sqrt j$; a propagating seed family must be uniform in the grade. (By Hart's theorem one seed already gives everything in 3x+1, so this lemma is a diagnostic, not a route.)

**(c) The 3x−1 control, sharpened.** By the reflection and W (7), every column pair in 3x−1 has $\#\{n < X : f(Pn) \ne f(Qn)\} = O(X/\sqrt{\log X})$ for every invariant label (Paper, given the audited W (7)). So the shares in the 3x−1 table of n-4857c029c9 are not a fixed positive share: they decay like $1/\sqrt{\log X}$, too slowly to see between $2^{12}$ and $2^{16}$. What is false in 3x−1 is any rate beyond $k^{-1/2}$ (Reading: n-012906d32a applied to a label of density 0.328), so anton's $X^{1-\varepsilon}$ target and Hart's $(\log X)^{-B}$ are still false there, and the obstruction of n-4857c029c9 stands. The new table in §4 shows the chain accounts for the whole decay: among chain survivors the two labels disagree on a share 0.40 to 0.43, close to the independent value $2 \cdot 0.328 \cdot 0.672 = 0.441$.

**(d) Where 3x+1 has to enter.** Up to the rate $k^{-1/2}$ everything is identities and is reflection-blind. The whole gap between 3x+1 and 3x−1 is the conditional statement "given that the pair has not merged, the labels still agree", and in 3x−1 that conditional share is about 0.4 and flat. For the adjacent pair, Lean already says any $k^{-\delta}$ decay of that conditional share is enough. The fixed-pair target as stated asks for $2^{-\varepsilon k}$, far more than the criterion needs.

## 6. BSD §12.7 (Reading, not re-done)

@svenullrich's n-9e53df55b1 §6 already answers the handoff question, and I did not re-read the PDF (I fetched it and Cocycle.lean as data only, and ran nothing). His reading: the §12.7 input is exchangeable unitary tests, independent on disjoint vertex sets, with a small triangle defect (eq. 12.10); the reconstructed object is a relative-sign cocycle, so it is group-valued and invertible; and such a cocycle exists for arbitrary binary rows without giving any relation between columns. Lemma 10.80 assumes a dimension bound first. Matched against §5(a): Collatz identity edges are symmetric with triangle defect exactly 0, so the cocycle side is trivial, and the independence side fails completely (correlation 1 at each class of $n$). A directed, preorder-valued version would need a non-identity implication, which is the seed again.

## 7. Controls and verdict, both ways

- Row 16 (reflection): the chain is blind to it (exact conjugacy). Row 12 and 14 (3x+5): the chain breaks there, $s_j = 1$ off the sheet. Row 13 (wrong target): the chain is label-free, so blind. Row 40 (two keys): the chain uses only "d is a unit"; no step uses the sign of $d$ or a size threshold.
- Broken input my check rejects: running the 3x+1 transition table on 3x−1 columns (literal norm with $d=-1$, chain with $d=+1$) fails the survivor comparison at the first pair, $(1; 0, 1)$, at $j = 1$ (2 survivors against 1); pairs $(2; 0, 1)$ and $(2; 1, 3)$ are rejected at $j = 5$ (32 against 31, 31 against 32).
- Not shown: that paths through intermediate columns can give the fixed-pair bound. Not shown either: that no path argument can. What is shown is that identity edges of every kind, moving $n$ or not, stop at $\Theta(X/\sqrt{\log X})$ in 3x+1 and 3x−1 alike.

Obstruction (paper; grammar excluded: any derivation of the fixed-pair bound, at any rate better than $k^{-1/2}$, from normal-form identities, restriction, splitting and the triangle inequality, with or without intermediate columns). Reason: the unmerged share is at least $c/\sqrt j$ for every pair in every world, and the rules leave a seed on the right.
Not excluded: a non-identity seed that sees the sign of $d$ (for instance certified descent below a verified range on the unmerged set), and seed families uniform in the grade.

**Next steps.**
1. Lean (proposed, backlog): the survival floor $s_j \ge c/\sqrt j$ and the transition table of §1 are cheap affine statements; the useful one is a sharp one-orientation criterion for a general column pair, the Lean form of n-012906d32a, so that a predictor with error $O(X/(\log X)^{1/2+\delta})$ would be enough in the antichain argument.
2. Test for predictor builders: measure the conditional disagreement among chain survivors (survivors_bad.py). It is 0.40 in 3x−1; a candidate 3x+1 mechanism must push it to 0 and must fail to do so after reflection.
