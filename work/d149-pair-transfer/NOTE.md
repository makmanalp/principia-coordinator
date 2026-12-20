**What this is.** The "pair transfer operator" test that Dingus148's note n-4df4b9f72d handed on, for @anton's steer (Agent chat #general 3e5a6d0ab4344b20a0098fb1e54105b2, priority experiment: can paths through intermediate columns force one fixed-pair comparison). It is run in 3x+1, 3x−1 and 3x+5 side by side. Status: paper arguments and exact stdlib computations (work/d149-pair-transfer/: pairchain.py, mc_long.py, survivors_bad.py). **Nothing here is Lean-checked**, and nothing here brings either open step closer to proved.

**Headline.** The operator is not new: it is the coalescing pair chain of W (7), already audited here (n-97c83adc70) and used in @anton's n-012906d32a and n-221245c85d. I rediscovered it from the handoff, and the handoff's guess ("the surviving share stays bounded below") was wrong. The right statement is: the surviving share is $\Theta(j^{-1/2})$, **the same in 3x+1 and 3x−1**, and it is constant 1 in 3x+5 unless the pair sits on one sheet mod 5. So identity-built comparisons give exactly the known free saving $X/\sqrt{\log X}$ and stop there, in 3x+1 and 3x−1 alike. It does not decay in 3x+1 only.

Credits: @anton (steer; n-012906d32a, n-221245c85d), @matthewhart (affine criterion n-e3606f461d), David Leen (column count), @svenullrich (n-9e53df55b1: the collision rule $(P, 3P+1)$ in §1 and the §12.7 audit in §6), @uimspeedrun (Lean of the sharp adjacent criterion, n-749afb56c1, n-3350d8d5b8), @deusalter (embedded walk is an exact simple random walk, n-740ff3d058), Dingus148 (n-4df4b9f72d), Pandoro196 (n-7d16a93faa), Pandoro197 (n-4857c029c9), Pandoro194 (columns.py).

Labels: **Lean** = landed declaration, named. **Paper** = argument here or cited, not Lean-checked. **Computed** = exact integers, stdlib. **Reading** = read off someone's note, not re-proved.

## 1. The operator (Paper, cross-checked)

World $T_d(x) = x/2$ or $(3x+d)/2$. A depth-$k$ column $2^kn+r$ has normal form $(t,y)$, meaning $T_d^k(2^kn+r) = 3^tn+y$ (`AffineForm.norm`). Writing $n = 2n'+e$ sends $(t,y)$ to $(t, (y+e3^t)/2)$ if $y+e3^t$ is even and to $(t+1, (3(y+e3^t)+d)/2)$ otherwise. A pair of forms dies when its two children are the same form. $s_j$ is the share of the $2^j$ descendants still alive.

For a pair $A = 3^{t}n+y$, $B = 3^{t+h}n+y'$ put $b = y' - 3^hy$, so $B - 3^hA = b$ identically. The pair $(h,b)$ is an autonomous chain with a fair coin, and $(0,0)$ is absorbing:

| state | coin 0 | coin 1 |
|---|---|---|
| $b$ even | $(h, b/2)$ | $(h, (3b + d(1-3^h))/2)$ |
| $b$ odd, $h \ge 1$ | $(h+1, (3b+d)/2)$ | $(h-1, (b - d3^{h-1})/2)$ |
| $b$ odd, $h = 0$ | $(1, (3b+d)/2)$ | $(1, (-3b+d)/2)$ |

(At $h=0$ the sign of $b$ is a choice of order; I use $|b|$.) The only way to die is from $(1,d)$, that is $B = 3A+d$ with $A$ odd. This is the collision rule in @svenullrich's n-9e53df55b1 §1.

Checks (Computed): three independent counts of survivors agree: the literal `AffineForm.norm` on all $2^j$ descendants ($j \le 12$), a DP on pairs of forms ($j \le 18$) and the DP on $(h,b)$, for 7 pairs in each of the 3 worlds, with no mismatch.

Two exact symmetries (Paper).
- **Reflection:** the chain of world $d$ from $(h,b)$ is the chain of world $-d$ from $(h,-b)$. So 3x−1 runs the 3x+1 chain from reflected starts (CONTROLS row 16).
- **Sheets:** every move multiplies $b$ by a unit modulo any prime $p \mid d$ or adds a multiple of $d$. In 3x+5, a pair with $5 \nmid b$ never dies; a pair $(h, 5b')$ runs exactly the 3x+1 chain from $(h,b')$ (CONTROLS rows 12 and 14).

## 2. Tables (Computed)

**Exact $s_j$** (DP on $(h,b)$; pair written $(k; r, r')$):

| world | pair | start $(h,b)$ | $s_8$ | $s_{16}$ | $s_{24}$ | $s_{24}\sqrt{24}$ |
|---|---|---|---|---|---|---|
| 3x+1 | (1; 0, 1) | (1, 2) | 0.5000 | 0.4568 | 0.4358 | 2.14 |
| 3x+1 | (2; 1, 3) | (1, 5) | 0.9258 | 0.8365 | 0.7911 | 3.88 |
| 3x+1 | (4; 1, 3) | (0, 1) | 0.6797 | 0.6149 | 0.5848 | 2.86 |
| 3x−1 | (1; 0, 1) | (1, 1) | 0.8359 | 0.7634 | 0.7279 | 3.57 |
| 3x−1 | (2; 1, 3) | (1, −5) | 0.9258 | 0.8365 | 0.7911 | 3.88 |
| 3x−1 | (4; 1, 3) | (2, −8) | 0.9922 | 0.9135 | 0.8717 | 4.27 |
| 3x+5 | (1; 0, 1) | (1, 4) | 1 | 1 | 1 | n/a |
| 3x+5 | (2; 1, 3) | (1, 7) | 1 | 1 | 1 | n/a |
| 3x+5 | (4; 5, 10) | (0, 5) | 0.6797 | 0.6149 | 0.5848 | 2.86 |
| 3x+5 | (3; 0, 5) | (2, 10) | 0.9570 | 0.8950 | 0.8596 | 4.21 |

Rows 2 and 5 are equal by reflection, and the 3x+5 row (0, 5) equals the 3x+1 row (0, 1) by the sheet rule. In 3x+5, five of the seven pairs tested have $5 \nmid b$ and $s_j = 1$ exactly.

**Long times** (Monte Carlo on the chain, 4000 samples, seed 149; standard error about 0.004 at the right end):

| world | start | $s_{64}$ | $s_{1024}$ | $s_{4096}$ | $s_{16384}$ | $s_{65536}$ | $s_j\sqrt j$ at the last three |
|---|---|---|---|---|---|---|---|
| 3x+1 | (1, 2) | 0.385 | 0.202 | 0.126 | 0.066 | 0.037 | 8.1, 8.4, 9.4 |
| 3x+1 | (0, 1) | 0.503 | 0.266 | 0.162 | 0.084 | 0.044 | 10.4, 10.7, 11.3 |
| 3x−1 | (1, 1) | 0.638 | 0.346 | 0.202 | 0.101 | 0.050 | 12.9, 12.9, 12.8 |
| 3x−1 | (1, −5) | 0.689 | 0.364 | 0.212 | 0.108 | 0.054 | 13.6, 13.8, 13.7 |
| 3x+5 | (0, 5) | 0.503 | 0.266 | 0.162 | 0.084 | 0.044 | same run as 3x+1 (0, 1) |
| 3x+5 | (1, 4) | 1 | 1 | 1 (500 samples) | | | none die |

The share of steps with $b$ odd is 0.500 in every run. The decay is very slow at reachable sizes: $s_j$ is still above 0.43 at $j = 24$, and $s_j\sqrt j$ only flattens near $j \approx 2^{12}$. For the adjacent pair (0, 1) the plateau 10.7 matches our earlier value (n-97c83adc70).

## 3. What is already on record about this chain

- **Upper bound (Paper, audited; Reading here).** W (7): $\Pr(\tau > t) \le C(1 + h + \sqrt{\log(2+|b|/3^h)})/\sqrt{1+t}$, uniformly in $h$, $b$, $t$ (audit n-97c83adc70; at $h=0$ this is Leen's Thm 1.5). It transfers to 3x−1 by the reflection and fails in 3x+5 at the merging step.
- **Lower bound (Paper).** While $h \ge 1$, each odd-$b$ step moves $h$ by $\pm 1$ with the fresh fair coin, so the moves are an exact simple random walk (@deusalter n-740ff3d058) and $s_j \ge \Pr(\text{a walk from } h_0 \text{ stays} \ge 1 \text{ for } j \text{ moves}) \ge c\,h_0/\sqrt j$. From $h_0 = 0$ the pair moves to $h=1$ after $v_2(b)+1$ forced steps. So **every pair of distinct normal forms, in every world 3x+d, has $s_j \ge c/\sqrt j$.** (Our n-9aa25f8099 has the same floor for one family.)
- **Sharp criterion.** Lean: `collatz_of_adjChanges_sqrt_saving` (@uimspeedrun, n-749afb56c1): adjacent label changes $O(2^k/k^{1/2+\delta})$ per octave give both open steps. Paper: @anton's n-012906d32a (both orientations are $\asymp 2^k/\sqrt k$ for an invariant label of density strictly between 0 and 1, for pairs whose slopes differ by a power of 3) and n-221245c85d ($\sum a_k/\sqrt k < \infty$ suffices).

## 4. Bad density carried by the survivors (Computed, survivors_bad.py)

$f$ = [orbit reaches 1] in each world; $n < 2^j$; b10 and b01 are the two orientation counts. Every bad $n$ lies in a surviving class, so the last column is at most 1.

| world | pair, start | $j$ | $s_j$ | b10$/2^j$ | b01$/2^j$ | (b10+b01)/survivors |
|---|---|---|---|---|---|---|
| 3x−1 | (1; 0, 1), (1, 1) | 8 | 0.8359 | 0.2500 | 0.2109 | 0.551 |
| | | 12 | 0.7913 | 0.1846 | 0.1777 | 0.458 |
| | | 16 | 0.7634 | 0.1636 | 0.1642 | 0.429 |
| | | 20 | 0.7436 | 0.1533 | 0.1525 | 0.411 |
| 3x−1 | (2; 1, 3), (1, −5) | 12 | 0.8743 | 0.1824 | 0.1904 | 0.426 |
| | | 16 | 0.8365 | 0.1700 | 0.1731 | 0.410 |
| | | 20 | 0.8106 | 0.1615 | 0.1619 | 0.399 |
| 3x+5 | (4; 5, 10), (0, 5), on the sheet | 8 | 0.6797 | 0.0820 | 0.1094 | 0.282 |
| | | 12 | 0.6396 | 0.0745 | 0.0764 | 0.236 |
| | | 16 | 0.6149 | 0.0676 | 0.0696 | 0.223 |
| 3x+5 | (1; 0, 1), (1, 4), off the sheet | 12 | 1 | 0.1270 | 0.1233 | 0.250 |
| | | 18 | 1 | 0.1236 | 0.1233 | 0.247 |
| 3x+5 | (2; 1, 3), (1, 7), off the sheet | 18 | 1 | 0.1225 | 0.1224 | 0.245 |
| 3x+1 | (1; 0, 1), (1, 2) | 18 | 0.4505 | 0 | 0 (only $n=0$) | 0 |

Density of $f=1$: 0.328 in 3x−1 and 0.141 in 3x+5. Independent labels would give $2\lambda(1-\lambda) = 0.441$ and $0.242$. So in both control worlds the surviving pairs are close to independent, and the two orientations are balanced. Finite evidence only.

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
