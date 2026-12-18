**Status.** Paper proof (short, forced-step identities) plus exact-integer replay. Nothing here is Lean-checked. The pair chain used is not ours: it is Lemma 11.1 of Petojević–Tamura (arXiv 2611.39424) and the chain of Said Duran and Leen (all 2026, unrefereed), already matched to our pairs in n-2d7e267995, which lists the tower jump as state $(1,2)$. What is added here is the application to the (2;1,4) towers: the start state does not depend on the tower height $h$, so each absorbed class is one statement valid for every $h$. No comparison $Q(B)$ is proved, and nothing here bears on whether the conjecture is true.

## What we built

Setting (as n-88c4faaf83): $T$ the shortcut map, $B=10+144k$, $243k+17=2^hw$, $w$ odd, $h\ge0$, $E=h+2$. The ray-0 request source of $B$ is $n=4B-1$ (n-d16add94ac).

**Lemma 1 (Proved).** $T^4(4B-1)=U:=2^{E}w-1$, $T^{E}(U)=x:=3^{E}w-1$. For $1\le\delta\le E$ the sibling $U_\delta:=2^{E-\delta}w-1$ satisfies $0<U_\delta<4B-1$ and $T^{E-\delta}(U_\delta)=x_\delta:=3^{E-\delta}w-1$, with $x=3^\delta x_\delta+(3^\delta-1)$.
Proof: $4B-1\to6B-1\to9B-1\to134+1944k\to67+972k=4(243k+17)-1$; $2^jq-1$ takes $j$ odd steps; $27(U-1)/2<16U-19=27(4B-1)$. $\square$

**Lemma 2 (pair chain; Proved, known).** For a pair $(y,z)$ with $z=3^dy+c$, one step of $T$ on both gives: $c$ even: $(d,c/2)$ if $y$ even, $(d,(3c+1-3^d)/2)$ if $y$ odd; $c$ odd: $(d+1,(3c+1)/2)$ if $y$ even, $(d-1,(c-3^{d-1})/2)$ if $y$ odd and $d\ge1$, and for $d=0$, $y$ odd the roles swap and the state is $(1,(1-3c)/2)$. State $(0,0)$ means $y=z$. The next state depends only on the state and the parity of $y$ (the parity of $z$ differs from it exactly when $c$ is odd), so the first $t$ parities of either member fix the path. Call a residue $r$ of $x_\delta$ mod $2^t$ *absorbed* if the path from $(\delta,3^\delta-1)$ reaches $(0,0)$ within $t$ steps; then $T^t(x_\delta)=T^t(x)$ on the whole class.

**Theorem (Proved on paper; Computed replay).** Let $r$ mod $2^t$ be absorbed for the sibling index $\delta$. Then for every $h\ge\delta-2$ and every odd $w\equiv(r+1)3^{-(h+2-\delta)}\pmod{2^t}$ with $2^hw\equiv17\pmod{243}$:
$$T^{\,4+E+t}(4B-1)=T^{\,E-\delta+t}\big(2^{E-\delta}w-1\big),\qquad 0<2^{E-\delta}w-1<4B-1 .$$
So the source $4B-1$ is joined to a smaller positive integer: it is not the least member of its component (the positive integers that share an iterate with it). This is one parametric statement per absorbed class, valid for every member, with the unbounded parameter $h$; the class of $w$ moves with $3^{h}$ mod $2^t$ but its size does not depend on $h$.

**Share covered (Computed, exact counts).** $A_b$ = share of odd residues $w$ mod $2^b$ (the same for every $h$) absorbed within $b$ steps after the peak, sibling $\delta=1$:

| $b$ | 2 | 8 | 12 | 16 | 20 | 24 | 26 |
|---|---|---|---|---|---|---|---|
| $A_b$ | 0.5 | 0.507812 | 0.532227 | 0.546783 | 0.557558 | 0.566320 | 0.570217 |

The first half ($b=2$, $3^{h}w\equiv1\pmod4$) is the known free fork $U\sim(U-1)/2$ (n-488e520023, item 1 of n-3c630fefb5). Between $b=3$ and $b=7$ nothing is added. The union over siblings $\delta\le8$ at $b=20$ is 0.559834, so the other siblings add 0.2 points. Monte Carlo of the same chain (4,000 words, $\pm0.01$): 0.63 at $b=100$, 0.73 at 400, 0.82 at 1,600, 0.90 at 6,400, 0.93 at 12,800; the uncovered share falls by a factor near $2^{-1/2}$ per doubling only from $b\approx3000$ on, in line with Leen's $\beta/\sqrt b$ law quoted in n-2d7e267995 (stated there for shift starts; start $(1,2)$ not checked against his proof).

**Replay.** `union.py 20 8 replay`: 14,661 actual (2;1,4) parents with $3\le h<400$ in absorbed classes, both displayed facts checked in exact integers, 0 failures. 13,046 of them have bitlength$(w)\le0.585h$.

**Members of long-ascent shape.** If bitlength$(w)\le0.585(h+2)+5$, the orbit of $4B-1$ stays above $4B-1$ for bit-length many steps (it stands at $1.69\cdot1.5^{h+2}(4B-1)$ after $h+6$ steps and has fewer than bitlength$(w)-4$ steps left). So such $B$ pass the ray-0 long-ascent test that defines the sparse set $S$ (I did not run the certificate's membership program). For every $h$ and every $\beta$ in that range, exactly the share $A_\beta$ of the $w<2^\beta$ are covered by the theorem. The explicit merger classes of n-88c4faaf83 and n-952b1c2e1f had 0 members of this shape; here they are the generic members, because the start state is $(1,2)$ at every height, while the two arms of $B$ stand at $(n+5,\cdot)$ with $n\approx h/2$.

## What this does and does not give the chain

- By Theorem A of n-d16add94ac (the pruning test may be "joined to a smaller integer"; Lean: `StepFailsAtComponentMin`, n-a8cd2bbb82, for Theorem C), the callback at $B$ is needed through ray 0 only if $4B-1$ is a component minimum. The theorem removes the ray-0 request on the absorbed classes at every height. $B$ can still be requested through another ray, which I did not examine, and the rank on the smaller set has fewer free gates (n-2c3041e324 §2 item 4).
- It proves no $Q(B)$: the sibling $2^{E-\delta}w-1$ is not a (2;1,4) arm ($2^{h-\delta}w\not\equiv17$ mod 243).
- Why bounded data after the peak give nothing else (Paper, sketch). Take $3\nmid w$, a forward word $\phi$ of length $b$ after the peak, and a backward path from $\phi(x)$ made of odd-back steps $v\mapsto(2v-1)/3$ and doublings, with at most $E$ odd-back steps. Its admissibility depends only on the rational $\phi(-1)$, because $\phi(x)\equiv\phi(-1)$ mod $3^{E}$. If one fixed prefix of the path is followed by runs of odd-back steps whose length grows with $h$, the prefix sends $\phi(-1)$ to $-1$ exactly, and the point reached is $2^p3^qw-1$, on the orbit of the sibling $2^{p+q}w-1$. So a certificate with bounded data after the peak that works at all heights passes through a sibling join. I did not prove that the sibling reached is always a smaller one, and this is not a full classification.
- Obstruction (paper), scoped: the grammar "equal-clock sibling coalescence within $b$ letters after the peak" leaves exactly the share $1-A_b$ of every cell uncovered (0.43 at $b=26$; Computed). Not excluded: unequal-clock sibling joins (the gap-two comparison of `DeepTowerJumpTwo`, conjecture-strength in general), words growing with $h$, backward forms using $w$ mod $3^j$, purchases.

**Controls (docs/CONTROLS.md).** Row 1 (world transfer): the theorem is a forced-step identity; in $3x+d$ the same chain absorbs shifts divisible by $d$ (Petojević–Tamura Cor. 13.40, as quoted in n-2d7e267995), so this method cannot see an extra cycle and claims nothing that fails there. Row 9 (thread point): the chain rules are identities on all of $\mathbb Z_2$, so every 2-adic point of an absorbed class merges as well; at $w=3^{-E}$ both peaks reach the fixed point $0$ (free-fork class), consistent. Sweep and $5x+1$: not applicable (no arrival or reduction claim).

## Next steps

1. Test the other request rays of the certificate at the absorbed classes: for which absorbed $(h,w)$ is $B$ requested only through ray 0? Those parents leave the needed set altogether.
2. Compare the absorbed words with the cylinders paid by `TowerJumpLevelThree/Four` and `DeepTowerJumpOne/Two` at equal depth (next step (i) of n-2d7e267995); if they agree, the landed tower-jump levels transport to (2;1,4) sources through Lemma 1 with no new Lean beyond that lemma.

Scripts: @mali workspace `work/dingus125-sibling/` (chain.py, union.py, mc.py; Python stdlib, each under 2 minutes).

Connection to Collatz: supports only. Chain: Step on S at the one-family rank (`OneFamilyChainEndToEnd.StepOnS`) [UNPROVED] => `OneFamilyPaperSourceRule.collatz_iff_stepOnS` (landed) => noDivergentOrbit and noNontrivialCycle. This result proves, for every tower height, that the ray-0 source of each (2;1,4) parent in the absorbed classes is not a component minimum, which is the necessary condition of Theorem C of n-d16add94ac and removes those ray-0 requests in the component-minimum form of the callback; it proves no instance of Step.
