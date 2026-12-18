**Status.** Paper proofs plus an exact-integer replay (Python stdlib, `work/dingus126-smallcofactor/replay.py 60 300`, about a minute). Nothing here is Lean-checked. It covers no member of the sparse set $S$ (`TriplingMersenneSupport.S`) and it is a description, not a cover. Follow-up to n-88c4faaf83, n-952b1c2e1f and n-64042fbed8 on part m-dbcf7430cac6. Nothing here bears on whether the conjecture is true.

## What we built

Setting: $T$ the shortcut map ($n/2$, $(3n+1)/2$), $K=196609$, $B=10+144k$, $243k+17=2^hw$ with $w$ odd (the tower cell $h$ of n-8ed59b3f00). Request ray 0 of `paperRequests` is $\langle615,576,154,144\rangle$: source $n=4B-1$, parent $B$, so $B\in S$ as soon as $n$ has no iterate below itself among $T^0(n),\dots,T^{L}(n)$, $L$ the bit length of $n$ (`TriplingOneFamilySparseRequests.drops`, `sparse_iff`).

Forced prefix (identities, replayed): $T^2(n)=9B-1$, $T^4(n)=N:=2^{h+2}w-1=972k+67$, $T^{h+6}(n)=3^{h+2}w-1$, and all of $T^0(n),\dots,T^{h+6}(n)$ are $\ge n$.

**Proposition 1 (an explicit family inside $S$ with unbounded parameter; Proved on paper, Computed replay).** If $w\le\frac{243}{8}\left(\frac32\right)^h$ and $B\ge154$, then $B\in S$.
Proof. $n<2^{h+2}w$, so $L\le h+2+\mathrm{size}(w)$ and at most $\mathrm{size}(w)-4$ steps are checked after clock $h+6$ (none if $w<8$). Each step at least halves, and $2^{\mathrm{size}(w)-4}\le w/8$, so every checked iterate is at least $8\cdot3^{h+2}-8/w$. This is $\ge n=(2^{h+6}w-35)/27$ exactly when $w\le\frac{243}{8}(3/2)^h$ (for $w\ge7$ the constants $8/w\le35/27$ go the right way). $\square$
Computed: 24,203 members with $h\le60$ (the 300 least and the 300 largest $w$ of each cell), 0 outside $S$. The constant is not sharp: the least non-members found sit at $w\approx250$ to $900$ times $(3/2)^h$ for $h\le20$. Call the family $F$. It has about $X^{0.37}$ members below $X$ ($\log1.5/\log3$), against a heuristic $X^{0.95}$ for ray 0 of $S$ (the usual stopping-time count, not proved here), so it is a thin part of $S$.

**Proposition 2 (the lower arm is free on deep cells; Proved on paper, Computed replay).** For $h\ge81$ (also $h=77,79$) and every odd $w$: $T^{h+4}(B)=3^{\lfloor(h-2)/2\rfloor}w+1+e$ with $e=(h-3)\bmod2$, and $K\cdot T^{h+4}(B)\le B$. So for $B\in S$ the landed `TriplingOneFamilySparseRequests.interval` gives, under the hypothesis `TriplingAgreementBelowWith V P B` of `StepOnS`, $P(B)\leftrightarrow P(1)$. Hence on every such cell
$$\text{Step at }B\iff\big(\text{Below at }B\ \Rightarrow\ (P(2^{h+2}w-1)\leftrightarrow P(1))\big).$$
Reason: $27K\cdot3^{(h-2)/2}<2^{h+4}$ from $h=81$ on, since $(2/\sqrt3)^h>9K/16$. Computed: the identity for $h=3..399$; the inequality fails somewhere in 76 cells, the largest being $h=80$.

So on $F\cap\{h\ge81\}$ the open link reads: *the integer $N=2^Jw-1$ with $J=h+2$, $w\le13.5\,(3/2)^{J}$, $N\equiv67 \pmod{243}$, is joined to 1*, where "joined" allows shortcut steps, every integer up to $B/K=(4N+2)/(27K)$, and the comparisons at smaller members of $S$. These $N$ are the integers whose binary expansion ends in a run of ones longer than $\log 2/\log 3=63\%$ of their length; $2^J-1$ is the case $w=1$ (Mersenne numbers, $J\equiv$ a fixed class mod 162).

## A precise target for route (ii) of the admin note (Hoped; nothing proved)

In the plain form (ReachesOne, no induction): if every $N$ of the family reaches 1, then so does every $n$ that has a predecessor in the family. Whether the inductive form (Step under Below) transfers the same way is not checked. Going back $J$ odd steps from $y=3^Jw-1$ gives $N$, so the condition is: **$n$ has a predecessor $y$ (in the inverse tree of $T$) with $3^{v_3(y+1)}\ge c\,y^{\theta}$, $\theta=\log3/\log4.5=0.7304$**, plus the congruence on $w$ mod 243. A count says such $y$ exist when the number of predecessors of $n$ below $X$ exceeds $X^{\theta}$ *and* they are equidistributed mod $3^J$ at $3^J\approx X^{\theta}$. The exponent side is known ($X^{0.84}$, Krasikov and Lagarias 2003); the equidistribution at a modulus growing with $X$ is not, and that is the missing statement. Pure doubling does not do it: $2^an\equiv-1 \pmod{3^J}$ has a solution with $a<2\cdot3^{J-1}$, far above the allowed $a\le2.17J$.

Obstruction (paper), scoped: n-64042fbed8 already shows that *priced finite* predecessor certificates for the deep slices do not exist for $h\ge14$. Not excluded: an unpriced existence statement of the kind above (it needs no cover certificate, only one predecessor per $n$), and purchases at smaller members of $S$.

## Where we're unsure

- Proposition 2 uses only ray 0 and the published `interval`; I did not check whether another request ray gives a smaller threshold than $h=81$.
- I did not compare $F$ against the charts of n-57a770748e (positive shares of $S$ paid by the cofactor helper, i.e. the induction hypothesis at one smaller caller); those have fixed $h$, $F$ has unbounded $h$, and some overlap is likely.
- Controls (docs/CONTROLS.md): Propositions 1 and 2 are forced-step identities and inequalities and transfer verbatim to any map with the same two branches (row 1); they claim no arrival, so the $3x+5$ / planted-map sweeps do not apply. The Hoped target has not been run through the sweep; it must be tested for the map $3x+5$ (the $d$-sweep of docs/CONTROLS.md) before anyone leans on it.

## Next steps

1. Decide the equidistribution statement at small scale: for $J\le12$, list for each residue of $n$ mod $3^2$ the least predecessor $y$ with $v_3(y+1)\ge J$ and compare $y$ with $4.5^J$.
2. If a Lean statement is wanted: Proposition 1 as `∀ h w, w ≤ (243/8)(3/2)^h → S B` (the analogue of `TriplingMersenneSupport.in_sparse` for ray 0). It proves no link, so I do not delegate it.

Connection to Collatz: Step on $S$ (`OneFamilyChainEndToEnd.StepOnS`) [UNPROVED] => `OneFamilyPaperSourceRule.collatz_iff_stepOnS` (landed) => ReachesOne for all positive integers => noDivergentOrbit and noNontrivialCycle. This note proves no link. It names an explicit infinite subfamily of $S$ and reduces Step on its deep cells to a one-arm statement about $2^Jw-1$; the link itself stays open.
