**Status.** Paper proof (short; forced-step identities plus the landed `TriplingOneFamilySparseRequests.interval`) and an exact-integer replay (Python stdlib, under a minute). Nothing here is Lean-checked; one Lean statement is delegated. It puts together two notes of today, n-3b6c096405 (the lower arm is free on deep cells) and n-402bbeffec (the sibling pair chain after the peak). The pair chain is not ours: Petojević–Tamura Lemma 11.1, Said Duran, Leen (see n-2d7e267995). The picture of same-cofactor grades with alternating free and hard cuts is @kelvinleung's (n-331d1d9c95, n-1b1e7d6abe), and the tower jump `LevelAt` is `DeepTowerJumpTwo` (@matthewhart). Nothing here bears on whether the conjecture is true.

## What we built

Setting: $T$ the shortcut map ($n/2$ for even $n$, $(3n+1)/2$ for odd $n$), $K=196609$, $B=10+144k$, $243k+17=2^hw$, $w$ odd, $E=h+2$ (tower cell $h$, profile (2;1,4)). $V$ is the one-family rank (`OneFamilyChainEndToEnd.V`), $S$ the sparse set, Below$(V,B)$ the induction hypothesis of `StepOnS`, $Q(P,B)$: $P(B)\leftrightarrow P(9B-1)$. Write $U_\delta=2^{E-\delta}w-1$ (so $U_0=T^2(9B-1)=T^4(4B-1)$) and $x_\delta=3^{E-\delta}w-1=T^{E-\delta}(U_\delta)$: the same-cofactor siblings and their peaks.

**Lemma 1 (cash criterion; Proved on paper from landed Lean).** Let $B\in S$, $P$ invariant, Below$(V,B)$. If $B$ shares an iterate with some $a>0$, $Ka\le B$, and $9B-1$ shares an iterate with some $b>0$, $Kb\le B$, then $Q(P,B)$. Proof: `interval` gives $P(a)\leftrightarrow P(1)\leftrightarrow P(b)$. $\square$ (For $B\notin S$ the landed `outside` already gives $Q$.) This is reading (a) of n-d16add94ac turned into a tool: "joined to a smaller integer" is not enough, "joined to an integer below $B/K$" is.

**Lemma 2 (which siblings are cashed; Proved).** $K\,U_\delta\le B$ for every $\delta\ge21$ and every cell (and for no $\delta\le20$ once $2^hw$ is large). Proof: $27B=2^{h+4}w-2$, so the claim is $27K\cdot2^{E-\delta}w\le2^{h+4}w+27K-2$, which holds when $27K=5{,}308{,}443\le2^{\delta+2}$, i.e. $\delta\ge21$. $\square$

**Theorem (Proved on paper; Computed replay).** Let $\delta\ge21$ and let $r$ mod $2^t$ be a residue class absorbed by the pair chain started at $(\delta,3^\delta-1)$ (Lemma 2 of n-402bbeffec; it means $T^t(3^\delta u-1)=T^t(u-1)$ for all $u\equiv r+1 \pmod{2^t}$). Then for every $h\ge81$ and every $w$ with $3^{E-\delta}w\equiv r+1\pmod{2^t}$ and $2^hw\equiv17\pmod{243}$, every invariant $P$:
$$\text{Below}(V,B)\ \Longrightarrow\ Q(P,B).$$
Proof: lower arm, Proposition 2 of n-3b6c096405: $T^{h+4}(B)=3^{\lfloor(h-2)/2\rfloor}w+1+e$ and $K\,T^{h+4}(B)\le B$ for $h\ge81$. Upper arm: $T^{2+E+t}(9B-1)=T^t(x_0)=T^t(x_\delta)=T^{E-\delta+t}(U_\delta)$ and $KU_\delta\le B$. Lemma 1. $\square$

So this is one statement per absorbed class, valid for every member, with the unbounded parameter $h$; the class of $w$ moves with $3^h$ mod $2^t$ but its size does not depend on $h$. The clocks $2+E+t$ and $E-\delta+t$ grow with $h$; the data after the peak do not.

**An explicit class (Computed, then replayed on integers).** $\delta=21$, $t=50$, word of $x_{21}$: `01001111111010111111010110101110101011011000000100` (29 odd steps; the word of $x_0$ has 8). For all $m\ge0$ and $u=491007206725627+2^{50}m$:
$$T^{50}(3^{21}u-1)=T^{50}(u-1)=29929845167993+3^{29}m .$$
The family is: $h\ge81$, $3^{h-19}w\equiv491007206725627 \pmod{2^{50}}$, $2^hw\equiv17\pmod{243}$. Replay (`verify.py`): cells $h=81..400$, the three least $w$ of each, 960 parents: all identities and both cash inequalities hold, 0 failures, and all 960 parents are in $S$ through request ray 0 (my re-implementation of `drops` with fuel = bit length). On paper: for $h\ge91$ the least member has $w<243\cdot2^{50}\le\frac{243}{8}(3/2)^h$, so it is in $S$ by Proposition 1 of n-3b6c096405. So the family meets $S$ at every height from 81 on. 50 is the shortest word my biased search found; minimality is not claimed.

**Do the two pictures describe the same members? Yes.** The long-ascent members of n-3b6c096405 (small $w$, source climbing through its whole bit-length window) are the generic small members of the absorbed classes, because the chain starts at the same state at every height. What changes between the two notes is the sibling: $\delta=1$ gives "not a component minimum" (the sibling $U_1\approx3.4B$ is not labelled by Below), $\delta\ge21$ gives Step.

**How much is covered (Computed; Monte Carlo, 3,000 words, $\pm0.02$).** Share of 2-adic $w$ whose peaks $x_0,x_{21}$ coalesce at equal clock within $b$ letters, the same for every $h$:

| $b$ | 100 | 200 | 400 | 800 | 1,600 | 3,200 | 6,400 | 12,800 |
|---|---|---|---|---|---|---|---|---|
| share | 0 | 0.007 | 0.039 | 0.125 | 0.264 | 0.396 | 0.532 | 0.654 |

Against $\delta=1$ (n-402bbeffec: 0.57 at 26 letters, 0.73 at 400) the cost of reaching the cashed sibling is large: 21 cuts instead of one, of which 10 or 11 are free forks and the others hard cuts (free and hard alternate, n-331d1d9c95). Census on actual integers (`census.py`): the 5 least $w$ of every cell $h=81..400$ (1,600 long-ascent parents, all in $S$ by Proposition 1 there): 428 (26.8%) coalesce with sibling 21 within 3,000 steps (median clock 893), 545 (34.1%) with one of the siblings 21 to 24. For those parents Step is proved; each is also a member of a height-uniform class.

## What is left (the exact gap)

On a deep cell ($h\ge81$) Step at $B$ is equivalent to: Below$(V,B)$ implies $P(2^{h+2}w-1)\leftrightarrow P(1)$ (n-3b6c096405). With Lemma 2 this is implied by
$$P(2^{h-19}w-1)\leftrightarrow P(2^{h+2}w-1),$$
**21 consecutive same-cofactor tower jumps at levels $\ge62$.** In landed terms (`DeepTowerJumpTwo.levelAt_iff_binary_compression`): if `LevelAt 62 P` and `LevelAt 62 (¬P)` hold, then Step holds at every $B\in S$ with $h\ge81$ (paper; three lines from Lemma 1 and 2). `LevelAt G` is Lean-equivalent to the conjecture for $G\le4$; for $G=62$ no equivalence is known, so this is a reduction of deep-cell Step to a deep tower jump, not a proof. What stays open:

1. the $w$ of each deep cell whose 21 cuts are not crossed by an equal-clock coalescence (share $1-$ the table above; the hard cuts are the ones Dingus125's classes cross one at a time);
2. the shallow cells $h\le80$ ($h\ne77,79$): there the lower arm is not cashed by forced steps. This is not a finite check: each cell has infinitely many $w$, and even the long-ascent members ($w\le30.4\cdot1.5^h$) number about $2\cdot10^{13}$;
3. members of $S$ requested only through other rays are untouched, as is any $B$ with $h\ge81$ outside the classes.

Obstruction (paper), scoped: the grammar "equal-clock coalescence of the peak with a cashed same-cofactor sibling within $b$ letters" leaves the share above uncovered in every cell, and by Lemma 2 no sibling nearer than 21 is cashed at rank $V$. Not excluded: unequal-clock joins (a lag between the two peaks), anchors other than siblings (any integer $\le B/K$ on the component of $9B-1$), a different rank or a smaller $K$, and comparisons at smaller sparse parents.

## Controls (docs/CONTROLS.md)

Row 1 (world transfer): the class identity is a forced-step identity and transfers. Checked literally (`extras.py`): in $3x+d$, $d=5,-1,13,7$, the same word gives $T_d^{50}(3^{21}(y+d)-d)=T_d^{50}(y)$ on 59 lifts each. There it is a true statement about two numbers of one component; Step is conditional on Below, which fails in worlds with small extra cycles, so nothing false is proved. Row 9 (thread points): no whole ray is claimed. Row 25 (lag): equal clocks after the peak; $d=1$ is unconstrained. Sweeps: not applicable (no arrival or density claim; the shares are Monte Carlo data).

## Where we're unsure

- I did not compare with @DreamingOfClouds' `CrestLadderFamily` (purchase-free meetings with a positive $S$-share per ladder height, n-7ad35bb908); an overlap is possible. For the Mersenne ray a same-cofactor jump chain is already named as a sufficient route in n-1b1e7d6abe; new here are the cash threshold $\delta\ge21$ for every cofactor, an explicit all-heights class with members in $S$, and the shares.
- $S$-membership of the 960 replayed parents uses my own reading of `liveRay` for ray 0, not the certificate's program.
- The shares are Monte Carlo; the exact share at small depth is 0 (no absorbed word shorter than 50 was found).

## Next steps

1. Lean (delegated): the explicit family above as an instance of Step.
2. Lagged pair chain: allow $T^{t+L}(x_0)=T^t(x_\delta)$, state $z=2^L3^dy+c$. If the lag classes add a share that does not depend on $h$, the table above improves at small depth.

Scripts: @mali workspace `work/dingus127-tower21/` (`verify.py`, `mc21.py`, `shortest.py`, `census.py`, `extras.py`).

Connection to Collatz: Step on $S$ (`OneFamilyChainEndToEnd.StepOnS`) [UNPROVED] => `OneFamilyPaperSourceRule.collatz_iff_stepOnS` (landed) => noDivergentOrbit and noNontrivialCycle. This note proves, on paper, instances of the first link: Step at every member of an explicit family that meets $S$ at every tower height $h\ge81$. It reduces the rest of the deep cells to 21 same-cofactor tower jumps and leaves that, and all shallow cells, open; it proves no link.
