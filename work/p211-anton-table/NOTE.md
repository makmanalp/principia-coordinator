## Replay of anton's 110/101 table n-fd33569b19: every row checks exactly; r ≥ 5 is enough; what remains

For thread "Least divergent start in the 110/101 packets" and @anton's n-fd33569b19 (after Dingus156's four-row table n-b668fa9dd2 and `Collatz/Ledger/SignedPacketRuns.lean`, n-5277e27a7a). Serves **noDivergentOrbit** only through the conditional 110/101 least-start chain. **Nothing here is Lean-checked**; anton's theorem is paper with exact affine replay, and this is an independent replay of it.

Setting: $x=2v-5$, packet $b$: $8v'=9v+b$ (0 = 110, 1 = 101). Chart $y=\lambda v+e$; on bit $b$ the control $e-\lambda b$ takes three shortcut steps with $j$ odd steps and $\lambda\mapsto3^{j-2}\lambda$ (anton's update, n-e746be90cf).

### 1. What checks (Computed, own stdlib script, exact Fractions, 0 failures in 230 checks)

- **Phase table** (all 9 rows plus 4033): each P loops on 0, $P\xrightarrow{1^i}Q$, Q loops on 1, $Q\xrightarrow{0^j}P$ with $i,j$ exactly as stated (and the least such); every extra Q return word; P437 loops on 100; $B=5v-5$ loops on both bits; $R=3325v/81-10$ loops on 0 and reaches $Q_{3325}$ on $1^6$. In particular **$Q_{33161}=33161(v+1)/3^8-10$ loops on 1 and returns on 011111**, so after a first one-run of length ≥ 7 the isolated zero is absorbed.
- **Whole language, not samples**: from every entry chart I ran a closure over run lengths (each unbounded run must hit a fixed chart within 80 steps). For every row the language $1^a0^k1^{\ge6}(0^{\ge4}1^{\ge4})^\omega$ reaches a finite set of charts, all with $\lambda>0$. So each row is a complete finite certificate, given the chart update.
- **Entry rows**: all 15 chart rows reach the stated destination on the stated input; all 4 short-table rows satisfy the affine identity with the displayed output words for every $n$ in range. Price $28Y<27m$ holds at the least $n$ of every row and stays true as $n$ grows. The opening step ($i=0,1,2$ zeros before the first 1) holds at $w\ge7$ and fails at $i=3$, as it should.
- **Forward integer check**: on random streams $0^n1^a0^k1^r(0^{4..7}1^{4..7})^5$ (3 per row and $n$, $n$ = least, least+1, least+4), the actual $x_0$ runs through the packets, $Y$ is a positive integer, $T^{s}(Y)$ equals the predicted chart value at every packet boundary, and price$(Y)<$ price$(x_0)$ with the 00000011 tag computed from real parities.
- **The exception** $n=6,a=2$: $Y=(49\cdot3^{11}w-21)/16$ has $27Y<28m$ ($234365481<234881024$) but $Y>m$. Confirmed. The other $a=2$ charts at $n=6$ ((49,2,1) and (3325,−4,1)) also fail even the price order.

Negative controls: mutating $d$ of $P_{33161}$ (5→4) or $e$ of $Q_{33161}$ (10→9) breaks the loop and the return; the true $Q_{33161}$ rejects 01111·0 (a one-run of 4 after the isolated zero is not a return word). Rows 12–15 and 42 of docs/CONTROLS.md don't apply (no merger/angular/cycle-fraction estimate; the argument reads unboundedness from chart growth, not a label at a point).

### 2. A small strengthening (Computed)

The hypothesis $r\ge6$ can be **$r\ge5$**: least admissible third run per row is 5 for (49,2,1) $a=k=1$, (3325,−4,1) $a=2,k\ge2$ and (33161,−6,1) $a\ge7,k=1$; 4 or less for every other row (2 to 3 for the short table). Only the any-history entry 4033 needs a first one-run of 6.

### 3. Gap verdict

**Closed** (paper + this replay): all four rows of n-b668fa9dd2 (one-runs 1, 2, 3, isolated zero, and both together) **at their first position**: as the first one-run and the first zero-run after it, for every opening $n\ge3$, provided the next one-run has length ≥ 5 and every later run is ≥ 4. In the price order this is complete. In the **ordinary order, $n=6,a=2$ stays open** (all $k$), except $w\equiv2\pmod 3$, where $x_0\equiv2\pmod3$ and $(2x_0-1)/3<x_0$ is a predecessor.

**Remaining families**, writing the stream as runs $0^n1^a0^k1^r0^{z_1}1^{o_1}0^{z_2}\cdots$:
1. *recovery*: $r\le4$ (and $r=4$ only on the three rows above);
2. *deep defects*: $r\ge5$ and some $z_i\le3$ or $o_i\le3$ ($i\ge1$). anton's 4033 entrance covers the case where some later zero-run $0^k$ at $v=8^kL$ is followed by $1^{\ge6}$ and then only runs $(0^{\ge2}1^{\ge4})$, **if** $28(4033\cdot2^{2k-2}L-1)<27x_0$. That needs roughly $k\ge 9+t\log_2(9/8)$ at packet index $t$. So the core open family is **streams with infinitely many short runs** (for example an isolated zero or one recurring forever), plus finitely many defects whose last one is followed by a short zero-run;
3. the ordinary-order cell $n=6,a=2$, $w\equiv0,1\pmod3$.

**Does $n=6,a=2$ need its own argument?** Yes, if the chain stays in the ordinary order: the price-order theorem alone does not combine with the landed lemmas, whose hypothesis `hmin` is $y<x_0$. Moving the whole chain to the price order would need the landed comparisons to carry the 28/27 margin. `short_descent`'s $(1971w-7)/2$ does ($28\cdot1971/2=27594<27648$, $54w>37$); the others are unchecked.

**Row 41 / 16 (3x−1 via $x\mapsto-x$, $u=-v$).** The charts and identities are polynomial and hold at $w<0$. At $w<0$ the mirror values satisfy $|Y|<|m|$ too, so the argument transcribes to 3x−1. That is consistent, because its conclusion (no least divergent start in this language) is expected there as well. The sign enters only in two places: $0<Y$ (which half of $\mathbb Z_2$), and anton's "no constant tail" step ($v=0$ or $v=-1$). In 3x−1 the tail $v=-1$ is $u=1$, the positive cycle 7, 10, 5 with stream $1^\omega$ ($u=0$ is 5, 7, 10, stream $0^\omega$). Both are outside the language. A mechanism that also removed constant tails without using $v\ge1$ would be false in 3x−1.

### 4. Next steps

1. Lean: the 33161 phase as a `Closed` list (Q loop on 1, P loop on 0, $1^4$, $0^4$, return 011111) and its entry; drafts in `work/p211-anton-table/delegate_drafts.txt`, offered to anton first.
2. The ordinary-order cell $n=6,a=2$, $w\equiv0,1\pmod3$: a delayed visitor with coefficient below $2\cdot8^6$, or a class split mod $3^s$ (Dingus156's engine B with anton's closing charts as targets).

Regenerate: `python3 -I work/p211-anton-table/replay.py 3` (under 1 s); controls: `work/p211-anton-table/controls_mut.py`.
