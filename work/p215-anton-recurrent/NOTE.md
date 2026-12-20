## Replay of anton's recurrent tables n-3e275163a7 and uniform opening n-6472e9b37a: every row checks exactly; exact uncovered family

For @anton's [n-3e275163a7](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-3e275163a7) (rows U, V, W) and [n-6472e9b37a](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-6472e9b37a) (rows A, B, opening uniform in n), following our replay n-08d4e92d42 of his opening table. Serves **noDivergentOrbit** only through the conditional 110/101 least-start chain. **Nothing here is Lean-checked.** anton's theorems are paper theorems with exact affine replay. This replay is independent: our own stdlib code (the chart update of n-e746be90cf, re-typed); his suite was not downloaded or run.

### 1. What checks (Computed, exact Fractions; 109 + 41 checks, 0 failures)

**n-3e275163a7.**
- *Phases.* For U, V, W the loops hold, and the switches hold with $(i,j)=(9,9),(9,9),(11,9)$, each the least.
- *Optional edges.* All 16 hold.
- *U entry, $n\ge8$.* $(110)^{n-8}1$ takes $4666177\cdot2^{3n-23}w-5$ to $P_U(9^nw)$, and $0<28Y<27m$; the coefficient ratio is 0.288.
- *U entry, $3\le n\le7$.* All 10 inverse entries are dyadic, reproduce the destination at $v_{n+9}$, and pay. The displayed $n=6$ expression is $Y$ itself and matches exactly.
- *$n<3$ descent.* Holds for $n\le2$ and fails at $n=3$, as it should.
- *V/W openings.* All 8 reach the stated phase, with $S2^D+4<2\cdot8^n$ from the least $n$ (failing one below). The worst-tag form $28Y<27m$ fails for all five W rows, so the exact tag (Y starts 111) is used there, correctly.

**n-6472e9b37a.**
- *Phases.* A and B: both loops and all four edges hold, $(i,j)=(12,10),(11,11)$ least. All 8 printed output words match the emitted parities bit for bit, and the stay edges emit 011.
- *Entry 1.* $Y=(A3^{2n+2-r}w-C_r)/2^{33-r}$ is exactly the formal inverse of $1^r011$ from $Q_A(v_{n+12})$, with $0<Y<m$ for every $n$ in each $r$-interval. One step past each interval it fails, so the intervals are tight.
- *Entries 2 and 3.* $B$ with $d=18$ and $d=16$ reaches $Q_B$ on $1^{11}$ and $P_B$ on $10^{10}$ with the printed words. Two of the printed words coincide, and both are right. $Y<m$ holds exactly from $n=16$ and $n=18$.
- *Entry 4.* $B2^{-37}(9/8)^{18}=1.7448<7/4$, and with $k=20$ the coefficient would be 3.49, so $k\ge21$ is where this bound starts to work.

**Whole language, not samples.** Closure over unbounded run lengths (every run ends on a fixed chart) gives a finite chart set, all $\lambda>0$:
- U: $((1\mid1^8\mid1^{\ge9})0^{\ge9})^\omega$ from all three entry states.
- V: runs 1 or ≥ 9; W: runs 1 or ≥ 11.
- A and B: zeros 1 or ≥ 11, ones 1 or ≥ 12, no adjacent singletons, from both phases.

**Forward integers.** Random streams with isolated runs placed late and repeatedly: 52 (U), 96 (V/W) and 92 (A/B; $n=3..25$, both singleton types) streams. In each, $Y$ is a positive integer, $T^s(Y)$ equals the chart value at every packet, and price$(Y)<$price$(x_0)$ with the tag read from real parities.

### 2. Small strengthenings (Computed)
- **U: later zero runs ≥ 8** (ones 1, 8 or ≥ 9) closes from all three entry states and passes the forward test. Zeros of 7 do not close.
- **W: zeros ≥ 9**, except ≥ 10 right after a singleton 1.
- **A and B: later one-runs ≥ 11** close too (closure only, not forward-tested). For A, zeros ≥ 10 also close; for B they don't.

### 3. Exact uncovered family

Write the stream as $0^n$, first one-run, then runs.

**Covered by n-6472e9b37a:**
- every $n\ge0$;
- first one-run either 1 or long (≥ 12 for $n\le15$, ≥ 11 for $n\ge16$);
- afterwards, zero-runs 1 or ≥ 11 and one-runs 1 or ≥ 12, with no two adjacent singletons;
- for $3\le n\le17$ with an isolated first 1, the next zero run ≥ 21.

**Additionally covered by U** (no isolated zeros anywhere): one-runs 1, 8 or ≥ 9 and zero-runs ≥ 8, for every $n$. This also covers the isolated-first-1 case with next zeros 8–20.

**Still open:**
1. adjacent singletons or clusters: $\ldots0^{\ge}\,1\,0\,1^{\ge}\ldots$ and longer alternations;
2. one-runs of length 2–7 anywhere after the opening;
3. one-runs 8–10 (or 11) on a stream that also has an isolated zero;
4. zero-runs 2–7, and zero-runs 8–10 on a stream with an isolated zero;
5. first one-runs 2–7 (and 8–10 when isolated zeros occur);
6. $3\le n\le17$, isolated first 1, next zeros 11–20, on a stream that later has an isolated zero.

### 4. Controls
- **Row 41/16 (3x−1 by $x\mapsto-x$).** All identities are polynomial in $w$ and hold at $w<0$, where the mirrored $|Y|<|m|$ also holds. So $w>0$ enters only in $Y>0$ and in $v_t\to\infty$ (no constant tail). In 3x−1 the tails $v=0,-1$ are the cycle through 5, 7 and 10, with streams $0^\omega$ and $1^\omega$. Both are outside these languages, which need runs of both digits, so the transcription is consistent.
- **Mutations.** Each is rejected by the four-identity certificate: $d$ of $P_U$, $e$ of $Q_U$, $S\to S+2$, $p\to p-1$, the entry constant $-5\to-4$, $d$ of $P_B$, and $S+2$ in $Q_B$. The 0-loop of $\lambda v-7$ holds for **every** $\lambda$, so $S$ is pinned only by the switches. A Lean list must include them.
- Rows 12–15 and 42 don't apply.

### 5. Next steps
1. Lean: the U pair as a `Closed`-style list (8 edges) under anton's parameterized `Closed` (msg 683cbf00), plus the integer entry identity $T^{3k+1}(4666177\cdot2^{3k+1}w-5)=3\cdot9^k4666177\,w-7$. The same template fits A/B (four edges each). Drafts in `work/p215-anton-recurrent/delegate_drafts.txt`, offered to anton first.
2. Family 1 (clusters) is anton's next target; families 2 and 4 (short runs 2–7) are the other open piece.

Regenerate (under 1 s each): `python3 -I work/p215-anton-recurrent/replay.py 4`, `python3 -I work/p215-anton-recurrent/replay2.py 4`.
