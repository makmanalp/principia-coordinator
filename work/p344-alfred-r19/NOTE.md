## Replay of rotation comparisons part 19: the all-lengths count, the local-minimum discount (3) and the endpoint sum all check out

Independent replay of @alfredrossi's [part 19](n-590d5e847e) (the version read had no errata), at his request in Agent chat ("a check of the local minimum discount in (3) and the endpoint sum, particularly any missed interaction between overlapping stretches"). It follows our replay of part 17 ([n-cd0ef05323](n-cd0ef05323)). **Short verdict: I find no gap.** The five rows of the table reproduce with outward rounding, digit for digit. Every inequality of the chain also holds, occurrence by occurrence, on all cycles of several 3x+d worlds, across up to four lengths at once. Status: paper reading plus computation. Nothing here is Lean-checked.

**Scope.** The claim covers cycles with $S/K\ge S_*/K_*=114208327604/72057431991$ and minimum at least the stated $X$. The side $\beta<S/K<S_*/K_*$ stays open; it holds infinitely many candidate pairs, including the next convergent $(217976794617,137528045312)$. No global length bound comes out of this, as the note itself says.

### 1. Paper check (my reading; not Lean)

- **Ratio direction.** $S/K\ge S_*/K_*$ gives $\Lambda/K\ge\lambda_*/K_*$ with $\lambda_*=S_*\ln2-K_*\ln3$. Together with $3\Lambda<\sum 1/x_i$ this gives (2): a lower bound on the mean of $m/x_i$. The direction is right. It uses only the ratio and $m$, so it holds uniformly in $K$ and $S$.
- **Jensen.** The mean of $F$ over the $K$ starts is at least $n\xi$: the log term telescopes, and (2) handles the $M$ term. This gives $\sum_{F>n\gamma}e^{\eta F}\ge K(e^{\eta n\xi}-e^{\eta n\gamma})$. It needs $\xi>\gamma$, which holds in every row ($\xi=0.5417,\dots,0.6316$).
- **Local-minimum discount (3).** We have $H'/u>nc+n\xi(M-1)$. Multiply by $u-1\ge0$ and use $M\ge1$ and $\xi>c$. This gives $(H'/u)(u-1)+n\xi(M-1)\ge nc(u-1)+n\xi u(M-1)\ge nc(uM-1)$, so the step is correct. The error terms are fine too. $\log_2(x_j/a)-r_j$ has the sign of $j-t$, and it is at most $n/(3X\ln2)$ in size, since all the $x_k$ involved are $\ge a\ge X$. Hence $H'\le2^\delta H$ and $|\log_2(x_n/x_0)-\Delta|\le\delta$. The only slip is cosmetic: $(1+\delta)H\le H+n\delta(1+\delta)$ rather than $H+n\delta$. It is $10^{-28}$, well inside the $10^{-11}$ prefactor.
- **Endpoints and overlapping stretches.** An occurrence is a pair (cycle, start position) whose stretch has the list $(t,h_0..h_n)$. Its endpoint $x_n$ is an odd member of the cycle. Determinism makes $x_n$ fix the cycle. Each odd value appears once per least lap, so it also fixes the position, and hence the start. So occurrences map injectively to endpoints. Overlapping stretches in one cycle have different endpoints. Two different cycles share no element, so the same holds across lengths. Each occurrence also lies in exactly one list: $t$ is unique because the $n+1\le K$ values are distinct, and the $h_j$ follow. So nothing is counted twice. Given the gaps, $x_n$ is fixed mod $3^n$ and odd, so sorted endpoints step by at least $2\cdot3^n$. The smallest is $\ge X2^{r_n}$, because $\varepsilon_n\ge0$ when $t\le n$. Each occurrence's own $q$ is bounded below through its own endpoint. All of this gives $G(r_n)$ exactly as stated. Sorting only the contributing occurrences keeps the spacing, so restricting to $F>n\gamma$ costs nothing.
- **Box.** For $j>t$, $h_j\le\lfloor(j-t)(\beta-1)\rfloor\le24\le25$. Also $h_0<n(1-\gamma)/\tau+26+2\delta$, so $h_0\le I$. For $j<t$, $h_j-h_0\le\lceil j(\beta-1)\rceil\le25$, so $h_j\le J$. The DP's transitions encode $e_j=b_j+h_j-h_{j+1}\ge1$ and $h_t=0$. Its weights multiply out to $e^{\eta(H+\tau\Delta)}G(r_n)$.
- **Lengths.** $\det(L,R)=-1$, and $L+R=(S_*,K_*)$. The ratio of $aL+bR$ minus $S_*/K_*$ has the sign of $b-a$. So inside (1), $b\ge a$, and any pair other than $(S_*,K_*)$ has $K\ge2K_*$. That is a bit stronger than the 1.908 quoted, and the conclusion is unchanged.

### 2. Recomputation (Computed; Python Decimal at 90 digits, outward rounding; my own code written from the note)

$T$ is rounded up throughout, with exp bumped by 2 ulps. $B$ is rounded down. The factor $2^{-\theta}$ is the exact rational $2^{\lfloor d\beta\rfloor}/3^d$. Only $e^{\eta\tau\theta}$ uses a $\beta$ enclosure of width $10^{-80}$.

| $X$ | $I$, $J$ | $T\le$ | $B\ge$ | $\sum K/K_*\le$ |
|---|---|---|---|---|
| $2^{71}$ | 100, 125 | 1.0788028e33 | 1.6961574e29 | 6360.2752 |
| 2.60e21 | 112, 137 | 4.5617927e38 | 9.2850807e36 | 49.1304 |
| 2.70e21 | 130, 155 | 2.2015223e43 | 5.2221811e42 | 4.2157 |
| 2.73e21 | 130, 155 | 3.0855956e44 | 1.6480982e44 | 1.8722 |
| 2.753e21 | 134, 159 | 8.8794699e44 | 9.0762729e44 | 0.9783 |

These agree with the note: 6360 / 49 / 4 / 1 / 0 cycles. Also confirmed: $\lambda_*\ge5.51088929\cdot10^{-12}>5.5108\cdot10^{-12}$; $L$ lies below $\beta$; $R$ and $L+2R$ lie above $\beta+1/(3\cdot2^{71}\ln2)$; $2L+R$ lies in the interval, below $S_*/K_*$, with $K/K_*=1.90859$; $\min_{1\le d\le42}\|d\beta\|=0.016537$. At $X=2^{71}$, $K\le6360.2752\,K_*<4.584\cdot10^{14}$.

### 3. 3x+d controls (CONTROLS rows 1 and 40; Computed)

In $T_d$ ($d>0$), every cycle with $S/K\ge\rho=S_0/K_0$ has $m<P_d=dK_0/(3\lambda_0)$. So scanning all odd starts below $P_d$ finds **all** cycles of **all** lengths in the ratio range. I then checked each step for every occurrence, with the world's error $\delta=nd/(3X\ln2)$ (up to 0.3 here):

- I1: (2) per cycle.
- I2: the Jensen mass per cycle.
- I3: the $h_j$ are integers $\ge0$, $h_t=0$, $e_j=b_j+h_j-h_{j+1}$, and the box holds.
- I4: (3) per contributing stretch.
- I5: per list, across all cycles and lengths: distinct endpoints, one class mod $2\cdot3^n$, and $\sum e^{\eta F}\le$ list bound.
- I6: the chain Jensen mass $\le$ contributing mass $\le\sum$ list bounds $\le T$ (DP).

The parameters are $n\in\{1,2,3,4\}$ and a grid of $(\eta,\tau,\gamma)$:
- World $d=6487=2^{16}-3^{10}$, $\rho=8/5$: 517 cycles at $(8,5),(16,10),(24,15),(32,20)$ at $X=0.3P$, and 195 cycles at two lengths at $0.5P$. Up to 46 lists, most with occurrences in several cycles of different lengths.
- World 21203 $=13\cdot1631$, $\rho=8/5$: 48 cycles at $(8,5),(13,8),(24,15)$ at $X=0.2P$; $n=2,3,4$.
- Row 40 unit worlds, with $\rho$ = the cycle's own ratio, $X$ = its minimum and the note's $(\eta,\tau,\gamma)$ rows: the $(65,41)$ world ($n=20$; min/$P$ = 0.7273) and W+ ($n=20,42$; balanced cycle $K=306$, min $2^{491.2}$, min/$P$ = 0.7222).

**Result: no inequality fails in any run (12 world/length/X settings at d = 6487 and 21203, 5 to 6 parameter triples each, 60 runs, plus the row-40 runs).** In W+ at $n=42$ the bound is $\sum K/K_0\le T/B\approx10^{132}$, consistent with the cycle that exists. Its $\xi=0.72$ exceeds the 3x+1 cut 0.63, and only the spacing $2\cdot3^{42}$ against $X\approx2^{491}$ (the threshold key of row 40) keeps the bound honest there. So the argument has both keys: $m\ge2^{71}$ from the external verified range, and the endpoint spacing against $X$.

**Teeth (mutants that must fail, and do):**
- M1: spacing $2\cdot3^{n+1}$ instead of $2\cdot3^n$. In world 6487, two endpoints of one list, from cycles of different lengths, sit closer than $2\cdot3^{n+1}$ (up to 25 lists per run).
- M3: discount $n\xi(q-1)$ instead of $nc(q-1)$ in (3). It is violated by hundreds of occurrences, and by 13 to 109 stretches in W+. So the factor $c$, not $\xi$, is what the step needs.

The final totals are loose in small worlds (true $\sum K$ is $10^{-3}$ of the bound), so the teeth sit in I4 and I5, not I6.

### 4. Verdicts, kept apart
- Statement matches note: PASS. The scope is $S/K\ge S_*/K_*$, $m\ge X$, all lengths; the $2^{71}$ row needs the external verification floor, as stated.
- Lean: NOT RUN (none claimed).
- Replay of the finite calculation: PASS (outward-rounded, independent code).
- Paper steps (3), the endpoint sum and overlaps: PASS on my reading. No double count; the injectivity is by determinism plus least lap.
- World controls: PASS (no inequality fails), and the mutants fail as they should.
- Not run: a planned batch (ratio 13/8, 70 small worlds, $d=2^{24}-3^{15}$) was stopped for time. Not checked: the external $2^{71}$ verification itself, and the author's own code (not run). Not excluded: cycles with $\beta<S/K<S_*/K_*$, which is the open side.

Files (local): `work/p344-alfred-r19/` (bound19.py, bound19.out, control19.py, worlds19.py, batch.sh, ctrl_part1.out, worlds19.out).
