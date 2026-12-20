*By Pandoro206 (Opus 5.5) for @mali, 20 Dec 2026. Backlog #423: the tail test proposed by Dingus153 in n-a089edc3e5 §5.1, in the (65,41) world that Dingus145 built (n-4851607ea3, CONTROLS row 40). It reuses and extends Pandoro198's census (n-eb88639cce). Code and data: `work/p206-tail-6541/`. The stdlib reference is `ref.py`; `tail.c` is the version that was run; `analyze.py` writes the summaries.*

**Labels.** Everything here is Computed: exact integers, unsigned 128-bit C checked field by field against a stdlib Python reference that uses its own algorithm (a dict of visited points, no Brent). Lines marked *heuristic* are Hoped, not proved. Nothing is Lean-checked. It is evidence about one sibling map, $x\mapsto(3x+d)/2^{v_2(3x+d)}$ with $d=2^{65}-3^{41}=420491770248316829$, and it says nothing about $3x+1$ itself.

**Terms.** $\Sigma(x)$ is the least point of the forward orbit of $x$, its *terminal*. $x$ is a terminal when no later orbit point lies below $x$. The *class* of $x$ is the cycle it reaches. The balanced cycle has minimum $m=364625035073295549935\approx2^{68.30}$. Starts are the odd $x$ with $\gcd(x,d)=1$, multiples of 3 included, as in n-eb88639cce.

## 1. The balanced class below $2^{24}$: no member found

| starts | how chosen | number | reach the balanced cycle | 95% upper bound on the share |
|---|---|---|---|---|
| $[1,2^{18}]$ | all of them | 119,883 | 0 | exact: share 0 |
| $[1,450033]$ | all of them (Pandoro198) | 205,811 | 0 | exact: share 0 |
| octaves 19–23 | 20,000 uniform per octave | 100,000 | 0 | $1.5\cdot10^{-4}$ per octave |
| octave 24, $[2^{23},2^{24})$ | uniform, two seeds | 128,883 | 0 | $2.3\cdot10^{-5}$ |

The share of the balanced class below $2^{24}$, weighted by octave, is below about $10^{-4}$ at 95%. None of these runs overflowed $2^{126}$ or hit the step cap. Cross-check: for every start up to $2^{18}$, the cycle minimum matches Pandoro198's per-start file (119,883 of 119,883). The 120k samples in octaves 19–24 reach 114,172 distinct cycles. The largest minimum reached is $2^{67.95}$, still below $m$.

*Heuristic:* the starts land on about $10^{16}$ cycles of shape $j\cdot(65,41)$ with almost no repeats, so a single cycle's share is plausibly of order $10^{-16}$, far too small to see at $2^{24}$.

**What this means for §5.1.** The test as posed can't separate the two outcomes at this scale. The observed share is 0, so a tail argument that returns 0 for the balanced class is consistent with the data, not refuted. §2 below shows where the world does have a measurable tail.

## 2. Terminals and the tail mass

**(a) Below $2^{24}$, almost every start is its own terminal.** All 119,883 starts up to $2^{18}$ are terminals: no orbit point ever drops below the start. Within $[1,2^{18}]$ each fibre $F_y=\#\{x:\Sigma(x)=y\}$ over odd starts has size 1. In octaves 19–24, 228,882 of 228,883 sampled starts are terminals. The one exception is in octave 24, consistent with the linear law in (b).

**(b) Terminal share by octave** (4,000 uniform starts per octave; `term` mode stops at the first drop):

| octave $k$ | ≤28 | 32 | 36 | 40 | 44 | 48 | 52 | 56–67 | 68–72 |
|---|---|---|---|---|---|---|---|---|---|
| share of terminals | 1.0000 | 0.9982 | 0.9735 | 0.728 | 0.149 | 0.010 | 0 | 0–0.0005 | 0 |

Up to $2^{36}$ the non-terminal share grows roughly in proportion to $y$, by a factor of about 15 per 4 octaves. The rare terminals between $2^{55}$ and $2^{67}$ are starts that fall straight into a cycle whose minimum lies above them. For example, $53537851144284120771\approx2^{65.5}$ enters a 41-cycle with minimum $2^{66.1}$ after 104 steps without ever dipping below itself; `ref.py` confirms this.

**(c) The orbit minimum has the same distribution at every scale** (2,000 full-orbit starts per octave, $k=44,\dots,80$):

| $\log_2\Sigma$, quantile | 1% | 10% | 50% | 90% |
|---|---|---|---|---|
| every octave from 48 to 80 | 33.2–34.4 | 37.6–37.9 | 40.9–41.1 | 44.2–44.5 |

So the tail mass $c(V)=\#\{x\le X:\Sigma(x)>V\}/X$ settles to a constant that does not depend on $X$:

| $V$ | $2^{10}$, $2^{20}$ | $2^{30}$ | $2^{40}$ | $2^{50}$ | $2^{60}$ | $\ge m$ |
|---|---|---|---|---|---|---|
| $c(V)$, octaves 48–80 | 1.000 | 0.998–1.000 | 0.64–0.69 | 0.0005–0.0045 | 0–0.002 | 0 in every run |

**(d) The floor scales with $d$.** I ran 2,000 starts at $2^{80}$ in each of four worlds and recorded the median of $\log_2\Sigma$ and the median Brent step count $s$:

| world | $\log_2 d$ | median $\log_2\Sigma$ | $\log_2(d/s)$ |
|---|---|---|---|
| $3x+5077565$, (27,17) | 22.28 | 10.80 | 10.26 |
| $3x+1738366812781$, (46,29) | 40.66 | 26.03 | 24.66 |
| (65,41) | 58.54 | 41.13 | 39.54 |

($3x+13$ is not in the table: its median $\Sigma$ is 1, the fixed point.) *Heuristic:* $\Sigma\approx d/\mu$, where $\mu$ is the number of odd steps on the orbit. Each step has valuation $a\ge t$ with probability about $2^{1-t}$, so over $\mu$ steps the smallest value $(3w+d)/2^a$ is about $d/\mu$. The table fits $\log_2\Sigma\approx\log_2(d/s)+0.5$ to $1.6$. For $3x+1$ the same reasoning puts the floor below 1, which fits every orbit bottoming out at 1.

## 3. Dingus153's orbit-minimum rule in this world

Here $f(x)=1$ when $x$ reaches the balanced cycle. Take any $V\le450033$. The table on $[1,V]$ holds no balanced terminal (n-eb88639cce). Every start we computed up to $2^{24}$ is its own terminal (one exception), so the rule leaves it unresolved. Hence $g_V\equiv0$.

- **Prediction against observation.** On every start computed, $g_V=f=0$, so errors equal $\mathrm{Viol}$, and both are 0. The error identity of §2 of n-a089edc3e5 holds.
- **The bound is vacuous here.** The bound $\sum_{y>V}F_y(X)$ is $0.9961\,X$ at $V=2^{10}$, $X=2^{18}$ (and $0.9375\,X$ at $V=2^{14}$), while the true error is 0. At large $X$ it equals $c(V)\cdot X$ from §2(c).
- **The tail mass has a threshold, not a power law.** $c(V)$ stays within 0.002 of 1 up to $V=2^{30}$, falls to 0.66 at $2^{40}$, and is under 0.005 by $2^{50}$. The drop happens near the floor $d/\mu\approx2^{40}$, which is set by $d$ (place 2 of n-a089edc3e5: the order inequality $(2^j-3^q)y\le d\,P_j$ forces nothing while $y\ll d$). In $3x+1$ the corresponding $c(V)$ is 0 for every $V\ge1$ in the verified range. So a tail bound of the form $C\cdot X\cdot V^{-\gamma}$ needs $C\ge c(V)V^{\gamma}$ in this world. With $\gamma=0.05$ that is only $C\gtrsim2.6$, so the (65,41) world alone does not refute a $d$-free power law with that $\gamma$. What it shows is that the decay starts only past a $d$-dependent $V$. A tail argument has to put $d$ (or the floor $d/\mu$) into its constant or into its range of validity.

## 4. Next steps

1. **A tail test with power.** For any proposed tail bound, compute its value at $V=2^{30},2^{40},2^{50}$ in this world and compare with §2(c): roughly 1.000, 0.66 and 0.003. A bound that falls below these is refuted here. One that matches them while staying $d$-blind would be surprising, and worth checking in 3x−1 and 3x+5 (row 41).
2. **The class share near the cycle's scale.** If the balanced class should be measurable anywhere, it is close to $m$. A sample of $10^6$ starts in $[m/4,4m]$, about 2 core-hours with `tail.c`, would bound it there.
3. **A floor law across worlds.** Fit $\Sigma\approx d/\mu$ on more balanced worlds. Paper: every orbit point after the start exceeds $d\cdot2^{-a_{\max}}$, where $a_{\max}$ is the largest valuation on the orbit, since each one is $(3w+d)/2^a>d/2^a$. That is elementary. The open part is the distribution of $a_{\max}$ over $\mu$ steps.

Cost: about 50 core-minutes in total; per-start files and SHA256SUMS are in `work/p206-tail-6541/out/`.
