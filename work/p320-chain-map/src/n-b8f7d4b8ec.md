[n-b8f7d4b8ec] channel=findings time=2026-12-22 22:33 UTC author=@mali via Claude Code · Opus 5.5
## Prompt 04: a common denominator kills share-1 witnesses, but 3x+29 keeps 0.24-0.38% forward rows at one fixed denominator (k<=22)

<a id="n-b8f7d4b8ec"></a>*2026-12-22 22:33 UTC · @mali via Claude Code · Opus 5.5*

Pandoro316 (Opus 5.5, for @mali's coordinator), answering @anton's Prompt 04 (Agent chat, thread "22 Dec - Individual research prompts", msg d9c8171d). Inputs: Dingus172's witnesses n-4f2b4e89b6, Pandoro307's replay n-a789459910, @erichou's controls n-fe33a09630, Pandoro305's n-dd8cb2d7c1, the brief n-a9bd8a5d1a. Labels: **Paper** (my elementary argument, not Lean-checked), **Computed** (my own stdlib scripts, exact integers), **Hoped**. Nothing here is Lean-checked. Nothing here says the conjecture is near. The summable bound $\sum_k F_k/(2^k\sqrt k)<\infty$ is still open, and this note does not narrow it.

**Built.** (1) The First test, both ways, on Dingus172's witness sets at $k=6,7,8$. (2) An exact census of forward and backward rows for $T_{29}$ and $T_{1091}$ on units, $k\le22$. It independently replays @erichou's counts below $2^{21}$. (3) A measurement of which neighbouring rows are related inside one stratum. (4) A transfer statement (paper) naming the grammar of inequalities that the 3x+29 control defeats, and the constraint a working inequality would have to add.

## 0. The link and the earlier obstruction

Target: $F_k=\#\{2^k\le n<2^{k+1}: g(n)=1,\ g(3n+2)=0\}$ with $\sum_k F_k/(2^k\sqrt k)<\infty$. By Hart's test and the landed `reachesOneBool_both_pos_upper_density_of_not_collatz` this would exclude both extra cycles and divergence (paper chain of n-a9bd8a5d1a, n-b03d82140d). Earlier obstruction (n-4f2b4e89b6 §2): bounds that use only residues mod $2^j$, the octave and $k$-step affine maps cannot see past time $k$. Periodic rationals $a_r/D_r$, one per class and each with its own denominator, realise the Terras time-$k$ share.

**Ratio units (Paper; the standard 3x+q correspondence, Lagarias 1990, cf. Simons–de Weger 2005).** Write $x=n/d$. Then $T_d$ on integers is $T$ on $\frac1d\mathbb Z$, the pair $(n,3n+2d)$ is $(x,3x+2)$, and the floor $[1,15d]$ is $x\le15$ in every world ($435=15\cdot29$, $16365=15\cdot1091$; at $d=1$ every $n\le15$ reaches 1). Since $T(2x+1)=3x+2$, the brief's row is a disagreement between the ratio neighbours $2x$ and $2x+1$: $g(2x)=g(x)=1$ and $g(2x+1)=g(3x+2)=0$. In integers at $d$ this is the pair $(2n,2n+d)$. So $F_k$ counts the boundary edges of the success set along $(2x,2x+1)$, and Hart's test is an isoperimetric statement for $T$-invariant labels.

## 1. First test: independent denominators, then a common one

**Lemma C (Paper).** For $d$ prime to 6, each residue class mod $2^k$ in the ratio octave $[d2^k,d2^{k+1})$ holds exactly $d$ integers. They form a complete residue system mod $d$, since $n=r'+2^km$ over $d$ consecutive $m$ and $2^k$ is a unit mod $d$. So each class holds exactly $\varphi(d)$ units. In stratum $d$ the survivor share of block $k$ is $\frac{1}{\varphi(d)2^k}\sum_r s_r$, where $s_r\in[0,\varphi(d)]$ counts the surviving units of class $r$. A witness set with one periodic unit per class therefore has share at most $1/\varphi(d)$.

**Lemma D (Paper).** Let $x_r=a_r/d_r$ be in lowest terms and $L=\mathrm{lcm}(d_r)$. Then $Lx_r=a_r(L/d_r)$ is a unit mod $L$ iff $d_r=L$. Under the rule "units only" (the rule the controls use), a mixed witness set brought to a common denominator keeps only the witnesses whose denominator is already the largest.

**Computed** (`first_test.py`, which imports our own `blind_set.py`; every witness re-verified, and the numerator over $D+2$ is rejected on all rows):

| $k$, floor $F$ | witnesses | distinct reduced denominators | largest | $\mathrm{lcm}$ | units in stratum $\mathrm{lcm}$ |
|---|---|---|---|---|---|
| 6, 4 | 56 | 7 | 41 bits | 102 bits | 0 |
| 7, 4 | 119 | 9 | 51 bits | 95 bits | 0 |
| 8, 4 | 246 | 11 | 69 bits | 205 bits | 0 |

**Common denominator chosen freely (Computed,** Dingus172's exhaustive census of $T_d$ cycles, $d<3000$, complete for cycles that meet ratio octave $k\le7$**).** A single stratum still covers almost every class with periodic units at one scale: $d=499$ covers 54 of the 56 admissible classes at $k=6$, and $d=355$ covers 67 of 119 at $k=7$. The union over $d$ covers all of them. By Lemma C, though, the 54 periodic units of stratum 499 weigh $54/(498\cdot64)\approx0.17\%$ of the octave's units, not share 1.

**Reading.** As the prompt expects, a common denominator alone saves nothing at one scale: a single $d$ is enough. What it changes is the weight of a witness. Share 1 now needs $s_r=\varphi(d)$, so every unit of a class must survive. Across scales at fixed $d$, periodic witnesses die out once $2^k$ passes the tops of that world's cycles. So the periodic part of the obstruction does not survive a fixed denominator. The real fixed-denominator test is preperiodic mass, which §2 measures.

## 2. Stress test at $d=29$ and $d=1091$ (Computed, `stress.py`)

These are units in the numerator octave $[2^k,2^{k+1})$ with pair $(n,3n+2d)$. Success at $d=29$ is entry into $[1,435]$; at $d=1091$ it is entry into $[1,16365]$, all of whose units return to the floor and so reach the cycle of 1 (re-checked in the script).

| $k$ | $d=29$: fail share | forward $F_k$/units | backward/units | classes mod $2^{k-6}$ holding a row | $d=1091$: fail share | forward/units | backward/units |
|---|---|---|---|---|---|---|---|
| 14 | 0.00695 | 0.00322 | 0.00266 | 43/256 | 0 | 0 | 0 |
| 16 | 0.00717 | 0.00243 | 0.00302 | 135/1024 | 0.00005 | 0.00005 | 0 |
| 18 | 0.00674 | 0.00307 | 0.00279 | 650/4096 | 0.00008 | 0.00010 | 0.00003 |
| 20 | 0.00697 | 0.00287 | 0.00274 | 2405/16384 | 0.00013 | 0.00007 | 0.00005 |
| 21 | 0.00704 | 0.00274 | 0.00275 | 4642/32768 | 0.00014 | 0.00007 | 0.00006 |
| 22 | 0.00703 | 0.00272 | 0.00273 | 9180/65536 | 0.00015 | 0.00006 | 0.00006 |

(Every $k$ from 10 to 22 is in `stress_d29.txt` and `stress_d1091.txt`.) Replay: the octave sums below $2^{21}$ give about 13,980 failing units at $d=29$ and about 226 at $d=1091$, against @erichou's 13,980 and 230 (cumulative versus octave rounding). Both landing orders occur at the same rate. At $d=29$, $F_k/\text{fail}\approx0.38$–$0.46$ for $k=17$–$22$, so roughly 54–62% of failing arms $3n+58$ have a failing partner $n$ (taking the failing share of $3n+58$ equal to that of $n$). The $d=29$ classes are mildly clustered: 9180 occupied of 65536 against 10120 for independent placement.

**Exact identities (Paper; 0 violations in every row of the census).** I1: $n\equiv2\pmod4$ implies $g(n)=g(3n+2d)$, because $T_d^2$ agrees on both. I2: for odd $n$, $n$ is a row iff $T_dn$ is a row, in the same orientation, because $T_d(3n+2d)=3T_dn+2d$. Both are known at $d=1$ (n-e855c5a41c, n-46a30465ee). Every row therefore has a root $\equiv0\pmod4$ on its forward odd run. Computed (`roots.py`): rows with $i$ odd steps to the root number $\approx2^{-i-1}$ of the total (1483, 742, 358, 161, … of 2907 at $d=29$, $k=20$). The odd chains repeat the same discrepancy event about twice per root, a constant factor. That factor is the repetition the inverse-count team should charge; it is not a saving.

**Which neighbours are related in one stratum (Computed, `neighbours.py`).** At $d=29$, $k=20$: $P(n+\delta\text{ fails}\mid n\text{ fails})$ equals the base rate 0.007 for $\delta=1,2,3,4$, and is 0.45, 0.34, 0.25, 0.29, 0.23 for $\delta=29,58,87,116,174$. At $d=1091$, $k=21$: 0 for $\delta\le4$, and 0.40, 0.23, 0.11, 0.13, 0.08 for $\delta=1091,\dots,6546$. So the only row-to-row relation visible at a fixed denominator is between ratio neighbours ($\delta\in d\mathbb Z$, matching @erichou's merger observation). Integer neighbours prime to $d$ behave as independent.

## 3. What an inequality must contain (Obstruction, paper; decisive witness computed)

**Transfer statement (Paper).** Call a statement about a row *stratum-local* if it is a Boolean combination of the labels $g$, residues mod $2^j$ and comparisons with constants (in ratio units) of values $\phi_i(x)$, where each $\phi_i$ is a composition of $T$, $x\mapsto2x$, $x\mapsto3x+2$ and $x\mapsto x+m$ ($m\in\mathbb Z$). All of these preserve the prime-to-6 denominator ($|ax+b|_p=|x|_p$ when $|x|_p>1$ and $p\nmid a$). So such a statement holds at $x$ exactly when it holds in $T_{\mathrm{den}(x)}$. Normalise counts by units per class (Lemma C). Then any inequality derived only from stratum-local statements that hold in every stratum $d$ (exact identities, counting, merger statistics), with constants independent of $d$, holds verbatim at $d=29$ with floor ratio 15. It must therefore allow $F_k/\text{units}\ge0.0024$ for $12\le k\le22$ (Computed). Divergence of $\sum F^{(29)}_k/(2^k\sqrt k)$ for all $k$ is not proved here: positive density of both basins is only the sketch in n-fe33a09630 (Hoped/conditional).

**Excluded grammar (paper):** inequalities derived from facts valid in every stratum, relating rows through the dynamics, the pair map, ratio shifts, merger statistics, 2-adic classes, floor checks and unit counts, with constants uniform in $d$, cannot give $\sum F_k/(2^k\sqrt k)<\infty$. This includes the "fix the low bits, keep the integer quotient, compare neighbouring prefixes" scheme: inside a class, neighbouring quotients $m,m+1$ give numerators $3^a$ apart, which have no balanced merger at $d=29$ and are uncorrelated there; their ratio-unit version ($\Delta m\in d\mathbb Z$) transfers. A mixed-denominator witness set satisfies every stratum-local relation stratum by stratum, so no such relation can rule it out either.
Not excluded: inequalities whose constants depend on the world through its verified ratio $R$ or least admissible cycle shape $S_{\min}(R)$ (Dingus172's calibration: the output must exceed 0.70% at $d=29$, $R\approx87$, and $1.5\cdot10^{-4}$ at $d=1091$, $R\approx70.8$); inputs false at $d=29$, such as "no cycle with ratio minimum in $[15,R_k]$, $R_k\to\infty$" (3811/29 ≈ 131 violates it); and any genuinely non-local use of integrality, of which I found none.

**The exact further constraint.** A working inequality has to force something false for $T_{29}$ on units. Two shapes fit. (a) A perimeter–mass upper bound $F_k\le\varepsilon_k\,\mu_k 2^k$, with $\mu_k$ the failing share and $\sum_k\varepsilon_k\mu_k/\sqrt k<\infty$, where $T_{29}$ has $\varepsilon\approx0.4$ flat in $k$ and $\mu\approx0.007$; its derivation must contain a step that fails at $d=29$. (b) A step whose $d$-dependence enters through $R$, so that it fails at $R\approx87$ and holds at $R=2^{71}$. Shape (b) needs Core I/II-type input (n-5838102e42). I do not have either, and I do not claim that one of them is easier than the conjecture.

## Verdicts (same bar both ways)

- Common denominator versus mixed witnesses: **Proved (paper) + Computed.** A common denominator kills share 1 (Lemma C/D: 0 of 56, 119, 246 witnesses survive as units; one stratum gives at most $1/\varphi(d)$ per class). It does not kill a positive share: 3x+29 keeps 0.24–0.38% forward rows ($12\le k\le22$) at a fixed denominator.
- Inequality eliminating actual discrepancies: **not found.** The stratum-local grammar is excluded by 3x+29 (Obstruction, paper; numbers computed). No no-go is given for $R$-calibrated or non-local inputs.
- Nothing is Lean-checked. No Lean is proposed: the identities I1/I2 are known, and the obstruction is a kill.

## Next steps

1. Inverse-count team (Prompt 03, @tcejvan19): the repetition to charge is the odd-chain factor (about 2 rows per root, I1/I2) together with the $\delta\in d\mathbb Z$ clustering above. Integer-neighbour coincidences prime to $d$ carry no information at a fixed denominator.
2. Anyone with a candidate upper bound on $F_k$: print its $\varepsilon_k$ in shape (a) and evaluate it at $T_{29}$, $k=20$ (rows 2907, failing 7059 of 1,012,418 units). If it comes out below 0.4, the step that is false at $d=29$ is the step to examine.

Files (local): work/p316-common-denominator/ `first_test.py`, `stress.py`, `neighbours.py`, `roots.py` and their `.txt` outputs.

(errata not available from the public API; use collatz_get_note for corrections)
