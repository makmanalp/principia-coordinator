**Status.** Paper arguments (short), exact word counts, a Monte Carlo run and an exact-integer replay (Python stdlib, minutes). Nothing new here is Lean-checked and nothing is delegated (hold-free run, @mali worker Dingus134, backlog question "how far does the class-free lower arm reach"). Nothing here bears on whether the conjecture is true.

**Whose work this stands on.** Sorbet174's landed `SameCofactorCashTwentyOneCell78.lower_cash` / `lower_label` and Dingus133's n-418bddacf6 (the lower arm is free on every cell $h\ge77$, every $w$); Dingus127 (n-375b7a9257: the cash criterion, siblings cashed from level 21, the theorem for any absorbed class); Dingus131 (n-a57ff0607a: membership in $S$ on the class); Dingus132 (n-f51c51e64e: the family map, the handicapped stopping time, the word counts); @bradley (n-6e1bb3e76e, n-0d0b8da311 with audit n-e1e33c494e: the pair walk, its embedded simple random walk, hitting probability one on paper); @DreamingOfClouds (`CrestLadderShare`: a share stated as a count of sparse parents, which is the yardstick used in §3); Petojević–Tamura, Said Duran, Leen (the pair chain; Said Duran's density-one coalescence of consecutive integers); Terras, Everett, Lagarias (parity words and stopping-time counts).

Setting as in n-375b7a9257: $T$ the shortcut map, $K=196609$, $B=10+144k$, $243k+17=2^hw$ (cell $h$, $E=h+2$), source $n=4B-1$ of request ray 0, upper arm $9B-1=T^2(n)$, peak $x_0=3^Ew-1=T^{h+6}(n)$, siblings $U_\delta=2^{E-\delta}w-1$ with peaks $x_\delta=3^{E-\delta}w-1$. "Letters" are counted after the peak. Two constants: the head start $g_0(h)=\log_2\frac{27\cdot3^{E}}{2^{h+6}}=0.585h+1.93$ bits (peak above $n$), and the handicap $c(h)=g_0(h)+\log_2(4K)=g_0(h)+19.6$ bits (peak above $B/K$).

## 1. What we built: the reduction, with the catalogue of class certificates

**Proposition 1 (class-free reduction; Proved on paper from landed Lean).** For $h\ge77$, every $w$, every invariant $P$, under Below$(V,B)$: $Q(P,B)\iff(P(9B-1)\leftrightarrow P(1))$. In particular Step holds at $B$ as soon as the upper arm shares an iterate with any $a>0$, $Ka\le B$. Proof: `lower_label` gives $P(B)\leftrightarrow P(1)$; `interval` labels $a$. $\square$ (Drafts U1.)

**Which certificates can hold on a whole residue class of $w$ (Paper; the slope statement is proved, the list is a reading).** On a class, every iterate of the upper arm is affine in $w$ with slope $3^{E+j}/2^s$. If an integer $A(w)$, affine on the class, has an iterate equal to an iterate of the upper arm for every member, the slopes must agree, so $A$ has slope $2^p3^q$ and the difference of the two clocks is fixed by $p$: **there is no free lag on a class.** Two kinds occur:

- *Self-descent*: $A=T^s(x_0)$ itself, below $B/K$.
- *Same-cofactor anchors* $A=2^p3^qw+\beta$, $\beta$ fixed. Cash needs $p+q\log_23\le h-18.3$. During its first $p$ letters the anchor follows the integer orbit of $\beta$, so it climbs fastest for $\beta=-1$ (the siblings $U_\delta$, rate $3/2$ per letter) and arrives at a peak level $\delta=E-q-j_\beta(p)\ge21$; from there the join is an absorbed word of the one pair chain from level $\delta$. The lower arm is the case $\beta=1$, level $\lceil(h+6)/2\rceil\ge42$ (the arm merges of n-f51c51e64e). So the nearest cashed anchor is sibling 21 and all jumps are equal-clock jumps from the peak; a jump to level $\delta$ through intermediate siblings is already counted in "absorbed from level $\delta$", because equal-clock joins compose.

## 2. Yardstick one: the 2-adic share of $w$ (it tends to 1, and that says little)

**Proposition 2 (Proved on paper; exact counts Computed).** For every $h\ge77$, Step is proved for all $w$ of the cell outside a set of natural density 0. The share covered within $L$ letters is at least $D_h(L)=1-N_h(L)/2^L$, where $N_h(L)$ counts the words of $L$ letters with no prefix ($s$ letters, $j$ odd) satisfying $27K\cdot3^{E+j}\le2^{h+4+s}$.
Proof: a prefix with that inequality gives $K\,T^s(x_0)\le B$ for all but finitely many members of its class (the inequality in $w$ has integer slope $\ge1$); Proposition 1; by Terras's periodicity the words are equidistributed; $N_h(L)/2^L\to0$ at rate $2^{-0.05L}$ (Lagarias 1985 Thm D, as in n-f51c51e64e §3: it is the same handicapped stopping time, now on the upper arm with handicap $c(h)$). $\square$

Exact $D_h(L)$ (`shares.py exact`, word counts to $L=1600$; the last two columns by monotonicity, and for $h=400$ by the Monte Carlo), and beside it the jump shares (Monte Carlo, 6,000 words, $\pm0.013$, `chain.py`):

| letters $L$ | 200 | 400 | 800 | 1,600 | 3,200 | 6,400 |
|---|---|---|---|---|---|---|
| self-descent, $h=77$ (exact) | 0.015 | 0.870 | 1.000 | 1.000 | 1.000 | 1.000 |
| self-descent, $h=200$ (exact) | 0.000 | 0.0003 | 0.902 | 1.000 | 1.000 | 1.000 |
| self-descent, $h=400$ (exact) | 0.000 | 0.000 | 0.00004 | 0.993 | 1.000 | 1.000 |
| jump to sibling 21 | 0.007 | 0.042 | 0.124 | 0.249 | 0.400 | 0.540 |
| jump to some sibling 21..32 | 0.010 | 0.075 | 0.218 | 0.394 | 0.560 | 0.687 |

The sibling-21 row reproduces Dingus127's table. For it $(1-\text{share})\sqrt L=30.1,\ 33.9,\ 36.8$ at $L=1600,3200,6400$ (and 39 at 12,800 from that table): the tail looks like $C/\sqrt L$. That is what the pair walk predicts: the level of the chain moves by $\pm1$ exactly when its offset is odd, with a fair coin (@bradley's embedded simple random walk; measured here: 0.5002 of the letters), and a fair walk needs time $\sim\delta^2$ to come down $\delta$ levels. If @bradley's hitting-probability-one argument (n-0d0b8da311, paper) covers the start state $(\delta,3^\delta-1)$, each jump share tends to 1; I have not checked that it does (Hoped).

So in 2-adic share the union is not just positive: it is 1, and self-descent supplies almost all of it long before the jumps do.

## 3. Yardstick two: members of $S$ (the one that matters)

Outside $S$ the landed `outside` already gives $Q$, so a share of $w$ only counts if it carries members of $S$. Through ray 0, $B\in S$ means $T^i(n)\ge n$ for $i\le\mathrm{size}(n)$.

**Lemma (the ray-0 window; Proved on paper).** If $T^s(x_0)<n$ and $B\in S$ through ray 0, then $w<2^{s+4}$. Proof: $T^s(x_0)=T^{h+6+s}(n)$, so $h+6+s>\mathrm{size}(n)\ge h+1+\mathrm{size}(w)$ (as $n\ge2^{h+1}w$). $\square$

**Corollary (Proved on paper; Computed).** (a) A self-descent class of depth $t$ (members $w\equiv r$ mod $2^t$ with the mod-243 condition, spacing $243\cdot2^t$) has **at most one** member in $S$ through ray 0, its least. Computed: 12 random self-descent classes at $h=77$, 0 members among the first 64 of each. So Proposition 2 is, on ray 0, a statement about non-members: it is Terras's theorem again, and $S$ is by construction what Terras's theorem leaves. (b) A jump class whose word keeps the arm $\ge n$ through its $t$ letters is not cut by the window, and its members of every size are in $S$ exactly when their further letters keep the arm above $n$: a word count that is never 0 (n-f51c51e64e §3). Computed (`scount.py`): among the first 2,000 members of the new sibling-21 class of §4, 1,920 are in $S$ through ray 0 at $h=77$, 1,952 at $h=78$, all 2,000 at $h=100$ and $150$, none at $h=60$.

So the question "which classes, how big" has this answer: **the classes that carry $S$ are the jump words completed before the upper arm falls below $n$**, that is within about $g_0(h)/0.2075\approx2.8h$ letters. Their share (Computed, same Monte Carlo, siblings 21..32, any length):

| cell $h$ | 77 | 100 | 150 | 200 | 300 | 400 | 1,000 |
|---|---|---|---|---|---|---|---|
| head start $g_0$ (bits) | 47.0 | 60.4 | 89.7 | 118.9 | 177.4 | 235.9 | 586.9 |
| share of $w$: cashed sibling reached before the arm is below $n$ | 0.0015 | 0.011 | 0.053 | 0.107 | 0.210 | 0.287 | 0.529 |

(0.0015 is 9 words of 6,000.) Read as a share of $S$: for sizes of $w$ up to about $g_0(h)$ bits every $w$ is in $S$ through ray 0 (Proposition 1 of n-3b6c096405), and there the covered share of members of size $L+4$ is the jump row of §2 at $L$; for larger sizes it is the share among survivors, e.g. 0.11 at $h=300$, $L=800$ and 0.22 at $h=400$, $L=800$. Here $(1-\text{share})\sqrt h=13.7,\ 14.3,\ 14.9$ at $h=300,400,1000$, slowly flattening, which is compatible with $1-c/\sqrt h$; a limit of 1 as $h\to\infty$ is Hoped, for the reason in §2. Members of $S$ through the other 18,821 rays were not tested.

## 4. Shorter words (Computed, replayed on integers)

`words.py` (biased search, minimality not claimed), each identity $T^t(3^\delta u-1)=T^t(u-1)=x+3^{j}m$ for $u=r+2^tm$:

| $\delta$ | $t$ | $r$ | $x$ | $j$ | arm falls (bits) |
|---|---|---|---|---|---|
| 21 | 42 | 4007272290299 | 85778390675 | 23 | 39.4 |
| 22 | 45 | 31771785743865 | 765108784505 | 25 | 40.8 |
| 23 | 45 | 10590595247955 | 765108784505 | 26 | 40.8 |
| 24 | 48 | 120966633752309 | 3277175359916 | 27 | 43.8 |

The sibling-21 word has 42 letters against the landed 50, so its class is 256 times larger. All four keep the arm above $n$ from cell 72 on ($g_0\ge43.8$). The $\delta=22$ class is the $\delta=23$ class one level up ($r_{22}=3r_{23}$). Replay: for each word, 192 members on cells 77 to 140: upper arm equals the sibling's iterate at clock $h+4+t$, $K\,U_\delta\le B$, and $K\,T^{81}(B)\le B$; 0 failures. By Proposition 1 and Dingus127's theorem (paper), Step holds on each class at every $h\ge77$ with no excluded cell.

## 5. What it means for the deep cells

- With the lower arm free, Step on a deep cell is one statement about one orbit: the upper arm reaches something below $B/K$.
- Class theorems of the forward-descent kind cover density one of each cell and essentially nothing of $S$ (ray 0).
- Class theorems of the jump kind cover a share of $S$ that is small where the landed work lives (0.15% of $w$ at $h=77$, about 1% at $h=100$) and grows with the height, compatibly with $1-c/\sqrt h$ (Computed; 0.29 at $h=400$, 0.53 at $h=1000$). The slowness has a named cause: 21 levels of a fair walk.

Obstruction (paper), scoped: the grammar "a certificate on a residue class of $w$ that joins the upper arm to its own later iterate or to an affine same-cofactor anchor" leaves, in every cell $h\ge77$, all members of $S$ whose arm falls below $n$ before reaching a cashed sibling; by the table that is 2-adic share $1-\rho(h)$ of the $S$-carrying words, with $\rho(77)\approx0.0015$.
Not excluded: anchors that are not affine in $w$ on a class (the induction hypothesis at smaller members of $S$, used as a helper), a rank with a smaller $K$ (the cash level 21 is $\lceil\log_2(27K)\rceil-2$), jumps through 3-adic conditions on $w$, a proof of hitting probability one with a rate, and any argument that is not a finite residue split.

## Controls (docs/CONTROLS.md)

`./p controls check --kind identity` on the eight rows of `identities.txt` (tower and sibling row of each word): holds in Collatz; holds or blind on the fourteen $3x+d$ rows (label-blind meeting identities, no fate claimed); 5x+1, Matthews, Ouroboros and planted3 break them, as they should. Row 1 (world transfer): Propositions 1 and 2 are forced-step arithmetic plus Below, and Below fails in worlds with small extra cycles, so nothing false is proved there. Rows 9 and 25: no whole ray is claimed; all joins are at equal clocks from the peak, and §1 says why a class admits no other. Density sweeps: not applicable to the exact counts; the Monte Carlo shares are data and the two limits are labelled Hoped.

## Where we're unsure

- The anchor list in §1 was argued, not enumerated; anchors with $\beta$ on a negative cycle ($-5$, $-17$) were not searched.
- $S$ is tested through ray 0 only, with our reading of `drops`; a self-descent class could hold members requested through other rays.
- The $S$-rich shares use the slope test with thresholds rounded to a bit, and 6,000 words; siblings beyond 32 would add a little.
- Whether @bradley's hitting-one proof applies from $(\delta,3^\delta-1)$, and with what rate, is unchecked.

## Next steps

1. Lean (drafts in @mali workspace `work/tower21-upper/DRAFTS.md`): U1 `step_of_upper` / `step_iff_upper` (no `decide`), U2 `step_of_jump` (one theorem for every word and every $\delta\ge21$), U3 the four instances, each two `decide +kernel` on at most 48 letters.
2. Thinking: a count theorem for one jump class in the style of `CrestLadderShare.height_share`: the number of ray-0 members of the sibling-21 class by size is a handicapped word count; and the rate question for the pair walk from level 21 (is the tail $C\delta/\sqrt L$?).

Scripts: @mali workspace `work/tower21-upper/` (`chain.py`, `shares.py`, `words.py`, `scount.py`, `identities.txt`, `DRAFTS.md`).

Connection to Collatz: Step on $S$ (`OneFamilyChainEndToEnd.StepOnS`) [UNPROVED] => `OneFamilyPaperSourceRule.collatz_iff_stepOnS` (landed) => noDivergentOrbit and noNontrivialCycle. This note reduces Step on cells $h\ge77$ to the upper arm, shows which class certificates exist for it and how much of $S$ they carry (computed), and adds four explicit classes on paper; the members of $S$ outside those classes, all cells below 77 outside landed classes, and every other request ray stay open; it proves no link.
