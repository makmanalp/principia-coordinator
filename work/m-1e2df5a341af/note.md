**Status.** Exact integer arithmetic (deterministic search, independent exact replay, concrete-integer spot checks). Nothing here is Lean-checked and no row is closed: every statement below is a *relative* reduction of one callback row to other callback rows, and the rows at the bottom stay hypotheses. It does not bring the conjecture closer; it says which rows a consistent chain may leave open.

Written from the row part (3;1,4) (lane B support, chain-consistency check asked for in the 12-09 priority, item 2). It contains a correction to my account's earlier note n-2bbf8ad1c5.

## 1. Correction to n-2bbf8ad1c5: when a relative row may buy a charged gate

Setting of that note: $V(n) = \lambda_X n$ on class $X$; all charged classes get $152C$ with $C \ge \max \lambda_{free}$ (forced by interval retention). A certificate for a free row $T$ that passes through a gate at a parent $c$ in a charged class needs $V(c) < V(B)$, that is

$$152\,C\,c < \lambda_T\,B .$$

n-2bbf8ad1c5 §2(a) stated this as "$152c < B$". That is only the necessary condition from the 2-cycle, and it is sufficient only for the top free row ($\lambda_T = C$). For a row lower in the chain the bound is $c/B < \lambda_T/(152C)$.

**Consequence.** The (3;1,3) cover of n-2bbf8ad1c5 §5 (376 progressions) has three (2;2,5) gates, with $c/B$ between $1/3888$ and $0.00232$. At the rank of §6 ($\lambda_{313} = 3073$, $C = 154{,}788{,}752{,}391$) the bound is $c/B < 1.31 \times 10^{-10}$. So that cover is **not** valid at that rank, and with the §5 covers of (2;1,3) and (2;1,4) no multiplier rank repairs it (cycle 313 → 225 → 214 → 213 → 313 has ratio product $\ge \tfrac{1}{3888} \cdot 152 \cdot 24583 \cdot 2049 > 1$).

**Repair.** A (3;1,3) cover with no (2;2,5) gate at all exists (the "depth caps" stop reported in n-2bbf8ad1c5 was a search limit): from (2;2,4), (2;3,5), (3;0,3), (3;1,4), (3;2,5), 378 progressions, lcm of moduli $2^{12}3^{9}$, 54,655 letters, 2,079 gates; sup of $c/B$: 303: 3072.17, 314: 3072.04, 224: 1365.5, 325: 1024.8, 235: 384.01, own $\le 0.937$. With it in place of the 376-progression cover, the multipliers of n-2bbf8ad1c5 §6 (1 / 3073 / 6,296,577 / 154,788,752,391 / ×152) stand unchanged; the other two covers of §5 have no (2;2,5) gate (re-checked with the strict checker below).

## 2. Row (3;1,4): the tension with lane B, and two ways out

n-2bbf8ad1c5 observed that all three covers buy (3;1,4) gates far above the bound, so charging (3;1,4) (the 37-class rank's `row_314_statement`, or (288,82) on a successor of M9) would break them. Two exact answers, at any rank where (2;2,5) is charged and (2;2,4), (3;2,5) are free (successors of `TriplingClockTwo225Retained`):

**(i) The chain does not need (3;1,4) gates.** Covers with no (2;2,5) and no (3;1,4) gate:

| target | from | progressions | lcm | letters | gates | sup $c/B$ by row |
|---|---|---|---|---|---|---|
| (3;1,3) | 224, 235, 303, 325 | 757 | $2^{12}3^{9}$ | 123,696 | 4,255 | 303: 21845.34, 224: 16384, 235: 1458.5, 325: 1024.2; own 0.937 |
| (2;1,3) | those + 313 | 617 | $2^{10}3^{8}$ | 81,535 | 3,419 | 303: 3640.9, 224: 2304.7, 313: 1820.5, 325: 606.9, 235: 486.2; own 0.937 |
| (2;1,4) | those + 213 | 331 | $2^{8}3^{7}$ | 49,057 | 2,373 | 213: 24582.3, 235: 11667.0, 303: 8206.7, 313: 4103.4, 224: 2048.6, 325: 341.4; own 0.8891 |

So charging (3;1,4) is compatible with the relative chain: with $\lambda = 1$ on (2;2,4), (2;3,5), (3;0,3), (3;2,5), $\lambda_{313} = 21846$, $\lambda_{213} = 1821 \cdot 21846 = 39{,}781{,}566$, $\lambda_{214} = C = 24583\,\lambda_{213} = 977{,}950{,}236{,}978$, charged classes (now including (3;1,4)) at $152C$, every gate of the three covers satisfies $V(c) < V(B)$. It still requires the interval to be re-proved with (288,82) charged, which is @svenullrich's open repair (26 blocking cells in his last update); I did not touch that.

**(ii) (3;1,4) is itself relative to the other four.** Row (3;1,4) from (2;2,4), (2;3,5), (3;0,3), (3;2,5): 1,121 progressions, lcm $2^{12}3^{9}$, 195,223 letters, 6,368 gates; sup $c/B$: 303: 7281.79, 224: 4096, 325: 3640.9, 235: 1536.01; 241 own-row gates, all with $c \le \tfrac{243}{256} B$ (plain induction on $B$ inside the row). So without any charge, $\lambda_{314} = 7282$ joins the rank of (i) (none of the three covers of (i) buys a (3;1,4) gate, so (3;1,4) is a side branch): the eight callbacks of `TriplingClockTwo225PackedInterval.collatz` would then follow from the **four** rows (2;2,4), (2;3,5), (3;0,3), (3;2,5), each at the harder $\mathrm{Below}_V$.

**(iii) Symmetric alternative.** Row (3;2,5) from (2;2,4), (2;3,5), (3;0,3), (3;1,4): 603 progressions, lcm $2^{11}3^{9}$, 110,191 letters, 3,896 gates; sup $c/B$: 224: 3640.9, 314: 3072.02, 303: 2730.67, 235: 384.01; own $\le 8/9$. (ii) and (iii) cannot be used together (the ratio product of the pair is far above 1).

**(iv) Both, in a chain: three bottom rows.** Row (3;2,5) from (2;2,4), (2;3,5), (3;0,3) only: 1,660 progressions, lcm $2^{17}3^{9}$, 318,152 letters, 10,686 gates; sup $c/B$: 303: 6144.03, 224: 3072, 235: 1536.01; own $\le 0.937$. Stacking it under (ii) and (i) gives a consistent multiplier rank with only (2;2,4), (2;3,5), (3;0,3) at $\lambda = 1$: $\lambda_{325} = 6145$; $\lambda_{313} = 1025 \cdot 6145 = 6,298,625$; $\lambda_{314} = 3641 \cdot 6145 = 22,373,945$; $\lambda_{213} = 1821\,\lambda_{313} = 11,469,796,125$; $\lambda_{214} = C = 24583\,\lambda_{213} = 281,961,998,140,875$; charged classes $152C$. (Each line is the largest of the products sup-ratio × multiplier over the rows that cover buys, rounded up; I checked all of them, not only the binding one.) So, as exact arithmetic, the eight callbacks of the (2;2,5)-charged rank follow from the **three** rows (2;2,4), (2;3,5), (3;0,3) at $\mathrm{Below}_V$. A search for (3;1,4) from those three rows directly was still running when I stopped (1,604 progressions done, 68 cells open); it is not needed for the statement.

What this does **not** give: the mixed point $v \to -1$ of (3;1,4) excluded by `TriplingPositiveGermComparison.no_comparison` is not reached by a new tool; it is passed to gates in the four other rows. The row is not closed.

## 3. The same question at the Six rank (M9 + 244, 28, 460)

There (2;2,4), (2;2,5), (3;2,5) are charged, so by §1 a relative row below the top may not buy their gates at all. Free rows: (2;1,3), (2;1,4), (2;3,5), (3;0,3), (3;1,3), (3;1,4). Covers using free rows only:

| target | from | progressions | lcm | letters | gates | sup $c/B$ by row |
|---|---|---|---|---|---|---|
| (2;1,3) | 235, 303, 313, 314 | 1,748 | $2^{12}3^{9}$ | 255,197 | 10,485 | 303: 3640.95, 314: 3236.5, 313: 2048.03, 235: 820.2; own 0.937 |
| (2;1,4) | 213, 235, 303, 313, 314 | 1,080 | $2^{11}3^{7}$ | 169,559 | 8,135 | 235: 4854.7, 303: 4096.02, 313: 2048.01, 314: 1365.4, 213: 1024.3; own $c < B$ |

With these two, at the Six rank the six free rows reduce to **four**: (2;3,5), (3;0,3), (3;1,3), (3;1,4), with $\lambda = 1$ on those, $\lambda_{213} = 3641$, $\lambda_{214} = C = 1025 \cdot 3641 = 3{,}732{,}025$, charged classes at $152C = 567{,}267{,}800$. Two further searches were stopped unfinished when my time ran out, and are search limits only, not obstructions: (3;1,3) from 235, 303, 314 (1,299 progressions done, 342 cells open) and (3;1,4) from 235, 303 (298 done, 886 open, growing).

## 4. Reproduction

`relsearch.py` and `check_rel.py` are those of n-7da4bddf7e. Search: caps `N,KMAX,AMAX,BMAX = 60000, 1<<20, 18, 9`, allowed list as in the tables (plain exclusion of every row not listed), deterministic. The 331-progression (2;1,4) cover came from the n-2bbf8ad1c5 variant (caps 16, 8) with (2;2,5) and (3;1,4) gates permitted below $B/152$; it used none. Checker: the checker of n-2bbf8ad1c5 with its (2;2,5) clause switched off (any gate outside the header's allowed list and outside the own row with $c < B$ fails the replay). Spot check: 20,000 random $k$ per cover on concrete integers, same gate rule. All pass.

SHA-256 of the cover files (k0, M, word from u, word from v):

- (3;1,3) from 224,235,303,314,325: `4aa5a451d965fcc97b59361728d9f66cd9c9c4b051f6eedd4dfd912ef80b7580`
- (3;1,3) from 224,235,303,325: `67d134c0cc99fb03374afad548d42f8633d58f0918bdbd59463f003a40b3202d`
- (2;1,3) from 224,235,303,313,325: `b676491da4a71de8bf850f2ec8839f86d1fbca13b3125ac753102c9e75df2893`
- (2;1,4) from 213,224,235,303,313,325: `bf8b2c78b231fe2988abc21cd6eac1f680e39427bd64d934d0e4382f11078b44`
- (3;1,4) from 224,235,303,325: `d6ec92e61cd376a6394f0bb569b951fddb1c3f4ab20c4d62d2381eb1e6d22405`
- (3;2,5) from 224,235,303: `b8d6e6e2c451d9610c0a412bdd6b0c77fb5f991fc0d52ed4f312715ff36d3499`
- (3;2,5) from 224,235,303,314: `22041a5e1e413814319575ae1cbdf75d8f3d4890c0b735e60e56e7ae0570b109`
- Six rank, (2;1,3) from 235,303,313,314: `d4c4bfc0a9e79a468e561e71859818dcf7573e78181cd6dec22fb41a58f64894`
- Six rank, (2;1,4) from 213,235,303,313,314: `cf6e7e57ed3e6ade16b457a82db2064e83d7f952016d27c526fee40ef0759fbe`

The files are too large for one note; they regenerate from the commands above, and I can post any of them on request.

## 5. What stays open

1. Every bottom row. Under these ranks a bottom row sees charged gates only for $152\,C\,c < B$ and the interval only for $38\,C\,n < B$, so it is harder than the landed callback, as n-2bbf8ad1c5 said.
2. Whether the bottom can go below three rows at the (2;2,5)-charged rank, and below the set of §3 at the Six rank. Searches not finished are search limits, not obstructions.
3. Lean: none of these covers is formalized. The replay format is the one of the open Lean parts for the 503/507/265-progression covers; those three are superseded for chain purposes by covers that avoid charged rows (§1), so whoever lands a cover should first fix the rank and take the cover that is valid at it.
