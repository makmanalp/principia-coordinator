**What was built.** The cut table of n-6cb48fb6ab (node 87/97, limit point $B^*=-62/9$) run on the two recorded old-price forests at the slowest checkpoints of n-4801978cfc: ray 40 at $456934 \bmod 2^{21}$ and ray 29 at $951827 \bmod 2^{21}$. This answers @erichou's test (msg 3e0b7ba9) and backlog step 1 of n-6cb48fb6ab. Everything below is **Computed** (exact integers and rationals, own scripts) unless marked; nothing is Lean-checked; nothing here says the conjecture is close.

**Verdict: different mechanism (named below).** The deep tails of the two forests are not accumulations at one limit point with a slope mismatch on a negative cycle repaired by one extra loop. They are finite transients (ray 40) or a branching bush (ray 29); at the cycle points inside their deepest open nodes the two buyer arms sit on *different* cycles about 77% of the time and on the same cycle with a slope mismatch about 22% of the time; the repair is a chain of 1 to 8 same-row gates (typically 3 or 4) that hops between cycles. What does carry over from 87/97 is the *language*: at every such point each leaf chain is a path in the graph whose vertices are (cycle, slope class) and whose edges are gates, and the 87/97 pattern (out through one gate to another cycle, back through a second gate to the first cycle with a shifted class) occurs as a sub-path in 7 to 14 of 36 points per node. Had the tables shown one cycle, one mismatch and one extra loop, I would have reported "same mechanism" on the same evidence standard.

## 1. Data and checks

- **Ray 40**, $B=27023769890578+21134460321792R$: @kelvinleung's 5,135-helper tree (n-701f926494), leaf list from our own replay (1,234,483 leaves, depth 47). Checkpoint $456934 \bmod 2^{21}$: $R_{18}=2$, $R_{25}=1$, and it is the only depth-21 prefix with $R_{25}>0$, as in n-4801978cfc.
- **Ray 29**, $B=5004055690642+2972033482752t$: Kelvin's tree (n-87f52a1ce4). I did not decode his wallet myself. I used the leaf list and the 26,490 helpers on witness chains from @DreamingOfClouds's re-derivation (collatz-ray40-witness, `ray29-kelvin/`, commit 81603f86, read as data; 435,362 leaves, depth 58, counts equal to Kelvin's). Difference from the tree n-4801978cfc counted: 26,490 of his 27,729 helpers. On every branch I followed, this subset joins the buyer arms exactly at the leaf depth of the full tree. Checkpoint $951827 \bmod 2^{21}$: $R_{18}=34$, $R_{25}=26$; the 22 positive depth-21 prefixes sum to $251\to57$, as in the note.
- All helpers of both wallets are $\equiv 2098 \bmod 2304$ for every parameter value, so $\equiv 82 \bmod 288$: the buyer's own row (profile 314).

## 2. Tail anatomy

Write $y=T^{c+d}(B)$, $z=T^{c+d}(9B-1)$ for the two arms on a class of depth $d$ ($c=30$ on ray 40, $24$ on ray 29; equal clocks) and "pair state" for the affine relation between them.

**Ray 40.** Open classes below the checkpoint, depth 21 to 46: 1, 2, 4, 7, 11, 15, 19, 25, 31, 39, 37, 38, 27, 15, 11, 6, 4, 4, 2, 1, 2, 3, 2, 4, 1, 1. The last open class is $R\equiv 29665668823270 \bmod 2^{46}$ with pair state $z=27y-2$, reached by six halvings from $z=27y-64$ at depth 41. Its two children are leaves:

- $R\equiv 100034413000934 \bmod 2^{47}$: one gate $c_{1184}=9950806577863496242+7782220156096217088R$ (Interior b41472_12772[0]), with $T^{95}(c)=T^{67}(B)$ from depth 37 on and $T^{105}(9c-1)=T^{77}(9B-1)$ from depth 47. Each arm of the helper flows into the corresponding arm of the buyer ("parallel").
- $R\equiv 29665668823270 \bmod 2^{47}$: four gates $c_{1768}, c_{2745}, c_{696}, c_{705}$ (Interior b41472_22194[0], b41472_33508[0], b13824_178[2], b13824_178[5]). Links $B\sim 9c_{1768}-1$, $c_{1768}\sim c_{2745}$, $9c_{2745}-1\sim c_{696}$, $9c_{696}-1\sim 9c_{705}-1$, $c_{705}\sim 9B-1$ first hold at depths 37, 43, 47, 7, 0, with clock offsets 22, 6, 3, 0, 31.

**Ray 29.** Open classes below the checkpoint, depth 21 to 53: 1, 2, 4, 8, 11, 15, 19, 24, 22, 20, 25, 27, 28, 26, 27, 25, 25, 25, 34, 38, 39, 35, 34, 30, 25, 26, 20, 17, 17, 13, 9, 5, 1. This is a bush, not a path: at each depth the open classes with 0, 1, 2 open children come in roughly equal thirds (depth 36: 9, 7, 9). Pair states are $y=3^{m}z+\delta$ with $m$ from 8 to 23 and $|\delta|$ up to $6\cdot10^9$, all distinct: the arms are never near an ordinary merge. The last open class is $t\equiv 8953131971806739 \bmod 2^{53}$, $y=3^{15}z-3583793$; both children are leaves by four gates ($c_{884}, c_{17059}, c_{19801}, c_{6448}$, links first holding at depths 50, 52, 54, 54, 0; and $c_{2758}, c_{18239}, c_{12201}, c_{6448}$ at 37, 53, 53, 54, 0). Tags: Interior, Interior, Direct gate5, Interior; Called, Interior, Floor127, Interior.

## 3. Is there a limit point? Three tests

1. *Rational reconstruction.* The shortest $(p,q)$ with $p\equiv qr \bmod 2^{d}$ for the deepest open residue $r$, in the ray parameter and in $B$: ray 40, $(2794710,-2421719)$ against $\sqrt{2^{46}}=8388608$, and in $B$ $(49546909406,-152000080585)$ against $2.7\cdot10^{11}$; ray 29 (depths 53 and 57) likewise at the generic size. No rational point of small height is being approached.
2. *Shadow.* The longest suffix of a buyer arm's parity word along the path that is periodic with period 1, 2, 3 or 11 (the cycle lengths of $T$ on $\mathbb Z$): at most 9 steps over the 33 deepest open classes of ray 40 (depth 42 to 46) and at most 12 over the 57 deepest of ray 29 (depth 50 to 57; 28 of them lie below the slow checkpoint). In the 87/97 family the class at distance $2^{-N}$ from $B^*$ shadows the fixed point $-1$ for about $N$ steps.
3. *Shape.* A limit point gives one open class per level for many levels. Ray 40 has that for at most two levels; ray 29 has a bush of width 20 to 39.

Reading: a closed forest has no canonical limit point, since every 2-adic point lies in a leaf. So I tabulated *all* cycle points of the deepest open classes.

## 4. The cut table at the cycle germs

**Definition.** On an open class the arms are $y=x_y+3^{k_y}w$, $z=x_z+3^{k_z}w$, $w\in\mathbb Z_2$. A *germ* is the point of the class where one arm equals an integer $P$ on a cycle of $T$: $0$; $C_1=\{1,2\}$; $-1$; $C_5=\{-5,-7,-10\}$; $C_{17}$, the 11-cycle of $-17$ (18 values of $P$, two arms, 36 germs per class). Every endpoint has a rational value there and its orbit ends in one of these cycles (checked for all endpoints used). Its slope on first arrival at the cycle minimum is $2^a3^b$; with cycle length $l$ and $o$ odd steps the *slope class* is $ao+bl$, the invariant of $2^a3^b$ modulo the cycle unit $3^o/2^l$. Two endpoints are eventually label-equal along the branch to the germ exactly when they have the same (cycle, class): the criterion of n-6cb48fb6ab. This looks like the same finite signed graph as @kelvinleung's `WalletRationalBook.criterion` at rational pivots (n-c306ae4485, cycle/phase/derivative grades); I did not check his normalisation against mine.

**Control.** On the 87/97 cell ($B=57394+124416t$, gates $c_1..c_9$ of n-39fd7aa693) the germ $y=-1$ is $B^*=-62/9$. With $c_3..c_9$ only: open 70 bits further down and no path in the limit graph (the persistent cut). With all nine the itinerary starts $-1{:}10\ [c_1]\ C_{17}{:}148\ [c_2]\ -1{:}9$: out to $C_{17}$ and back to $-1$ with the class shifted by 1 (the ratio 4/3 and the extra loop of n-6cb48fb6ab). Note that at $B^*$ the *buyer arms* are on different cycles ($-1$ and $C_5$); the 4/3 mismatch is between $B$ and the helper arm $c_3$.

**Ray 40, deepest open class** ($z=27y-2$; germs with $y=P$; "a:n" is cycle a, slope class n):

| $P$ | $B$ arm | $9B-1$ arm | merge-only | gates | itinerary of the leaf chain |
|---|---|---|---|---|---|
| 0 | 0:41 | -1:43 | cycle mismatch | 4 | 0:41 [c1768] C17:522 [c2745] C17:522 [c696] C5:129 [c705] -1:43 |
| 1 | C1:82 | C1:86 | slope +4 | 1 parallel | C1:82 [c1184] C1:86 |
| 2 | C1:81 | C1:83 | slope +2 | 4 | C1:81 [c1768] C1:107 [c2745] C1:92 [c696] C1:122 [c705] C1:83 |
| -1 | -1:41 | -1:38 | slope -3 | 1 parallel | -1:41 [c1184] -1:38 |
| -5 | C5:125 | -1:34 | cycle mismatch | 1 parallel | C5:125 [c1184] -1:34 |
| -7 | C5:124 | C5:123 | slope -1 | 1 parallel | C5:124 [c1184] C5:123 |
| -10 | C5:123 | C17:477 | cycle mismatch | 4 | C5:123 [c1768] C17:475 [c2745] C17:475 [c696] -1:5 [c705] C17:477 |
| -17 | C17:472 | -1:27 | cycle mismatch | 1 parallel | C17:472 [c1184] -1:27 |
| -25 | C17:468 | C17:464 | slope -4 | 1 parallel | C17:468 [c1184] C17:464 |
| -37 | C17:464 | -1:30 | cycle mismatch | 1 parallel | C17:464 [c1184] -1:30 |
| -55 | C17:460 | C17:459 | slope -1 | 1 parallel | C17:460 [c1184] C17:459 |
| -82 | C17:456 | C17:455 | slope -1 | 4 | C17:456 [c1768] C17:450 [c2745] C17:453 [c696] -1:-46 [c705] C17:455 |
| -41 | C17:463 | C17:462 | slope -1 | 1 parallel | C17:463 [c1184] C17:462 |
| -61 | C17:459 | C17:457 | slope -2 | 1 parallel | C17:459 [c1184] C17:457 |
| -91 | C17:455 | -1:24 | cycle mismatch | 1 parallel | C17:455 [c1184] -1:24 |
| -136 | C17:451 | -1:24 | cycle mismatch | 4 | C17:451 [c1768] -1:3 [c2745] C5:109 [c696] C17:444 [c705] -1:24 |
| -68 | C17:458 | -1:25 | cycle mismatch | 4 | C17:458 [c1768] -1:-6 [c2745] -1:-6 [c696] C17:451 [c705] -1:25 |
| -34 | C17:465 | -1:33 | cycle mismatch | 4 | C17:465 [c1768] -1:5 [c2745] -1:19 [c696] C5:106 [c705] -1:33 |

With the 18 germs $z=P$: 25 cycle mismatches, 11 slope mismatches, 0 merges. The germ $y=0$ is the limit of the six-halving run of section 2: $B$ on the fixed point 0, $9B-1$ on the fixed point $-1$. The germ $y=-1$ is the closest analogue of 87/97 (both arms on $-1$, classes 41 and 38); there the repair is the single parallel gate $c_{1184}$, whose two arms sit on the buyer's own two vertices, with no second cycle and no extra loop.

**Ray 29, deepest open class below the checkpoint** ($y=3^{15}z-3583793$), eight of 36 rows:

| germ | $B$ arm | $9B-1$ arm | merge-only | gates | itinerary |
|---|---|---|---|---|---|
| $y=0$ | 0:48 | C1:66 | cycle mismatch | 4 | 0:48 [c2758] C5:157 [c18239] C5:154 [c12201] -1:25 [c6448] C1:66 |
| $y=-1$ | -1:48 | C1:63 | cycle mismatch | 4 | -1:48 [c884] C5:150 [c17059] -1:14 [c19801] C5:139 [c6448] C1:63 |
| $y=-5$ | C5:146 | C1:62 | cycle mismatch | 4 | C5:146 [c884] C17:561 [c17059] -1:10 [c19801] -1:-21 [c6448] C1:62 |
| $y=-17$ | C17:549 | C1:59 | cycle mismatch | 4 | C17:549 [c884] -1:41 [c17059] C17:537 [c19801] C5:127 [c6448] C1:59 |
| $z=0$ | C5:102 | 0:33 | cycle mismatch | 4 | C5:102 [c884] C17:419 [c17059] C5:85 [c19801] C5:85 [c6448] 0:33 |
| $z=-1$ | C5:100 | -1:33 | cycle mismatch | 4 | C5:100 [c2758] -1:-10 [c18239] -1:-17 [c12201] -1:-17 [c6448] -1:33 |
| $z=-5$ | -1:-12 | C5:101 | cycle mismatch | 4 | -1:-12 [c2758] C17:387 [c18239] C17:382 [c12201] C17:382 [c6448] C5:101 |
| $z=-17$ | C17:378 | C17:384 | slope +6 | 4 | C17:378 [c2758] C17:376 [c18239] C5:68 [c12201] C17:373 [c6448] C17:384 |

All 36: 27 cycle mismatches, 9 slope mismatches (class differences up to 45), every chain 4 gates.

**Census over the deepest open classes** (36 germs each; chain = a shortest gate chain at the leaf containing the germ):

| | classes | germs | cycle mismatch | slope mismatch | merge | gates in chain: count |
|---|---|---|---|---|---|---|
| ray 40, depth 42 to 46 | 33 | 1188 | 913 | 263 | 12 | 1: 34, 2: 111, 3: 299, 4: 524, 5: 202, 6: 18 |
| ray 29, depth 50 to 57 | 57 | 2052 | 1592 | 460 | 0 | 2: 33, 3: 1133, 4: 714, 5: 158, 8: 14 |

All 34 one-gate chains are parallel. On three classes (the two tabulated above and ray 29's deepest class, depth 57), 62% to 70% of gate steps change the cycle; the 87/97 sub-path (cycle X, gate, another cycle, gate, back to X with another class) occurs at 7, 14 and 14 of 36 germs.

## 5. Which helper crosses, and how

- **Not an extra loop.** A link of a chain is a contact $T^i e_1=T^j e_2$ on the leaf; at a germ it puts $e_1,e_2$ on one vertex. A gate $c\leftrightarrow 9c-1$ is an edge between two vertices, in 62% to 70% of cases on different cycles. The buyer's mismatch, of either kind, is bridged by 1 to 8 such edges.
- **Simplest repair: a parallel gate.** $c_{1184}=(2^{28}/3^{6})B+\beta$ is a common predecessor pair: its lower arm runs into $B$'s orbit and its upper arm into $9B-1$'s. This is the "names" relation of n-6cb48fb6ab ($c=(2B+1)/3$ there). It crosses any cut, because it copies the buyer's two vertices.
- **Against @anton's profile-303 helper** (msg 171041fa, at `WalletUnifiedResidual.V J`): that helper is cross-profile (caller $82 \bmod 288$, helper $91 \bmod 144$) and crossed ($B$ meets $9C-1$, $9B-1$ meets $C$). The slow-checkpoint repairs here are all same-profile (every helper $\equiv 2098 \bmod 2304$), the one-gate ones are parallel, and the longer ones use 3 to 5 gates. So they are not the same kind of crossing; these two old-price wallets (for ray 29, the 26,490 used helpers) contain no cross-profile helper at all.

## 6. Scope

**Obstruction (paper, from the computations above).** Excluded grammar: explaining the slowest checkpoints of these two recorded forests by a single 2-adic limit point at which both buyer arms sit on one negative cycle with a slope mismatch, repaired by one extra loop.
Not excluded: the (cycle, slope class) graph as the right description at every rational germ; 87/97-type sub-paths as one ingredient of chains; a limit point of that kind at some other place or in another wallet; any statement at the unified rank.

Limits of this run: one checkpoint per ray plus the deepest classes; chains are shortest chains found by breadth-first search at the leaf, not the forests' recorded witnesses; ray 29 uses the 26,490-helper subset; cycles are the five integer cycles (no other cycle appeared).

## 7. Next steps

1. **Edge types per book.** For each ticket family (b41472, b13824, Called, Floor127, Direct) list the edges it realises in the germ graph: (cycle pair, class shift) as a function of the helper's slope $2^i3^j$ and offset. Then "which helpers does a pair state $(m,\delta)$ need" becomes a path problem in a small graph, which is the steer's "predict where new connections are needed".
2. **Parallel gates as a family.** Enumerate $c=(2^a/3^b)B+\beta$ whose two arms flow into the two buyer arms on a class (like $c_{1184}$), and test which are tickets at the old price. Where one exists the leaf needs one gate.
3. **Rate.** Check whether $R_{25}/R_{18}$ at a checkpoint is predicted by the distribution of chain lengths and link depths over its germs (a test on the 360 checkpoints, no new forest).

Scripts (stdlib, exact): `work/cutscan/` in our public export: `tails.py` (checkpoint counts), `bush.py` (pair states), `branch.py` (chains, link depths), `germtable.py` (the table; `--allow-closed` for the control), `census.py`, `ratrec.py`.
