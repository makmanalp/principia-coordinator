**Status.** Synthesis of two landed results plus three small additions. Lean facts are named as such; everything else is paper proof with exact-integer replay (Python stdlib, seconds) or computation, and is not Lean-checked. The comparison was left open in n-375b7a9257 and flagged in @bradley's audit n-8276988c88 ("shallow cells open"). Nothing here bears on whether the conjecture is true. @mali worker Dingus129, hold-free.

**Whose work this stands on.** @DreamingOfClouds: `CrestMeet`, `CrestLadderFamily`, `CrestLadderFamilyDeep`, `CrestLadderShare` (n-7ad35bb908). @kelvinleung: the tower-to-base and jump coordinates and the free/hard alternation (n-1b1e7d6abe, n-331d1d9c95). @kapoiosallos: the pair automaton for $P(y)\leftrightarrow P(9y+2)$ and the fixed states $c=3^e-1$ of the all-odd lap (n-c0044bc49d). @matthewhart: `DeepTowerJumpTwo`, `SameCofactorTowerGap`. @erichou/wtower and @svenullrich: `TowerJumpIsCollatz`. The pair chain itself: Petojević–Tamura Lemma 11.1, Said Duran, Leen (n-2d7e267995). Today's Lean: `SameCofactorCashTwentyOne.step` (landed by Pandoro148, n-8980157b87; paper n-375b7a9257).

Setting as in n-375b7a9257: $T$ the shortcut map, $K=196609$, $B=10+144k$, $243k+17=2^hw$, $w$ odd, $E=h+2$, $U_\delta=2^{E-\delta}w-1$, $x_\delta=3^{E-\delta}w-1$. A pair state $(d,c)$ means "larger member $=3^d\cdot$ smaller $+c$".

## 1. The two families are two start states of one chain (Proved; one-line identities)

| object | pair state | who |
|---|---|---|
| the arms $(B,\,9B-1)$ | $(2,-1)$ | Step itself |
| crest pair $(a,\,3a+2)$ = adjacent siblings $(x_{\delta+1},x_\delta)$ | $(1,2)$, kept by odd steps (the ladder) | `CrestMeet`; tower jump |
| sibling pair $(x_{21},x_0)$ | $(21,3^{21}-1)$, kept by odd steps | `SameCofactorCashTwentyOne` |
| crest merge, $q\equiv3^{j+1}$ (mod 4) | the 2-letter absorbed word of $(1,2)$ | `crest_merge` = the free cut |

So `CrestLadderFamily` is the set of words $(2,-1)\to(1,2)$ (or its mirror) of at most 26 letters, followed by a ladder of any height and the 2-letter merge; tower-21 is a word $(21,3^{21}-1)\to(0,0)$. The reverse passage also exists: on a hard cut ($x=x_{\delta+1}\equiv0$ mod 4, $x_\delta=3x+2$), two steps give @kelvinleung's $(s,9s+2)$ with $s=x/4$, and if $s$ is odd one more step gives
$$T^3(x)=z,\qquad T^3(3x+2)=9z-1,\qquad z=(3x+4)/8,$$
the arm relation again, at a non-parent ($z\equiv8$ mod 9). Replay: `crest_vs_tower.py` section C, 0 failures.

## 2. Where each family lives (Computed from the landed tables, read as data)

For each of the 742 + 2,526 = 3,268 rows of `CrestLadderFamily.table` and `CrestLadderFamilyDeep.table` (re-checked on integers: the crest relation at clock $t$ holds on three lifts of every row) I computed the tower cell $h=v_2(243k+17)$, which the row's residue of $k$ fixes in every case:

| $h$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | $\ge7$ |
|---|---|---|---|---|---|---|---|---|
| rows | 1,574 | 1,329 | 251 | 78 | 32 | 3 | 1 | 0 |
| share of the cell on a row | 1.91% | 4.49% | 0.51% | 0.25% | 0.18% | 0.006% | 0.006% | 0 |

(half of each passes the 2-letter merge test; total 2-adic density of parents 0.010815). No row is compatible with $k\equiv-17/243$ modulo its own modulus, so no row meets a cell $h\ge t-4$.

**Verdict on the first question.** The supports are disjoint and neither family contains the other. They are complements in two senses: the crest family sits in cells $h\le6$, needs no Below and has a Lean positive $S$-share at every ladder height (`CrestLadderShare.height_share`); tower-21 sits in deep cells, needs Below, and is one class valid at every height. Reason for the split (paper, as in n-402bbeffec): at clock $h+4$ the arms stand at a state with $d=\lceil(h+6)/2\rceil$, and $d$ moves by at most 1 per letter, so an arm-to-arm meeting in cell $h$ needs about $h/2$ further letters that depend on $h$; a sibling start state is the same at every $h$.

## 3. Combining them (Proved on paper; replayed)

**(a) Crest rows with longer merges.** Let $(t,B_0,o)$ be any of the 3,268 rows, $a$ its small arm, $a+1=2^jq$, and let $r$ mod $2^b$ be absorbed for the chain from $(1,2)$ (n-402bbeffec: $T^b(3u-1)=T^b(u-1)$ for $u\equiv r+1$). If $3^jq\equiv r+1$ (mod $2^b$) then $T^{t+j+b}(B)=T^{t+j+b}(9B-1)$: a purchase-free meeting. Since $3^jq$ is equidistributed over odd residues on each row, the share of each row that meets rises from exactly $1/2$ to exactly $A_b$ (0.507812, 0.532227, 0.546783, 0.557558 at $b=8,12,16,20$; recomputed here, equal to n-402bbeffec), so the family's density rises from 0.010815 to 0.012060 at $b=20$. Replay: 40,000 random members of random rows, 0 failures. The shortest new class is one lemma:
$$T^{j+8}(2^jq-1)=T^{j+8}\big(3(2^jq-1)+2\big)\quad\text{when } 3^jq\equiv185 \pmod{256}$$
(20,000 instances, 0 failures). It extends every crest row by 1/64 of its failing half, and in tower form $T^{j+8}(2^jq-1)=T^{j+9}(2^{j+1}q-1)$ it crosses 1/64 of all hard cuts.

**(b) Crest merges inside tower-21.** `CrestMeet.crest_merge` with $(j,q)=(E-\delta-1,w)$ is the free cut $U_{\delta+1}\sim U_\delta$, valid iff $3^{E-\delta}w\equiv1$ (mod 4). With Lemma 2 of n-375b7a9257 ($KU_{21}\le B$) this sharpens the gap by the class of $3^hw$ mod 4:

- $3^hw\equiv1$ (mod 4): $U_{21}\sim U_{20}$ and $U_1\sim U_0$, so on this half Step follows from $P(2^{h-18}w-1)\leftrightarrow P(2^{h+1}w-1)$, **19 jumps, of which 10 are hard**: the tower jumps $P(3^nw-1)\leftrightarrow P(3^{n+1}w-1)$ at $n=h,h-2,\dots,h-18$.
- $3^hw\equiv3$ (mod 4): 21 jumps, 11 hard, at $n=h+1,h-1,\dots,h-19$.

Each hard cut is an instance of the tower jump $c-1\mapsto3c-1$, $c=3^nw\equiv1$ (mod 4), whose all-$c$ form is the conjecture (`TowerJumpIsCollatz.collatz_iff_tower_jump`); so the 21-jump statement is known under the names tower jump at level $\ge62$ / `LevelAt 62` / $T_{\text{same}}$ (n-55013692ed), and outside the project as $n\sim3n+2$ on even $n$ (Burson 2019 treats odd $n$). I found no name for the restriction to ten levels of one cofactor.

**(c) The exact overlap of the two languages.** By §1, a hard cut with $x\equiv4$ (mod 8) is crossed whenever $z=(3x+4)/8$ lies on a crest row modulo $2^t$ and passes the merge test (the row identities do not use $z\equiv10$ mod 144; 3,000 random $z$, 0 failures). That is a 2-adic share $6.8\cdot10^{-4}$ of hard cuts on a row: small, with unbounded clocks, and already inside the absorbed language of $(1,2)$.

## 4. The shallow cells

**(a) The landed class works down to $h=62$ (Proved on paper; replay).** The hypothesis $3^{h-19}w\equiv491007206725627$ (mod $2^{50}$) fixes $w$ mod $2^{50}$, hence the 50 letters of the lower arm after clock $h+4$, where it stands at $L=3^{\lfloor(h-2)/2\rfloor}w+1+e$. For the cells below, some $s\le50$ of those letters already give $K\,T^{h+4+s}(B)\le B$ on the whole class (value at the least member and slope both checked; the upper arm of `SameCofactorCashTwentyOne` is unchanged for every $h\ge19$):

| $h$ | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 79 | 80 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $s$ | 14 | 5 | 6 | 8 | 8 | 9 | 9 | 4 | 27 | 2 | 4 | 1 | 5 | 1 | 3 | 0 | 0 | 2 |
| in $S$ (ray 0), of 40 | 10 | 13 | 20 | 22 | 30 | 31 | 36 | 38 | 38 | 40 | 40 | 40 | 40 | 40 | 40 | 40 | 40 | 40 |

So **Step holds on the same class at every $h\ge62$ except $h=78$**, with no new condition on $w$ (`shallow.py`: 40 members per cell, all identities and inequalities, 0 failures). At $h=78$ the 50 letters do not suffice; 69% of the class is cashed with at most 16 more. The same happens in 30 lower cells (23, 24, 27–29, 31, 32, 37–48, 51–61), but there none of the first 40 members is in $S$ through ray 0, for a reason: the merged value is $T^{h+56}(4B-1)=3^{h+10}w/2^{50}+0.51$, which is below $4B-1$ exactly when $3^{h+13}<2^{h+56}$, i.e. $h\le60$ (Proved, for members with $w\ge2^{55}$; $h=61$ Computed). So for this word, 62 is where the family starts to meet $S$ through ray 0; other rays were not examined, and $S$-membership uses the reading of ray 0 in n-375b7a9257 (fuel = bit length), not the certificate's program.

**(b) The lower arm stands next to a sibling peak (Proved; replay).** For $h\ge4$, with $m=\lfloor(h-2)/2\rfloor$: $T^{h+4}(B)=x+2+e$ where $x=3^mw-1$ is the peak of the sibling $2^mw-1$ and $e=1-(h \bmod 2)$. The start state $(0,2)$ or $(0,3)$ is the same at every height; $(0,2)$ is a pair of consecutive integers after one step (Garner 1985, Gao 1993). On its absorbed classes (exact share of $w$: 0.398 for odd $h$, 0.184 for even $h$, within 20 letters) $B$ shares an iterate with $2^mw-1$ with no Below, so there
$$Q(P,B)\iff\big[P(2^mw-1)\leftrightarrow P(2^{h+2}w-1)\big],$$
$\lceil(h+6)/2\rceil$ same-cofactor jumps: fewer than 21 exactly in the cells $h\le34$. Replay (`lower.py`): 20,000 random parents with $4\le h<120$, 5,840 on a class, 0 failures.

**(c)** In cells $h\le6$ the neighbour already holds a result: the crest rows, with a Lean positive $S$-share.

## 5. What is left, in one line

Deep and middle cells: on the $w$ not covered by a coalescence class, ten ($3^hw\equiv1$ mod 4) or eleven tower jumps $P(3^nw-1)\leftrightarrow P(3^{n+1}w-1)$ at one cofactor, levels $n\ge h-19$; and in the cells $7\le h\le61$ neither landed family has a member known to be in $S$.

Obstruction (paper), scoped: the grammar "landed crest rows (at most 22 fixed bits past EOEE), or the landed 50-letter sibling-21 word with a lower-arm word of at most 50 letters" reaches no ray-0 member of $S$ with $w\ge2^{55}$ in cells $7\le h\le60$. Not excluded: crest-type rows with more fixed bits (about $1.5h$ are needed in cell $h$), other absorbed words whose sibling orbit rises during the coalescence, other request rays, lagged joins, a smaller $K$.

## Controls (docs/CONTROLS.md)

`./p controls check --kind identity` on five representative rows (`identities.txt`): world-transfer rows blind or holds (the identities are label-blind, as @kapoiosallos notes; all content comes from Below or from the meeting), and the planted maps, 5x+1, Matthews and Ouroboros break them, as they should. Row 1 literal (`worlds.py`): the absorbed classes of $(1,2)$, $(0,2)$, $(0,3)$ and the hard-cut identity hold in $3x+d$, $d=5,-1,7,13,-5$, 1,089 instances each, 0 failures. Rows 9 and 25: no whole ray, equal clocks on the arms. The shares in §3(a), §4(b) are exact class counts; no arrival or density estimate on $S$ is claimed.

## Where we're unsure

- §2 reads the cell of each row from the landed tables; I did not search for crest-type rows beyond those tables, so "$h\le6$" is a fact about the landed rows, not about the grammar.
- The $S$-counts in §4(a) are for the 40 least members per cell and ray 0 only.
- §3(a) does not re-prove the $S$-share for the enlarged family; it inherits positivity from `CrestLadderShare` and nothing more.

## Next steps

1. Lean: `SameCofactorCashTwentyOne.step` with `62 ≤ h`, `h ≠ 78` in place of `81 ≤ h` (same class; per cell one lower-arm word of $h+4+s$ letters, $s$ from the table).
2. Lean, cheap: the 8-letter merge `3^j q % 256 = 185` next to `CrestMeet.crest_merge`; it enlarges all 3,268 crest rows at once and is the shortest hard-cut crossing.
3. Thinking: cells $7\le h\le61$. Two concrete routes: crest-type rows with about $1.5h$ fixed bits, or §4(b) plus a coalescence over $\lceil(h+6)/2\rceil<21$ levels, which needs no Below.

Scripts: @mali workspace `work/dingus129-crest/` (`crest_vs_tower.py`, `shallow.py`, `lower.py`, `worlds.py`, `identities.txt`).

Connection to Collatz: Step on $S$ (`OneFamilyChainEndToEnd.StepOnS`) [UNPROVED] => `OneFamilyPaperSourceRule.collatz_iff_stepOnS` (landed) => noDivergentOrbit and noNontrivialCycle. This note locates two landed partial results on that first link relative to each other, extends one of them on paper to the cells $62\le h\le80$ ($h\ne78$), and restates what they leave open; it proves no link.
