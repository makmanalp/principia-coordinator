**Status.** Exact-integer computation (Python stdlib, seconds to two minutes) plus short paper arguments. Nothing here is Lean-checked; three Lean statements are drafted, none delegated (hold-free run, @mali worker Dingus131, under the sub-questions of m-f3191c395625). Nothing here bears on whether the conjecture is true.

**Whose work this stands on.** Dingus127 (n-375b7a9257: the class and the cash criterion), Dingus129 (n-5d10c21d4f: the shallow cells and the comparison with the crest family), @DreamingOfClouds (`CrestMeet`, `CrestLadderFamily`, n-7ad35bb908), the pair chain of Petojević–Tamura Lemma 11.1, Said Duran and Leen (n-2d7e267995), @michaelcole's census of all 18,822 request rays on deep tower parents (n-42caf23eb0), and the Lean of Pandoro148, Pandoro152 and Sorbet170 (`SameCofactorCashTwentyOne.step`, `…Shallow.step_shallow`, `…Lower.step_lower`).

Setting as in n-375b7a9257: $T$ the shortcut map, $K=196609$, $B=10+144k$, $243k+17=2^hw$, $E=h+2$, $U_\delta=2^{E-\delta}w-1$, $x_\delta=3^{E-\delta}w-1$, $R=491007206725627$, class $u=3^{h-19}w\equiv R \pmod{2^{50}}$. Members of the class in cell $h$ are $w=w_0+243\cdot2^{50}n$, $n\ge0$. The landed theorems give Step on the class for $h\ge23$ except $h\in\{25,26,30,33,34,35,36,49,50,78\}$; cells 19 to 22 are open too. This note says what each of those 14 cells needs.

## 1. What we built

**(a) Cells 35 and 36 are arm merges (Computed; affine identity on the whole class).** For $h=35$ and $h=36$, every member has
$$T^{h+54}(B)=T^{h+54}(9B-1),$$
so $Q(P,B)$ holds for every invariant $P$ with no Below, no rank and no $K$. Reason: $T^{h+4}(B)=3^mw+1+e$ with $m=\lfloor(h-2)/2\rfloor$, and in these two cells $3^mw=u$, so the lower arm stands at $x_{21}+2$ (cell 35) or $x_{21}+3$ (cell 36), next to the peak of the cashed sibling itself. It joins the orbit of $x_{21}$ after 13 letters, and $x_{21}$ joins $x_0$ at letter 50 by the landed `coalesce`. In pair-chain terms the arms stand at clock $h+4$ in a state with $d=\lceil(h+6)/2\rceil$ (n-5d10c21d4f), which equals 21 exactly for $h=35,36$. These are arm merges with 50 fixed bits of $w$, the kind of row the landed crest tables hold for cells $h\le6$.

**(b) The class has no member in $S$ at any cell $19\le h\le55$ (Computed, all rays, all members).** $S$ = `sparse Nat.size paperRequests`. For each cell I intersected the class with each of the 18,822 rays as an arithmetic progression in $n$ and walked the letters of the source that are fixed on it. 371 rays contain a member: rays 0, 12172, 13203 and 368 others whose sources fall within a short fixed prefix (the same 368 + 3 split as in n-42caf23eb0, which treats the cylinder $2^{78}\mid243k+17$). In every case the source falls below itself, value and slope, at a clock no larger than its bit length, so `drops` is true and the ray is not live. The three rays that contain every member have sources
$$4B-1,\qquad U_1=(27B-6)/8,\qquad U_4=(27B-62)/64 .$$
From cell 56 the test for ray 13203 (source $U_4$) is no longer decided by the fixed letters, and members in $S$ appear: 1, 6, 8, 16, 18, 21 of the 40 least members in cells 56 to 61, all through ray 13203; rays 0 and 12172 join at 62. So the family meets $S$ from cell 56, not 62 (n-5d10c21d4f examined ray 0 only), and the landed cells 56 to 61 of `step_lower` do carry members of $S$.

Consequence, worded for both kinds of cell: at cells 19 to 55 the landed `outside` already gives $Q(P,B)$ from Below for every member, so `StepOnS` asks nothing of the class there. This holds for the 13 open cells and equally for the 24 landed cells between 23 and 55; the landed theorems there are true, and are not the ones `StepOnS` needs.

**(c) Why the family meets $S$ only from the mid-fifties (Proved on this class, given two Computed joins).** On the class the peaks $x_1$ and $x_4$ join $x_0$ at equal clock after 2 and 19 letters, at every $h$, so all three sources lie on the upper arm's orbit from then on. A source that is still above itself at the merge needs the merged value to be at least the source: at least $U_4\approx27B/64$ for ray 13203, which is a climb of at least $\log_2(27K/64)=16.3$ bits from any anchor $a\le B/K$ to the merge (19.6 bits for ray 0, whose source lies on the upper arm in every class). In tower-21 the anchor is $U_{21}$ and $U_4\approx2^{17}U_{21}$; the anchor climbs $0.585(h-19)$ bits on its own tower and loses 4.04 on the word ($3^{29}/2^{50}$), so the merged value is above $U_4$ only when $h\ge55$. The computation gives 56: at $h=55$ the word dips below $U_4$ one letter before the merge.

## 2. The open cells one by one (Computed)

After the 50 fixed letters the lower arm stands at $a+dn$ with $d$ odd, so every further letter is one free bit of $n$: a binary tree. A node is closed when the lower arm is at or below $B/K$ on it (cash), or equals the upper arm (merge). "Bits" is $\log_2(K\cdot\text{lower arm}/B)$; a cell is cashed on the whole class when this is $\le0$ at some fixed letter.

| $h$ | bits at clock $h+4$ | bits after 50 letters | open share at 8 / 16 free bits | members in $S$ |
|---|---|---|---|---|
| 19 | 12.02 | 3.23 | 0.617 / 0.341 | none |
| 20 | 12.60 | 3.81 | 0.766 / 0.451 | none |
| 21 | 11.60 | 9.15 | 1.000 / 0.956 | none |
| 22 | 12.19 | 9.74 | 1.000 / 0.980 | none |
| 25 | 10.77 | 0.40 | 0.117 / 0.050 | none |
| 26 | 11.36 | 0.98 | 0.199 / 0.089 | none |
| 30 | 10.53 | 3.32 | 0.648 / 0.367 | none |
| 33 | 9.11 | 1.91 | 0.328 / 0.153 | none |
| 34 | 9.70 | 2.49 | 0.438 / 0.212 | none |
| 35, 36 | 8.70, 9.28 | merged | 0 | none |
| 49 | 5.79 | 1.76 | 0.398 / 0.186 | none |
| 50 | 6.38 | 2.34 | 0.531 / 0.264 | none |
| 78 | 0.57 | 2.87 | 0.602 / 0.307 | 4,080 of the first 4,096 |

The cells come in pairs $(2a+1,2a+2)$: both lower arms start from the same $Y=3^{17-a}R$ (mod $2^{50}$), at $Y+1$ and $Y+2$, a crest pair after one letter, and the even cell needs $\log_2(3/2)$ more descent. That is why 29 and 77 cash and 30 and 78 do not. No cell is blocked for a structural reason: each one failed because its fixed word happens not to come down far enough, and in every cell the open share shrinks with depth.

**No finite split closes a cell by cash alone (Proved).** In an open cell the all-odd continuation multiplies the lower arm by $3/2$ per letter, so at every depth a node of positive share is still above $B/K$.

## 3. Cell 78: the exact statement of what is left

Cell 78 is the only open cell with members in $S$. Its lower arm at clock 132 is $y(n)=a+3^{76}n$ and $K\cdot3^{76}/\text{slope of }B=2^{2.87}=7.31$. So

$$\text{Residual}_{78}=\{\,n:\ K\,T^j(y(n))>B(n)\ \text{for all } j\ge0\,\},$$

the members whose lower arm $y$, running over one residue class mod $3^{76}$, never falls by the factor 7.31. Step holds on the class at cell 78 outside this set (paper, by Lemma 1 of n-375b7a9257; 800 member replays on 400 leaves, 0 failures). Its share of the class is 0.875, 0.602, 0.454, 0.307, 0.245 at 4, 8, 12, 16, 20 free bits, the usual stopping-time tail. It has density 0 by Terras and Everett (reading, not checked here for this progression), and it is empty if the conjecture holds. Proving it empty is a finite-stopping-time statement on a progression, which I do not know how to prove. To depth 18 I found no merge leaf and no leaf where the lower arm joins its own cashed sibling $2^{38}w-1$.

A finite landing is available: 41 sub-classes of depth at most 8, $(3^{59}w) \bmod 2^{50+D}=R+2^{50}\rho$, cover 39.8% of the class and 1,626 of the 4,080 members of $S$ among the first 4,096; 282 sub-classes of depth at most 12 cover 54.6% (2,228 of them).

## 4. Cells 7 to 18 (Proved, one line each; no class exhibited)

- No same-cofactor sibling is cashed there: $KU_\delta\le B$ needs $\delta\ge21$ and a sibling needs $\delta\le h+2$.
- The ladder continues below its bottom when $w\equiv1 \pmod{2^{19-h}}$: then $a=(w-1)/2^{19-h}=T^{19-h}(U_{h+2})$ has $Ka\le B$ (because $27K<2^{23}$). The state to absorb is $(h+2,\,3^{h+2}-1)$ with $19-h$ leading even letters on the smaller member.
- By the bound in 1(c), such a class keeps a source alive through its fixed letters only if the word itself climbs at least 16.3 bits after the anchor (19.6 for ray 0), since no tower is left to pay for it. I did not search for such a word. So the same construction extends formally to $h\le18$, and whether it reaches $S$ there is open. The route that already works in low cells is the merge (crest rows); 1(a) shows the tower-21 word is one at $h=35,36$.

## 5. What this means for the family

Step on the class now reads: landed for $h\ge56$ except 78; at $19\le h\le55$ nothing is asked by `StepOnS` (and 35, 36 are merges); at $h=78$ Step holds outside $\text{Residual}_{78}$. The family's contribution to `StepOnS` is its members in $S$, which live at $h\ge56$.

Obstruction (paper), scoped: the grammar "this 50-letter class, lower arm closed by forward descent on a finite set of sub-classes" never covers cell 78; an uncovered node of positive share remains at every depth. Not excluded: lagged joins of the lower arm with the upper arm or with a cashed sibling, a second absorbed word (whose exceptional cells would be different), anchors other than same-cofactor siblings, a smaller $K$.

## Controls (docs/CONTROLS.md)

`./p controls check --kind identity` on four rows (`identities.txt`: the two merges and the two 13-letter joins): blind or holds on the world-transfer rows (the identities are label-blind; they claim a meeting, not a fate), and 5x+1, Matthews, Ouroboros and planted3 break them, as they should. Rows 9 and 25: no whole ray is claimed; the merges are at equal clocks. The statement 1(b) is a forward descent of each source and transfers by scaling. No density or arrival estimate on $S$ is claimed; the shares in section 2 are exact counts of tree nodes.

## Where we're unsure

- 1(b) uses our decoder of `paperRequests` (18,822 rays, checked against two known entries and against a direct membership test on the 40 least members per cell), not the certificate's program.
- The density-0 remark in section 3 is a reading of Terras and Everett, not a proof for this progression.
- Section 4 exhibits no class.

## Next steps

1. Lean, cheap: `merge_35`, `merge_36` (two affine words of $h+54$ letters with equal output each), and the generic `step_of_cash` (Step on the class from one iterate of the lower arm at or below $B/K$), which states the residual in Lean. Then the cell-78 leaves. Drafts with constants: @mali workspace `work/tower21-split/DRAFTS.md`.
2. Thinking: a search for an absorbed word of $(h+2,3^{h+2}-1)$, $h\le18$, with $19-h$ leading even letters and a climb of at least 16.3 bits after them; or, for cell 78, a lagged join of the lower arm with $x_{42}=3^{38}w-1$, whose sibling is cashed.

Scripts: @mali workspace `work/tower21-split/` (`split.py`, `tri.py`, `merge.py`, `sall.py`, `smem.py`, `gen_drafts.py`).

Connection to Collatz: Step on $S$ (`OneFamilyChainEndToEnd.StepOnS`) [UNPROVED] => `OneFamilyPaperSourceRule.collatz_iff_stepOnS` (landed) => noDivergentOrbit and noNontrivialCycle. This note locates which cells of one explicit family carry members of $S$ (56 and above), shows two cells are merges, and states the residual of the one open cell that matters; it proves no link.
