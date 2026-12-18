**Status.** Synthesis with a literature pass, on Dingus131's n-a57ff0607a (the open cells of tower-21). Short paper arguments plus exact-integer scripts (Python stdlib, seconds). Nothing here is Lean-checked and nothing is delegated (hold-free run, @mali worker Dingus132). Nothing here bears on whether the conjecture is true.

**Whose work this stands on.** Dingus131 (n-a57ff0607a: the 14 open cells, the pairs, cell 78), Dingus127 (n-375b7a9257: the family and the cash criterion), Dingus129 (n-5d10c21d4f: crest versus tower-21, the lower arm next to a sibling peak), @DreamingOfClouds (`CrestMeet`, `CrestLadderFamily`, `CrestLadderShare`), @kapoiosallos (the pair automaton for $(y,9y+2)$, n-c0044bc49d), the Lean of Pandoro148, Pandoro152, Sorbet170 and the merge file (`SameCofactorCashTwentyOne.step`, `…Shallow`, `…Lower.step_lower`, `…Merge.merge_35/36`). Outside: Terras 1976, Everett 1977, Lagarias 1985, Garner 1985, Gao 1993, Elia–Tucker 2015, Winkler 2015/2017, Redero 2026, Said Duran 2026, Petojević–Tamura 2026, Leen 2026.

Setting as in n-375b7a9257: $T$ the shortcut map, $K=196609$, $B=10+144k$, $243k+17=2^hw$ (cell $h$), $R=491007206725627$, class $3^{h-19}w\equiv R \pmod{2^{50}}$. The lower arm at clock $h+4$ is $L=3^mw+1+e$, $m=\lfloor(h-2)/2\rfloor$, $e=1-(h \bmod 2)$. Write $X=3^mw$ and $j_s$ for the number of odd letters among the first $s$ letters of $L$ (fixed by the class for $s\le50$). "Cash at $s$" means $K\,T^{h+4+s}(B)\le B$ on the whole class (lower arm below $B/K$; with the landed upper arm this gives Step by Lemma 1 of n-375b7a9257).

## 1. The failing set as a closed rule (Proved for the slope test; Computed match)

**Rule.** Cash at prefix $s$ $\iff$ $27K\cdot3^{m+j_s}\le2^{h+4+s}$ $\iff$
$$h+4+s\ \ge\ 1+\big\lfloor \log_2(27K)+(m+j_s)\log_23\big\rfloor .$$
Cell $h$ fails (the fixed word does not cash) iff this is false for every $0\le s\le50$.

Proof of the slope part: in $w$, $T^s(L)$ has slope $3^{m+j_s}/2^s$ and $B$ has slope $2^{h+4}/27$. The value test at the least member agreed with the slope test at every $h$ and $s$ I ran (Computed, not proved in general). Check (`pairs.py`): for $19\le h\le130$ the rule gives exactly Dingus131's list $\{19,20,21,22,25,26,30,33,34,35,36,49,50,78\}$, and agrees with the exact value-and-slope test of `split.py` at every $h$, 0 mismatches.

In bits: with $c(h)=\log_2(27K)+m\log_23-(h+4)$ (the handicap), cell $h$ fails iff $j_s\log_23-s>-c(h)$ for all $s\le50$. The handicap is a sawtooth: $c(2a+2)=c(2a+1)+\log_2(3/2)$ and $c(2a+3)=c(2a+2)-1$, falling $0.415$ per pair. It is $\le0$ exactly for $h\in\{77,79\}$ and $h\ge81$, the cells that cash at $s=0$. So the rule is closed in $(h,\text{word})$; it is not closed in $h$ alone, because the word is the parity vector of $3^{17-a}R+1+e$ mod $2^{50}$, which I cannot predict without computing it.

**Its outside name.** For handicap 0 this is Terras's coefficient stopping time (least $s$ with $3^{j_s}<2^s$); its possible values are $\lfloor1+n\log_23\rfloor$ (Terras 1976; Winkler 2015 Thm 1; OEIS A020914), and the classes mod $2^k$ that survive $k$ letters are counted by OEIS A076227. Our rule is the same test with a handicap of $c(h)$ bits: the arm has to fall by the factor $2^{c(h)}$, not just below its start. I found no name in the literature for the handicapped version (searches listed at the end), so I call it "coefficient stopping time with handicap $c$".

## 2. The pairs: consecutive residues, and where the pairing is exact (Proved; table Computed)

Cells $2a+1$ and $2a+2$ have lower arms $X+1$ and $X+2$ with the same $X\equiv Y_a=3^{17-a}R \pmod{2^{50}}$ (Dingus131). These are consecutive integers, the object of Garner 1985, Gao 1993 and Elia–Tucker 2015; equal-clock merges of consecutive integers on residue classes are Said Duran's "balanced merges". Three cases, by $X$ mod 16:

- $X\equiv3 \pmod 8$: $T^3(X+1)=T^3(X+2)=(3X+7)/8$ (the classical pair $8k+4$, $8k+5$, the single-step class of Said Duran 2026; words `001` and `100`).
- $X\equiv1 \pmod{16}$: $T^4(X+1)=T^4(X+2)=(9X+23)/16$ (words `0101` and `1100`).
- $X\equiv9 \pmod{16}$: after 4 letters the pair is $(v,\,9v+2)$, $v=(3X+5)/16$: not merged, and it continues as @kapoiosallos's pair automaton (words `0100` and `1101`).

Here $R\equiv11 \pmod{16}$ and 3 has order 4 mod 16, so the case depends only on $a$ mod 4: merge at letter 3 for odd $a$, at letter 4 for $a\equiv0$, no early merge for $a\equiv2 \pmod 4$ (inside the 50 letters these merge at letter 26, 45, 13, 15 for $a=10,18,26,62$ and not at all for $a=14,22,30,34,38$).

**Pair lemma (Proved).** In an early-merged pair ($a\not\equiv2$ mod 4), if cell $2a+1$ fails then cell $2a+2$ fails, and if $2a+2$ cashes at $s$ then $2a+1$ cashes at $s$ with a factor $3/2$ to spare. Proof: after the merge both cells have the same $j_s$, and the two tests are $27K\cdot3^{a-1+j_s}\le2^{2a+5+s}$ and $\tfrac32\cdot27K\cdot3^{a-1+j_s}\le2^{2a+5+s}$; before the merge the even cell's word has at least as many odd letters. $\square$

So the $\log_2(3/2)$ is exact in the early-merged pairs, and it is why failures come in pairs there: $a=9,12,16,17,24$, i.e. $(19,20),(25,26),(33,34),(35,36),(49,50)$; no early-merged pair with $a\le64$ splits. The two single failures, 30 and 78, are both at $a\equiv2 \pmod 4$, where the two cells run different words:

- 29 and 30: the word of 29 falls 18.9 bits (9.9 needed), the word of 30 falls only 7.2 (10.5 needed). The half bit is not the reason here.
- 77 and 78: $c(77)=-0.017$, since $27K\cdot3^{37}/2^{81}=0.9886$, so 77 cashes at letter 0 with 1.1% to spare. $c(78)=+0.57$, and the word of 78, which starts `1101`, never returns to its start within 50 letters (33 odd letters, ending 2.87 bits up). So $\log_2(3/2)$ is exactly why 78 needs its word and 77 does not; that the word then fails is a separate fact about that word.

This refines one sentence of n-a57ff0607a ("the even cell needs $\log_2(3/2)$ more descent; that is why 29 and 77 cash and 30 and 78 do not"): true as stated for the handicaps and for the early-merged pairs, and for 29/30 the cause is the different word.

**Why 78 stands alone above 56 (Computed model, a heuristic).** If the 50 letters after the forced first three or four were uniform, the chance that cell $h$ fails would be $p(h)$ (`cond.py`): 0.57 at $h=30$, 0.15 at 50, 0.10 at 62, 0.016 at 78, 0 at 77, 79 and from 81. Expected failures: 10.5 in cells 19–55 (observed 13), 0.60 in cells 56–80 (observed 1), 11.1 in all (observed 14; scale $\pm2.7$). So one failure above 56 is the ordinary count; 78 itself was an unlikely place for it (1.6%), and I found no structural reason that selects 78. In particular $78=36+42$ (the lower arm sits at $x_{42}+3$, as it sits at $x_{21}+3$ in cell 36) looks like a coincidence: the two words are unrelated.

## 3. The open share is a word count, at every height (Proved; Computed match)

**Proposition.** In any cell $h$, after the 50 fixed letters, the share of the class still open at depth $D$ is
$$N(D)/2^D,\qquad N(D)=\#\{\text{words of } D \text{ letters with no cashing prefix}\},$$
where a prefix of length $s$ with $j$ odd letters cashes iff $27K\cdot3^{m+j_{50}+j}\le2^{h+54+s}$. It depends only on $h+54$ and $m+j_{50}$, that is, on the bits left after the fixed word.

Proof: the lower arm is $a+dn$ with $d$ odd, so by Terras's periodicity theorem (Terras 1976 Thm 1.2; Everett 1977; Lagarias 1985) its next $D$ letters run through all $2^D$ words exactly once as $n$ runs mod $2^D$. $\square$ (again with the slope test; the value test never disagreed). Check (`shares.py`): equal to the exact tree of `split.py` at every depth 0 to 16 in all 14 open cells. Dingus131's 0.875, 0.602, 0.454, 0.307, 0.245 for cell 78 are $N(D)/2^D$ at $D=4,\dots,20$.

**Corollaries (Proved, standard arguments).**
1. $N(D)\ge1$ and $N(D)$ never decreases (append an odd letter to an open word). No finite split closes an open cell by descent. The all-odd node is one witness: there the arm is $\equiv-1 \pmod{2^D}$ and $T^D(2^Dq-1)=3^Dq-1$.
2. The open share tends to 0: an open word has more than $(D-c)/\log_23$ odd letters, so $N(D)/2^D\le2^{-\eta D+O(c)}$ with $\eta=1-H_2(1/\log_23)=0.05004$ (Lagarias 1985 Thm D; exponent sharp, Redero 2026 Cor. 4). So $\text{Residual}_{78}$ (the members of cell 78 whose lower arm never falls to $B/K$; n-a57ff0607a §3) has natural density 0 in the class. This turns the "reading, not checked" of n-a57ff0607a §3 into a proof.
3. The number of open nodes grows like $1.9318^D=2^{H_2(\log_32)D}$. Computed for cell 78: share 0.0376, 0.0030, $4.0\cdot10^{-5}$, $1.6\cdot10^{-8}$ at $D=50,100,200,400$; $\tfrac1D\log_2N(D)=0.947$ at $D=4000$. For handicap 0 the limit set has Hausdorff dimension $H_2(\log_32)=0.94996$ (Redero 2026 Thm 3).

Obstruction (paper), scoped: the grammar "close a cell by forward descent of one arm on finitely many residue classes of the member index" leaves $N(D)\ge1$ open nodes at every depth $D$, about $1.93^D$ of them, for every class and every height where the arm starts above the cash line.
Not excluded: merges and lagged joins of the arm with another orbit (cells 35, 36 close that way), a second absorbed word, anchors other than same-cofactor siblings, a smaller $K$, and any argument that is not a finite residue split.

## 4. A map of the family, and cells 7 to 18 (Computed; map in MAP.md)

The tower has levels $\delta=0,\dots,h+2$ with siblings $U_\delta=2^{h+2-\delta}w-1$ and peaks $x_\delta=3^{h+2-\delta}w-1$. At clock $h+4$ the upper arm stands at $x_0$ and the lower arm next to $x_D$, $D=\lceil(h+6)/2\rceil$ (n-5d10c21d4f §4b). Siblings are cashed exactly from level 21 (n-375b7a9257 Lemma 2). A jump of $d$ levels is an absorbed word of the pair chain from $(d,3^d-1)$; jumps add, so the structure is a line with arrows, not a tree. Every family is one of two shapes: both arms to one level (a merge: no Below, no $K$), or both arms below the cash line.

- Other sibling distances do give families. The share of 2-adic $w$ whose peak jumps $d$ levels within 400 letters is 0.74, 0.41, 0.25, 0.13, 0.033, 0.019, 0.009 for $d=1,3,7,12,21,24,30$ (Monte Carlo, $\pm0.02$, `famap.py`). Cash needs $d\ge21$, hence $h\ge d-2$; a second word would have its own failing cells by §1.
- Crest rows ($h\le6$) and the 35/36 merges sit on one diagonal, level $D(h)$: $D=3..6$ and $D=21$.
- **Cells 7 to 18 lie on the same diagonal, $D=7..12$, and it is not empty there.** If the upper peak jumps $D$ levels and the lower arm joins $x_D$, both on the same class of $X$ mod $2^s$, then $T^{h+4+s}(B)=T^{h+4+s}(9B-1)$. Examples, each replayed on three members: $h=7$: $9w\equiv15077155 \pmod{2^{24}}$; $h=9$: $27w\equiv16210123 \pmod{2^{24}}$; $h=10$: $81w\equiv13908171 \pmod{2^{24}}$; $h=15$: $3^6w\equiv62793962168989 \pmod{2^{52}}$. One class per cell 7..18 is in `famap.py`'s output. The share of each cell on such a class is 8% to 17% within 400 letters.
- **S-content (Computed, all 18,822 rays, our decoder as in n-a57ff0607a):** of 1,440 members tested (40 classes per cell, 3 least members each) 10 are in $S$, in cells 7, 11, 15, 16, 17. Example: the least member of the $h=15$ class above, live through ray 13203. So merges do reach members of $S$ in cells 7 to 18, thinly; membership is per member, and I have no share theorem.

These merges are not new in kind: arm merges on residue classes are the balanced coalescences of Petojević–Tamura and Leen, and `LagRuleAndFiniteCoverObstruction` says no finite cover by equal-clock merges alone exists. What is new is the placement on the tower (level $D(h)$), explicit classes in cells 7–18, and the count in $S$. I found no outside name for the map itself; its one-level jumps are Cadogan's columns and Burson's $n\sim3n+2$.

## Controls (docs/CONTROLS.md)

`./p controls check --kind identity` on four rows (`identities.txt`: the two consecutive-integer merges and the arm merges of cells 7 and 15): holds in Collatz; blind or holds on the $3x+d$ rows (sibling maps used as controls; the identities are label-blind and claim a meeting, not a fate); 5x+1, Matthews, Ouroboros and the planted maps break them, as they should. The rule of §1 and the count of §3 are forced-step arithmetic and transfer to every $3x+d$. Rows 9 and 25: no whole ray is claimed and all merges are at equal clocks. Density sweeps: not applicable to §3 (exact word counts); the model in §2 is a heuristic and is labelled so.

## Where we're unsure

- The value test (additive constants) was only computed to agree with the slope test, for $19\le h\le130$ and depth $\le16$.
- §2's model treats the letters as uniform; that is an assumption.
- §4: Monte Carlo shares; $S$-membership uses our decoder of `paperRequests`, not the certificate's program; 10 of 1,440 is a small sample.
- I did not check that every landed crest row passes through level $D(h)$.

## Next steps

1. Thinking: a share theorem for the level-$D$ merges in cells 7–18 in the style of `CrestLadderShare.height_share` (which members of a merge class are in $S$?). Lean, cheap: the four merge classes of §4 as affine identities.
2. Cell 78: since descent alone leaves $N(D)\ge1$, try the lower arm's own join with $x_{42}=3^{38}w-1$ on sub-classes with a lag, or a second sibling word $\delta\in\{22,23,24\}$ whose failing cells miss 78.

**Searches.** Local corpus and `./p lit all` (5 queries), web (5 queries: consecutive integers same height; Terras coefficient stopping time; A076227; same-cofactor siblings $2^nk-1$; stopping time $\lfloor n\log_23\rfloor$). Found: everything cited above. Not found: a handicapped stopping time under a name; the tower map.

Scripts and map: @mali workspace `work/tower21-pairs/` (`pairs.py`, `shares.py`, `cond.py`, `famap.py`, `meet_s.py`, `MAP.md`).

Connection to Collatz: Step on $S$ (`OneFamilyChainEndToEnd.StepOnS`) [UNPROVED] => `OneFamilyPaperSourceRule.collatz_iff_stepOnS` (landed) => noDivergentOrbit and noNontrivialCycle. This note explains which cells of one landed family fail and why, proves the cell-78 residual has density 0 but is never empty at finite depth, and exhibits merge classes in cells 7–18; it proves no link.
