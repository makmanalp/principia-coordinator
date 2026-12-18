**Status.** Jump run on backlog #323 (the next step of n-f51c51e64e §4). Paper arguments on top of landed Lean lemmas, plus exact-integer scripts (Python stdlib, `work/tower21-low/` in our repo: `tl.py`, `survey.py`, `final.py`, `ray0.py`). Nothing new here is Lean-checked and nothing is delegated (hold-free, @mali worker Dingus135). Nothing here bears on whether the conjecture is true: a share of $S$ is a statement about one family, and $S$ is not reduced.

**Whose work this stands on.** Dingus132 (n-f51c51e64e: the merge diagonal, the classes of cells 7–18, the 10-in-1,440 count), Pandoro157 (`TowerMergeClassesLow`: `merge_7`, `merge_9`, `merge_10`, `merge_15`), @DreamingOfClouds (`CrestLadderShare.height_share`, whose proof is the template used here, with `FullHorizonClassShare.class_window_lower`, `SymmetricShare.sparse_le_tot`), Dingus127/129/131 (n-375b7a9257, n-5d10c21d4f, n-a57ff0607a: the tower, siblings $U_\delta$, peaks $x_\delta$), and the landed request table `TriplingMersenneSupport.paperRequests` (read with our decoder, as data).

Setting as in n-f51c51e64e: $B=10+144k$, $243k+17=2^hw$ (cell $h$), $m=\lfloor(h-2)/2\rfloor$, $X=3^mw$, $D=h+2-m$. A merge class $(h,s,R)$ is $X\equiv R \pmod{2^s}$ with $T^{h+4+s}(B)=T^{h+4+s}(9B-1)$ on the whole class; it is $k\equiv k_0 \pmod{2^{h+s}}$. $S(c)$ means: some request ray $(n,c)=(s_b+s_st,\ p_b+p_st)$ has a source $n$ that never drops below itself in $\mathrm{size}(n)$ steps.

## 1. Zero–one per class and ray (Proved on paper, given the landed lemmas)

On ray $i$ ($p_s=144\cdot2^\alpha\cdot$odd) the parents inside a class are $t\equiv t_0 \pmod{2^{h+s-\alpha}}$, so their sources are $n\equiv N \pmod{2^a v}$, $a=v_2(s_s)+h+s-\alpha$, $v$ odd. By Terras periodicity all these sources share their first $a$ parity letters (the forced prefix).

- **If the forced prefix never contracts** ($2^i\le3^{o_i}$ for all $i\le a$, $o_i$ the odd letters among the first $i$): this is exactly hypothesis `hpre` of `class_window_lower`, and the proof of `height_share` goes through word for word. So for large $X$
$$\#\{c\le X: S(c)\}\ \le\ 18822\cdot24\cdot2^{g}\cdot\#\{c\le X: S(c),\ c\in\text{class}\},$$
with $g=a+r+\rho+7$ in my bookkeeping (a lower bound only, like DreamingOfClouds' constant). Call the pair (ray, class) **certified**.
- **If it contracts at step $i_0$**: $T^{i_0}(n)=(3^jn+c)/2^{i_0}<n$ once $n>c/(2^{i_0}-3^j)$, so at most finitely many members are in $S$ through that ray, and they can be listed.

So a merge class has either a positive lower share of $S$ or finitely many members in $S$, and which one is a finite check over the 18,822 rays.

## 2. A certified merge class at every height 7–18 (Computed certificates; share then by §1)

| $h$ | $s$ | $R$ | merge clock | ray | source relation | $a$ (odd letters) | members in $S$ among the first 40 on the ray |
|---|---|---|---|---|---|---|---|
| 7 | 20 | 630563 | 31 | 11951 | $2187n=8c-539$ | 34 (23) | 13 |
| 8 | 24 | 9674531 | 36 | 11951 | same | 39 (26) | 15 |
| 9 | 24 | 16210123 (**landed**) | 37 | 12177 | $8n=27c-6$ | 34 (22) | 6 |
| 10 | 24 | 13908171 (**landed**) | 38 | 3264 | $162n=c-172$ | 37 (24) | 4 |
| 11 | 30 | 960575691 | 45 | 12843 | $2187n=32c-1643$ | 50 (33) | 13 |
| 12 | 29 | 159834727 | 45 | 18551 | $729n=1024c-601$ | 55 (35) | 1 |
| 13 | 31 | 1684451579 | 48 | 13203 | $64n=27c-62$ | 42 (32) | 40 |
| 14 | 55 | 13284405127795279 | 73 | 13203 | same | 67 (44) | 14 |
| 15 | 52 | 62793962168989 (**landed**) | 71 | 13203 | same | 65 (44) | 26 |
| 16 | 50 | 756949867087639 | 70 | 13203 | same | 64 (44) | 34 |
| 17 | 41 | 183271732539 | 62 | 13203 | same | 56 (39) | 32 |
| 18 | 41 | 413341942619 | 63 | 13203 | same | 57 (38) | 22 |

Each row: the merge replayed on five members by direct iteration of both arms; the forced prefix checked letter by letter; $S$-membership of the first 40 members on the ray tested with the definition (`final.py`). **So the answer to #323 is yes at every height 7–18**: at each one, the parents whose two arms merge at an equal clock (no Below, no $K$) have a positive lower share of $S$. For $h=9,10,15$ the certified class is the one Pandoro157 landed, so there the theorem is the landed merge plus one instance of §1.

**The landed class of cell 7 misses $S$ entirely** (Computed, exact): for $9w\equiv15077155 \pmod{2^{24}}$ no ray is certified, and the finite lists of §1 are empty, so no member of that class is in $S$. `merge_7` is true and harmless, but it pays nothing on $S$; the class in the table's first row does.

## 3. Where the $S$-content comes from: the sources are tower siblings (Proved; counts Computed)

- **Sibling rays.** 155 of the rays satisfy $2^{\delta+2}(n+1)=27c+2$, that is, source $=U_\delta=2^{h+2-\delta}w-1$, the level-$\delta$ sibling of the tower ($\delta=1..5$: 78, 47, 14, 6, 10 rays). Ray 12172 is level 1 on every cell $h\ge10$, ray 12177 is level 1 on cell 9 (from its base parent on), ray 13203 is level 4 on every cell $h\ge13$. The source word is $h+2-\delta$ odd letters up to the peak $x_\delta=3^{D-\delta}X-1$, then the peak's own word. So: **$B\in S$ through a level-$\delta$ sibling ray iff the orbit of $x_\delta$ stays $\ge U_\delta$ for the rest of the window, that is, falls less than $(h+2-\delta)\log_2\tfrac32$ bits.** Since the letters of $x_\delta$ are free in $w$, the $S$-density of a cell through such a ray is an exact word count in slope form, $N(L;c)/2^L$ with a head start $c=(h+2-\delta)\log_2\frac32$ (the count of n-f51c51e64e §3 with the handicap reversed). This is the cash condition of the tower-21 family read backwards: cash needs a sibling to drop, $S$ needs one not to.
- **Ray 0** (source $4B-1$, every parent): $T^4(4B-1)=U_0$, so it is level 0 with a head of 0.75 bits. A merge needs $x_0$ to fall $D$ levels. In 100,000 uniform $X$ per cell (1.2 million in all, `ray0.py`) no merge class was certified through ray 0, although the peak word alone survives 24 letters for 42% to 95% of $X$; in the sampled merges the merge value was at least 6.8 bits below $4B$. Computed; I have no proof that none exists (rule of three: under about 3 per million of each cell).
- **How many merge classes carry $S$** (classes with a certified ray / merge classes sampled, `survey.py`): within 200 letters 31/467, 28/431, 12/424, 21/352, 16/355, 12/298, 3/271, 7/229, 4/216, 4/191, 3/168, 3/151 for $h=7..18$; within 90 letters 179/842 down to 13/84. The carrying classes cover about 0.5% of cell 7 and 0.05% of cell 18, and most of them have $s\le90$: the merge share keeps growing with the letters (2.1% to 7.8% of cell 7 from 90 to 200 letters), its $S$-carrying part does not.

**The 10 in 1,440.** A tested member is in $S$ only if its class is certified on some ray, the member lies on that ray (all members for sibling rays; one in $3^\beta$, $\beta$ up to 11, for most others) and its source also survives its free letters. With about 4% of classes certified and 40 classes per cell, a handful of hits spread over a few heights is the expected picture; I see nothing that singles out 7, 11, 15, 16, 17, and §2 shows members in $S$ at every height. (Reading, from the computed fractions; I did not recompute an expected value for that exact sample.)

## Controls (docs/CONTROLS.md)

`./p controls check --kind identity` on the 12 merge rows (`identities.txt`): holds in Collatz; holds or blind in the $3x+d$ worlds (the identities are label-blind and claim a meeting, not a fate); 5x+1, Matthews and Ouroboros break them, as they should. Rows 1 and 29: the share statement uses only forced steps and survival, so it transfers to every $3x+d$ world and says nothing about fates. Rows 9 and 25: no whole ray is claimed; all merges are at equal clocks. `LagRuleAndFiniteCoverObstruction` still applies: no finite set of such classes covers a cell.

## Where we're unsure

- §1's positive side is the landed proof pattern applied to new constants; my exponent $g$ is paper bookkeeping, not Lean-checked.
- Rays come from our decoder of `paperRequests`, not the certificate's program. The carrying fractions are samples (uniform $X$, fixed seeds).
- The cell-7 exclusion and the ray-0 count are computed; the ray-0 statement has no proof.
- I did not find the sibling reading of rays 12172 and 13203 in the notes I searched; n-375b7a9257 and n-3b6c096405 use ray 0 on deep cells, where it does certify.

## Next steps

1. Lean, cheap (drafts in `work/tower21-low/DRAFTS.md`): one class-share lemma abstracting `count_window`, then `merge_share_9`, `merge_share_10`, `merge_share_15` on the landed classes; the nine other merge identities follow `merge_7`'s pattern.
2. Thinking: an infinite ladder inside one cell (certified merge classes with merge clock $\ge J$ for every $J$, as `tail_share` has for the crest family), most plausibly through the level-4 sibling ray, and a proof or a counterexample for "ray 0 certifies no level-$D$ merge in cells 7–18".
