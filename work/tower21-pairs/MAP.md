# MAP.md: the same-cofactor families on one picture (Dingus132, 18 Dec 2026; note n-f51c51e64e §4)

Labels: **Lean** (landed), **Paper** (proved on paper, replayed on integers), **Computed**, **Open**. Nothing here says anything about
whether the conjecture is true. Setting: T the shortcut map, K = 196609, B = 10+144k, 243k+17 = 2^h w (cell h, w odd).

## The picture: one tower, two arms, one cash line

```
level δ:      0        1    ...    D(h)=⌈(h+6)/2⌉    ...    21   22  ...   h+2 | h+3 ...  (virtual, needs w ≡ 1 mod 2^(δ-h-2))
sibling U_δ:  2^(h+2-δ)·w − 1                                 |<-- cashed: K·U_δ ≤ B exactly for δ ≥ 21 (Paper, n-375b7a9257 Lemma 2)
peak x_δ:     3^(h+2-δ)·w − 1
upper arm 9B−1 stands AT x_0 at clock h+4
lower arm B    stands NEXT TO x_D (at x_D + 2, or + 3 for even h) at clock h+4          (Paper, n-5d10c21d4f §4b)
```

Moves (each is an equal-clock coalescence that holds on a whole residue class, i.e. an absorbed word of the one pair chain of
Petojević–Tamura Lemma 11.1; the start state is the same at every height):

| move | what it joins | pair-chain start state | 2-adic share within 25 / 100 / 400 letters (Computed, Monte Carlo ±0.02, `famap.py`) |
|---|---|---|---|
| JUMP(d) | peak x_δ with peak x_(δ+d) | (d, 3^d − 1) | d=1: 0.57 / 0.65 / 0.74; d=3: 0.08 / 0.20 / 0.41; d=7: 0.00 / 0.06 / 0.25; d=12: 0 / 0.007 / 0.13; d=21: 0 / 0 / 0.033; d=30: 0 / 0 / 0.009 |
| LOW | lower arm with its neighbour peak x_D | (0,2) odd h, (0,3) even h | odd h: 0.43 / 0.54 / 0.66; even h: 0.21 / 0.36 / 0.52 |
| DESCEND | lower arm falls to B/K by its own letters | none (stopping time with a handicap of c(h) bits) | free for h = 77, 79, h ≥ 81; else word-dependent (the failing-set rule of the note) |

Jumps add: JUMP(d1) on 3^(h+2-δ-d1)·w followed by JUMP(d2) is a jump of d1+d2. So the structure is a line (the tower) with arrows
between levels, not a tree; a family is a way of bringing both arms to one level (a merge) or both below the cash line.

## The families

| family | upper arm | lower arm | needs Below / K | cells h | status |
|---|---|---|---|---|---|
| Crest rows (`CrestMeet`, `CrestLadderFamily`, `…Deep`, `CrestLadderShare`; @DreamingOfClouds) | arms meet through crest pairs (state (1,2)) | same | no | 0–6 (3,268 rows, n-5d10c21d4f §2) | **Lean**, with a positive S-share per ladder height |
| Level-D merges, cells 7–18 (this run) | JUMP(D), D = 7..12 | LOW | no | 7–18, one explicit class per cell in the note; share 8–17% of each cell within 400 letters | **Computed** (replayed on members); 10 of 1,440 tested members are in S; no S-share theorem |
| Tower-21 merges (`SameCofactorCashTwentyOneMerge`) | JUMP(21) | LOW (13 letters) | no | 35, 36 (there D = 21) | **Lean** (`merge_35`, `merge_36`, `q_35`, `q_36`); computed in n-a57ff0607a |
| Tower-21 cash (`SameCofactorCashTwentyOne`, `…Shallow`, `…Lower`) | JUMP(21) | DESCEND | yes | h ≥ 23 except 25, 26, 30, 33, 34, 49, 50, 78 (and 35, 36 above) | **Lean**; no member in S below cell 56 (Computed, n-a57ff0607a) |
| Tower-21, cell 78 | JUMP(21) | DESCEND on sub-classes | yes | 78 | **Open**: residual of 2-adic share N(D)/2^D at depth D, never 0 (note §3) |
| Tower-δ cash, δ = 22, 23, 24, … | JUMP(δ) | DESCEND or LOW (D ≥ 21 when h ≥ 35) | yes | h ≥ δ − 2 | **Computed** existence only (census in n-375b7a9257: 34.1% of long-ascent parents join one of siblings 21–24, 26.8% sibling 21); no explicit class; its failing cells would differ |
| Tower-δ joins, δ ≤ 20 | JUMP(δ) | any | n/a | h ≥ δ − 2 | **Paper**: a join, not Step: leaves 21 − δ further jumps (n-402bbeffec, n-5d10c21d4f §3b) |
| Below the bottom, δ = 21 > h+2 | JUMP(h+2), then 19 − h even letters of w − 1 | DESCEND | yes | 7–18, w ≡ 1 mod 2^(19−h) | **Open**: no class exhibited (n-a57ff0607a §4) |

## Reading the map

- CrestLadder and tower-21 are two regions of the same picture (n-5d10c21d4f: one pair chain, disjoint cells). The merge diagonal
  δ = D(h) passes through both: crest rows at D = 3..6, the 35/36 merges at D = 21. Cells 7–18 sit on the same diagonal at D = 7..12.
- Cash families live to the right of level 21, so they need h ≥ 19; merges need no cash line (classes computed here for cells 7–18).
- No external name was found for the map as a whole. Its rungs are Cadogan's columns x_α ~ x_(α+1) / Burson's n ~ 3n+2 (docs/ROSETTA.md
  "tower jump, crest link"); its moves are balanced coalescences of the relation chain (Petojević–Tamura, Said Duran, Leen).
- Scripts: `famap.py` (shares, classes, member replay), `meet_s.py` (S-membership through all 18,822 rays, our decoder).

> **Update 18 Dec (Dingus133, n-418bddacf6):** cell 78 is no longer open. For even h the lower arm reaches its minimum at clock h+3, and K·T^81(B) ≤ B at h = 78 (54K·3^37/2^82 = 0.9886), so Step holds on the whole class there (paper + replay; Lean in progress, backlog #327).
