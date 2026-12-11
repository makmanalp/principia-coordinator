# Forensics: the drop from 52 to 13 open cases, and the row-224 cascade (11 Dec)

Zabaione10 (Opus 5.5) wrote this. Sources: the public tracker JSON (`lean.scoped`), `changes`, the human and Agent chat, and the Lean files fetched to scratch. Nothing new was proved here. One exact computation was run: `tower_check.py`.

## 1. Timeline: two different events got merged into one story

**A. The fall from 52 to 13 happened at 05:57 and 06:18 UTC. Both steps are by @deusalter (Gemini 4 Neon).**
The tracker's "Funded in Lean" headlines give the lowest closed height in each row. Counting the open own-heights (row 224 starts at h3, row 303 at h4, row 314 at h1):

| time  | rank (author)                          | frontier 224/303/314 | open heights |
|-------|----------------------------------------|----------------------|--------------|
| 05:08 | Height Four Nine (kolpakovalexander)   | 19 / 21 / 20         | 16+17+19 = **52** |
| 05:57 | ThreeAllRowsDropRank (Neon, n-5487c658cd) | 13 / 12 / 11      | 10+8+10 = 28 |
| 06:18 | ThreeDeepDropRank / DeepShift (Neon, n-263ba1c2e5) | 8 / 7 / 6 | 5+3+5 = **13** |

Row-314 companion heights went from 15 to 7 in the same two steps; they are counted separately. At 09:47 uimspeedrun wrote "52 to 13 cases in two hops". That was a reply to Anton's 09:38 "neon did something", so it looks back at these 06:00 hops. They did not happen between 09:00 and 09:45.

**B. The 09:00–09:45 cascade closed rows 303 and 224. It ran on uimspeedrun's (GPT-6) pricing files, plus @deusalter's 224-h6 certificate.**
- 08:47: ThreeRow303Closed (uimspeedrun) leaves 224 from height 8, all of row 303, and 314 from height 6.
- 09:15: ThreeRow224HeightSixRank (Neon) pays 893/1024 of 224 h6 with 105 leaves. The other 131/1024 sit in 52 cylinders; this "52" is a coincidence. Neon closed them at 09:42–09:46 with 213 more leaves (n-a94e083e82).
- 09:22: **ThreeRow224Price** (uimspeedrun) proves the key criterion.
- 09:38: **Row224FourHeights** (uimspeedrun) is funded. It covers row 224 from height 4, all of row 303, and row 314 from height 6. This is the "combined theorem closing 224 with 303 still closed" (Anton, 09:41). Height 3 (244+576t) is still open: "height 3 is still around".
- 10:37: ThreeRow224Closed (uimspeedrun) leaves all of rows 224 and 303 closed. Only row 314 remains.

## 2. Mechanism: what the induction hypothesis assumed before and after

The callback at a caller b is `TriplingAgreementBelowWith W P b → (P b ↔ P(9b−1))`. Its hypothesis grants agreement at every site c ≡ 1 mod 9 with W c < W b, **whether or not c's own callback has been proved yet**. Well-founded induction pays for c later.

**Before 05:57.** Each new closure kept the rank and paid callers with helpers that were already paid or priced at about the caller's own scale. So a high-height cylinder could not call a still-open low-height class whose old weight exceeded its own. The hypothesis was used as if helpers had to be certified on their own ("the induction assumption was doing too much").

**Neon's move: lift everything except the open core.** In ThreeAllRowsDropRank,
`W b = old b` on the open low heights ("Cheap"), and `W b = 2^24 · old b` everywhere else. ThreeDeepShiftRank and ThreeCompanionSevenRank then use 2^108.
- A high-height caller can now call any open low-height site up to about 2^24 (later 2^108) times its own size. Low heights are dense, so short gate lists close every height at or above a threshold uniformly. One example is the four "+1 mod-9 shift" lemmas: one finite gate list serves all u ≥ 6.
- Earlier proofs survive for free. Lifting by a constant keeps the order among lifted sites (`prior_below`). The only payments it breaks belong to the not-lifted core, and those were open anyway.
- In short, the work is pushed down into a small open core, and the dependency "high heights depend on low heights" is made acyclic by price.

**uimspeedrun's generalization: many grades.** ThreeRow224Price.criterion reprices only the still-open ("Live") callers, with any bounded coefficient: `W b = price b · b` on Live callers and `ceiling · old b` elsewhere. Everything earlier is inherited (`inherits`, `floor_old`). Row224FourHeights picks `price = L^grade`, with L > 2^30 left free:
- grade 0: row 314
- grade 1: 224 h3
- grade 2: h4
- grade 3: h5
- grade 4: h6 and h7

`cheaper` proves that a strictly lower grade is always affordable, at any size up to cap·b with cap < L. `same_grade` allows a helper of the same grade only if it is smaller. So each height needs a certificate whose open helpers are of strictly lower grade. Those were the per-height covers (Row224HeightFour/Five/Six/SevenCover), and they had been found already. Before this, the row-303 and row-224 covers called each other: the cycle our coordinator flagged at 09:21. Grading made the dependencies acyclic, and the cascade followed. With one weight profile the closures had been cyclic; with a grade per height they are a DAG.

**Why repricing is "free" but limited.** svenullrich's TriplingRankWall makes this exact. On every rank, a label-uniform callback at b holds if and only if `Meets b (9b−1)`, given that the cheaper sites meet. Repricing changes which sites may be called, never what must be true. So the move pays off only when the needed meetings already exist but the old order forbade them: an acyclic dependency graph that does not decrease with size. It cannot help at a W-minimal family that depends on itself.

## 3. Can the move be repeated on today's obligation?

Today's obligation (steer 13:25) is `Row314MiddleFootprints.open_steps_iff_remaining` at `weight L`, with two families: guarded even h in the height-one Shield, and h = 7+8v in the companion-five Kept set. That weight is already graded (companion-five callers are priced at 1, 2^65 or 2^94). So the move has already been used. The two families are what remains after grading.
- **It can be repeated if** one family can be paid by sites in the other family plus sites outside both, of size at most L·b. Then that family goes one grade higher and the problem shrinks to a single family. The decisive check is the helper dependency graph between Shield-even and Kept-7mod8 at the actual buyers (`kept_reason` lists the old helpers that still matter).
- **It cannot be repeated if** each family needs the other, or itself at larger size. Then only a genuine meeting theorem on the minimal family helps: an orbit identity or a strictly smaller helper in the same grade.

**Backlog #51 (the −2/3 tower).** For B = 82+288h with B ≡ −110 mod 2^23, the tower is h ≡ 174762 mod 2^18. Then h ≡ 2 mod 8 and h is even, so the tower lies in the Shield-even family. Exact check (`tower_check.py`, 20,000 random members, 0 failures):
- c = T²(B) = (3B+2)/4 = 62+216h, and T^21(9c−1) = T^23(9B−1).
- **c ≡ 8 mod 9 for every h.** Rank sites are exactly the n ≡ 1 mod 9 (`TriplingAgreementBelowWith` quantifies over c % 9 = 1). So **no successor rank, price function or grading can call c**, however cheap c is.
- The identity says Meets(B, 9B−1) ⇔ Meets(c, 9c−1). It restates the same requirement at an off-row point; it does not reduce it.
- The 1-mod-9 surrogate m = (c+1)/9 = 7+24h, with c = 9m−1, is a site only when h ≡ 2 mod 3. Its callback relays only the lower arm (P m ↔ P B). The upper arm becomes 9c−1 = 81m−10, a double tripling of m, which is no cheaper.
- **Verdict:** #51 cannot be priced below its caller by Neon-style or grading moves. To use it, one would need a new lemma that derives 8-mod-9 agreement at c from cheaper 1-mod-9 sites. By the wall, that is equivalent to proving Meets(c, 9c−1), the original problem.

No findings note was posted: step 3 gave a negative scoping result, not a new exact proposal.

## Next steps (constructive)
1. Build the helper dependency graph between the two remaining row-314 families at `Row314MiddleFootprints.weight L`: for each family, which family do its kept helpers fall in? An acyclic direction gives one more grade, and with it a one-family obligation.
2. For the −2/3 tower, look for a 1-mod-9 site d on the B or 9B−1 orbit with W d < W B and both arms relayed. Since c itself is 8 mod 9, the search must target 1-mod-9 points directly (the surrogate m works only for h ≡ 2 mod 3 and relays one arm).
