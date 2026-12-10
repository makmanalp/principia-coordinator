# Three-route residual: status map at the original Three wallet

Scout: WORKER Cremino, 2026-12-10 ~02:00 UTC, from the landed files (file list sorted by updated_at).
"Closed" = a landed theorem gives `Q(B) := P B <-> P (9B-1)` from
`TriplingAgreementBelowWith rank P B` (original `TriplingNineStackedThree.rank`), or outright.

## The 73 families (ThreeGlobalResidual.ResidualQ)

Height = 2-adic valuation of the row's residual coordinate; cofactor `n` odd.
* row 224, `B = 244+288k`, `56+72k = 2^j n`: j = 3..27 (25 families; j = 3 + v2(7+9k))
* row 303, `B = 91+144i`, `272+432i = 2^a n`: a = 4..26 (23 families; a = 4 + v2(17+27i))
* row 314, `B = 82+288h`, `46+162h = 2^a n`: a = 1..25 (25 families; a = 1 + v2(23+81h))

The high-tail files (ThreeOriginalPrices 224 j>=61 / 303 a>=74 / 314 a>=73, ThreeCentre1387 j>=49,
ThreeCentre303 a>=56, ThreeCentre314 a>=57, ThreeChain303 even a>=50 / odd a>=53,
ThreeMeetingChain 314 a>=51) all sit ABOVE the residual range and close none of the 73 directly.

| family | status | file.theorem | notes |
|---|---|---|---|
| 224 j=27 | closed, all n | ThreeRow224Height27.q224_height27 | covers every j>=27 (two row-303 parents at the same index) |
| 224 j=26 | closed, all n | ThreeRow224Height26.q224_height26 | wlow dyadic tree: 5 classes, 19 parents |
| 224 j=25 | closed, all n | ThreeRow224Height25.q224_height25 (+p1..p5) | 67 classes, 238 parents |
| 224 j=24 | closed, all n | ThreeRow224Height24.q224_height24 | 3 classes, 11 parents |
| 224 j=23 | closed, all n | ThreeRow224Height23.q224_height23 (+p1) | 12 classes, 71 parents |
| 224 j=22 | closed, all n | ThreeRow224Height22.q224_height22 (+p1,p2) | 27 classes, 123 parents |
| 224 j=21 | open (sub-class 4/81 closed) | ThreeShallowRays.q224_shallow_depth_two/three | no Height21 file landed |
| 224 j=20 | IN PROGRESS (sub-class 4/81 closed) | ThreeRow224Height20p1..p6 landed (header: "part k of 14"); aggregate `ThreeRow224Height20.q224_height20` NOT landed | someone is landing it; do not duplicate |
| 224 j=7..19 | open, sub-class 4/81 closed | ThreeShallowRays.q224_shallow_depth_two (k%27=25), q224_shallow_depth_three (k%81=66) | rays meet every height j>=3; src224 needs j>=20, so no source normal form below 20 |
| 224 j=6 | open, sub-class 4/81 closed | ThreeShallowRays (as above) | j=6 <=> k%16=9. ThreeShallowMergeResidual (Merge subset) and ThreeHeightSixPositiveResidual (whole k%16=9, replaced by `A P (min h 32) w` clauses) are PRICE-FREE reformulations, not original-wallet closures |
| 224 j=3..5 | open, sub-class 4/81 closed | ThreeShallowRays (as above) | |
| 303 a=4 | open | - | TriplingClockThree303HeightFourUpper / ...H4FiniteUpperTable: partial work on the slice B=1531+2304j (i%16=10), no Q closure. Depth e=2 of paired_correspondence relates a 303 a=4 sub-class to the 224 shallow ray, but the price runs 224 <- 303, so it does not close 303 |
| 303 a=6 | open | - | same remark at depth e=3 |
| 303 a odd 5..25 (11 families) | sub-class 1/16 closed OUTRIGHT (price-free) | TriplingOrdinaryOddDepth303.physical_q | 3C-1 = 2^(2e+1) n, e>=2, class 3^(e+2) n = 13 mod 32 (one of 16 odd classes); unconditional label identity, no Below needed |
| 303 a even 8..26 (10 families) | sub-class 1/16 CLOSED at original wallet (ThreeVariableDepth303Below.q303_depth_original, ours, check 2160c6f9) | TriplingThreeVariableDepth303.paired_correspondence_div (the `4 <= e ->` clause) | C=(1+4^e n)/3, a=2e, class 3^e n = 19 mod 32. Gives B<C and Q B -> Q C with B=1+3^e n a row-224 parent; both bottom so rank=value (ThreeOriginalPrices.rank_bottom). A ~10-line consumer applying Below at C would make it a closure; none landed. (Docstring of Depth303 swaps the row labels; ShallowRays and the %288/%144 facts confirm B is row 224, C row 303.) |
| 314 a=2 | open; thin sub-class closed | ThreeCompanion314Transfer.q314_companion_original | only parents whose companion 3b-2 has height j>=64 (56+216h = 2^j n). ThreeAlignedResidueRank.aligned_q314_residue (j>=61) is at residueRank, NOT the original wallet |
| 314 a=1, 3..25 (24 families) | open | - | ThreeAlignedDefect gives label statements only (aligned_lower: P b <-> P c for h%4=3; defect = one adjacent grade); companion c > b so it is not a purchase at the original rank |

Count: fully closed for all cofactors: 6 of 73 (224 j=22..27). j=20 in progress (6/14 pieces).
Partial sub-class only: 224 j=3..21 (19 families, 4/81 each), 303 a=5..26 (21 families, 1/16 each;
the 10 even ones need a wrapper), 314 a=2 (thin). No coverage at all: 303 a=4,6; 314 a=1,3..25 (26 families).

## Open families, smallest first (by height within row; "open" = not closed for all cofactors)

1. 314 a=1, then a=2 (thin slice closed), 3, 4, ..., 25 (24 with no coverage)
2. 224 j=3, 4, 5, 6 (price-free reformulation only), 7, ..., 19, 21 (each with the 4/81 ray sub-class closed); j=20 in progress
3. 303 a=4, 6 (no coverage); a=5, 7, 8, ..., 26 (1/16 sub-class each)

## Gaps ABOVE the residual at the original wallet (not in ResidualQ, but still unpaid at rank)

ThreeGlobalResidual is price-free: its high-height closure uses gates D G n that are not shown to be
below the source. At the original rank the landed high tails leave:
* row 224: nothing (Height27 covers j>=27);
* row 303: a = 27..49 and a = 51 (Chain303: even a>=50, odd a>=53; Centre303 a>=56);
* row 314: a = 26..50 (MeetingChain a>=51; Centre314 a>=57).

## Where the wlow dyadic-tree method (ThreeRow224Height22..26) looks applicable

Method: a source normal form `Q(B) <-> (X_lo(n) <-> X_hi(n))`, `X_G(n) = P(1+2^G n)`, then per dyadic
cofactor class `n = r + M m` a chain of bottom parents `alpha + 2^a 3^b m < B` joining the two arms.
* 224 j=21: direct (src224 needs j>=20). j=20 is the in-progress instance. Tree size grew as j fell
  (j=24: 3 classes; j=22: 27; j=20: 14 Lean pieces), so j=21 should be of the j=20/22 size.
* 224 j<=19: src224 is not available (hypothesis j>=20); needs a new source form first.
* rows 303 and 314: src303 (any a>=1, gap 2: X_(a-1)<->X_(a+1)) and src314 (any a, gap 4: X_a<->X_(a+4))
  exist at every height, so the method applies formally. Rough slope comparison (not computed): source
  sizes are ~4*2^j n (224), ~2^a n/3 (303), ~2^(a+4) n/9 (314), so 303 a~24..26 and 314 a~21..25 sit in
  the same price band as 224 j=20..22 where wlow's trees exist; 303 also has the smaller grade gap (2).
  Lower heights get progressively less room under B.
* The above-residual bands (303 a=27..49, 51; 314 a=26..50) have more price room than any residual family
  and are the natural first targets for the same method if original-wallet completeness of the high
  range is wanted.
