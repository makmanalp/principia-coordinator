# Row314StratifiedFootprints.open_steps_iff_remaining: definitions read from the replay bundle

Source: https://principia-math.com/app/project-restore/collatz-tracker/evidence/row314-6d484db8.zip
(754 modules, final source SHA 6d484db8...; read as text only, nothing executed). The older bundle
row314-b12edeca.zip (Row314JointFootprints) has identical data files; only the comp-five tariff differs.

Notation: B = parent h = 82 + 288 h. T = shortcutStep. Q P B := P B <-> P (9B-1).

## Statement
Remaining L P := for all h,
  ((h%2=0 and Foot B) or (h%8=7 and Keep LowDonors GradedDonors B)) ->
  h%32768 != 20871 -> not Six h -> not Paid W h -> not Checked h ->
  TriplingAgreementBelowWith W P B -> Q P B,     W = weight LowDonors GradedDonors grade L.
open_steps_iff_remaining: for L > 2^77, (NoNontrivialCycle and NoDivergentOrbit) <-> Remaining L ReachesOne.

## Donor sets: all are finite unions of congruences on B
Every gate in the data files is written <<C,S>,clocks,backwards>; the congruence is B = C (mod S), S = 2^a 3^b.
- Foot B          := some gate g of some CompanionBook list has B%S = C%S.
                     Files Row314FootData000..025 (787 lists). 10542 distinct congruences, 344 slopes,
                     smallest slope 82944, largest 92442129447518208 (2-part <= 2^35, 3-part <= 3^22).
- GradedDonors B  := Row314JointOwnOne.Donors B := B%2304=2098 and some ticket gate of an Accepted list hits B.
                     Files Row314JointOwnOneData* (555 lists). 7809 congruences, 279 slopes.
- ExtraCheap B    := some gate of a Known list hits B. Files Row314JointCheapData* (199 lists). 485 congruences.
- Interior.Donors := some receipt gate of a PathData list hits B. Files Row314InteriorBooks* (71 lists). 576 congruences.
- LowDonors B     := ExtraCheap B or Interior.Donors B.
Extraction: regex `⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩` over the `def <name> : List ... :=` lines of those files
(work/footprints/extract.py -> donors.json, lists of [S, C mod S]).

## Keep (Row314JointPrice.Keep with E = LowDonors or GradedDonors)
Base B := Foot B or LowDonors B or GradedDonors B
Keep B := Base B
       or (exists t, B = parent(127+288t)  and Foot (parent(226+512t)))
       or (exists t, B = parent(1007+1728t) and Base (parent(4775+8192t)))
Floor B  := LowDonors B or (the 127-image above) or (exists t, B = parent(1007+1728t) and LowDonors (parent(4775+8192t)))
Middle B := Foot B or (exists t, B = parent(1007+1728t) and Foot (parent(4775+8192t)))

## Price and weight
Raised B := B%2304=1522 or B%4608=370 or B%9216=2674 or B%9437184=6010930   (h%8=5, h%16=1, h%32=9, h%32768=20871)
price B =
  companion five (B%2304=2098, i.e. h%8=7, not Raised):
      not Keep -> 2^632 ; Floor -> 1 ; else Middle -> 2^65 ; else (GradedDonors only) -> 2^94
  Raised                      -> 2^640 * Row314CompSixRank.price B
  companion six (h%16=3)      -> 2^94
  own one (h even): Foot B -> 2^30 ; else 2^(96+32*min(15, grade((h/2) mod 729)))   (grade table, mostly >= 1)
  otherwise                   -> 1
W c = price(c) * c if Live c (Open c and c%288 in {82,244}; row 244 uses multiplier * L^grade instead of price),
      else Row314FootRank.ceiling * ThreeRow303Closed.weight c  (ceiling >= 2^640).
The classes h%16=11 and h%32=25 are not Open, so they are not Live and cost the ceiling, although their price is 1.
Every even h and every h%8=7 is Open (hence Live).

## Exclusions
- h%32768 = 20871.
- Six h: h in 226+512t, 307+2048t, 4775+8192t, 6661+9216t, 3921+20736t, 937+73728t.
- Checked h: Cheap (23 progressions, Row314CheapOne), Splice (176, Row314CheapOneSplice),
  Interior (71 residues, Row314JointInteriorPaid Part0..2), or h = 7+8v with v in one of the
  Row314StratDirect/More cells  v = v0 + m z  provided price(B) >= that cell's minimum fee.
- Paid W h (Row314CommonRank): Merged B (exists t, T^t B = T^t (9B-1)), or SeedContraction.Contracted, or
  exists c > 0, c%9 = 1, W c < W B, Meets B c, Meets (9B-1) (9c-1), or a SmallerPaths cover.
  Meets x y := exists i j, T^i x = T^j y.

## What a contributor must supply (consequence of the tariff)
Caller F1 (h even, Foot B): W B = 2^30 B. An affordable helper c is Live row 314 with
   (a) companion five on Floor, c < 2^30 B, or (b) own one in Foot, c < B.
Caller F2 (h%8=7, Keep B): W B = B, 2^65 B or 2^94 B by tier. Helpers:
   Floor tier:  only a smaller Floor companion-five c < B.
   Middle tier: Floor comp-five c < 2^65 B; own-one Foot c < 2^35 B; Middle comp-five c < B.
   Graded tier: additionally Middle comp-five c < 2^29 B, own-one Foot c < 2^64 B, comp six / graded comp-five c < B.
