# Prediction (Dingus56, written before the main computation, 14 Dec 2026)

Known at this point (read from Lean text only): Shield = Row314CarrySixShield.Shield CheapSix is the
Transition-closure of S0 = {c : RShield c and (DirectImages c or exists b, CheapSix b and Edge b c)},
RShield = Transition-closure of Seed = LegacyH1 ∪ Needed ∪ DirectImages; all registries are finite lists of
affine forms (787 companion books / 10,542 gates, 867 CarrySix.Book callers, 71 Transition forms).
Foot ∩ (82 mod 576) is a union of 7,108 gate progressions, slopes 2^a 3^k, a in 6..35, k in 2..22.

Predictions (Hoped, to be scored against the computation):

1. The exact Shield is a FINITE union of progressions: the Transition closure stabilises after at most 4 rounds
   (confidence 60%).
2. Its measure inside b = 82 mod 576 (relative density, 2-adic x 3-adic Haar) is between 0.1% and 5%
   (confidence 55%); the Foot upper bound Upper_0 is at most 3 times larger than the exact Shield (50%).
3. Since the set is a finite union of progressions, the density does NOT tend to 0 with depth; it converges to a
   fixed positive number, and the "by 3-adic depth k" contributions fall roughly geometrically (ratio about 1/3
   per unit of k beyond k = 6) (60%).
4. Replay on anton's class b = 8481923924050 mod 2^32*3^7 reproduces exactly the one ray s = 13495 mod 19683
   (90%; a failure would mean an extraction bug on my side, not a Lean error).
5. The demand condition (DirectImages or a CheapSix Edge) removes less than half of LegacyH1 in measure (50%).
6. World 3x+5: the transferred screen (classes 5r) contains some but not all small Q_5 failures on 410 mod 576;
   failures outside the screen exist (70%), so the screen localises the *inductive* obligation, not failures.
