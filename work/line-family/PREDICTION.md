# PREDICTION (Dingus53), written BEFORE the neighbour-line run and before looking at per-leaf deep-hop counts

Written 2026-12-14 after: extract.py (119 leaves, 778 hops replayed), census.py (aggregate offset counts per third),
domains.py (histogram of hop domain exponents e; 103 of 538 J hops have e <= 28, 166 have e <= 31).
NOT yet computed when this was written: skeleton components, any replay on a neighbouring line, per-leaf counts
of deep hops, the relative-offset census, negative-n control.

Setting: U = T^32(9b-1), T^32(b) = 9U-16, anton's line is U = U0 mod 3^31, the two neighbours
b0 +- 2^32*3^10 (+ 2^32*3^13 n) are U = U0 +- 3^28 mod 3^31. Domain law (paper): a hop with helper word of
o odd steps reaching label 3^j U + c, in a catalogue class of 3-part 3^beta, exists exactly on U mod 3^e,
e = o - j + max(beta, 2).

R1 (transfer, should be exact): on BOTH neighbour lines, for every n, each of the 103 J hops with e <= 28 is
   again a valid priced relation with the same offsets, clock, words and receipt (helper integral, in 2098 mod 2304,
   in its catalogue class, not Raised, under the 2^30 budget, entry/exit forms equal to 3^j U + c).
   Each of the 435 J hops with e >= 29 fails on both neighbours (helper not integral, or out of its class).
   Score: counts of pass/fail in both groups; any deep hop that passes or shallow hop that fails is a miss.
R2 (skeleton, guess): the 103 shallow hops alone do NOT join (0,0) and (2,-16); the table alone therefore closes
   NO residue class of n on either neighbour: predicted leaf list from the table = empty; what transfers is two
   components (I guess 15-40 labels around (2,-16)/(5,-451)/(9,-36602)/(1,-5)/(1,-4) and 10-30 labels around
   (0,0)/(4,-163)/(3,-55)).
R3 (shape of anton's own leaves, guess): fewer than 15% of the 119 leaves contain exactly one hop with e > 31
   (i.e. "skeleton + one bridge" is rare); the median number of hops with e > 31 per leaf is 3 to 5.
R4 (re-realisation, guess): among offset pairs used on >= 2 leaves, at least 70% are carried by ONE helper
   form family (same words, shallow domain); offset pairs re-realised by different words on different balls
   exist but are a minority (< 30%).
R5 (world, should be exact): at negative n (the 3x-1 world on positives) every chain identity still holds as an
   identity of integers, and there are n < 0 on the line where the two arms have different cycle fates
   (so some helper there has Q false): the forest is world-blind.
R6 (for whoever owns an inverse-search engine; I cannot afford the run): each neighbour line closes with leaves
   whose ABSOLUTE exponent (31 + v3(m)) lies in 33..40, mode 35 or 36, 60 to 200 leaves per line, every leaf
   containing a hop whose domain is the leaf itself, and at least half of the hop labels drawn from the 213
   labels of the present table. Unscored here.
