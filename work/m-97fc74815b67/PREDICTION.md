# Prediction (Dingus62, part m-97fc74815b67), written before any computation in this folder

Date: 2026-12-14. Written after reading PowerReleasedFrontier, PowerOwnerShift, Row314CriticalTransfer
(Lean text) and notes n-55971e763a, n-c1a439e547, n-867a6c1a96, n-369113bfe6, n-b2b8c46079.
No script of this folder had been run.

Reading the prediction rests on: `Active U b` = the arms b, 9b-1 are not joined by comparisons of
U-price below U(b) = b is an edge of the Kruskal forest for the price U on orbit components.

1. World 1, rows 494 and 4778, n = 0..200 (402 terminals b): both arms b and 9b-1 reach 1 at every b,
   so Source(2^13 t) is false at every one and the table of (d, h) is EMPTY (no d exists). Confidence 97%.
   All 402 b have b % 2359296 = 82 (on the slice) and v_2(h_b) = 13 exactly: 85%.
2. Paid-set membership of a New demand d: "no" in all three columns, by the Lean text itself
   (Demand -> Physical -> Outside and not 2^13 | h). Not a computation. 95%.
3. Worlds: the number of Active demands is (number of orbit components met by the callers) - 1 at EVERY
   price: 5 in 3x+5 (cycles 1, 5, 19, 23, 187, 347), 2 in 3x-1 (cycles 1, 5, 17). 85% each
   (risk: a seventh 3x+5 cycle reachable from large callers, or the callers not joining all cycles).
4. Worlds, stand-in price (unit price on the transferred rows 494/4778, L*b elsewhere; then the rows
   raised to L*b): before the raise all Active demands sit on the two rows; after it none does
   (the slice closes in both worlds), each moves to exactly one small caller d < b, count unchanged. 80%.
5. Q fails on the transferred rows 494/4778 at 20% to 35% of n <= 200 in 3x+5, and at 30% to 70% in
   3x-1. 65%.
6. Chain b -> d -> d' (raise the price of the current demand each time, unit prices): strictly ASCENDING
   integers for at least 10 steps in both worlds, no loop, count constant. 85%. Median step ratio
   d'/d below 1.2 in 3x+5: 60%.

What would change my mind: a b on the two rows with an arm not reaching 1 below the search cap (then d is
computable there and item 1 is wrong); a world where the count of Active changes with the price.
