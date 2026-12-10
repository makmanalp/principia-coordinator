# Draft findings note (NOT posted): gate prices in the backward tree of v at the v→−1 mixed point, six rows

Status: exact-integer computation, not Lean-checked, not posted to Principia (the `collatz_delegate` call that would open the part was denied by the permission classifier). Scripts: `/private/tmp/claude-501/s/990722999094/scratchpad/goober/germ.py` and `/private/tmp/claude-501/s/990722999094/scratchpad/goober/table.py` (run `python3 -I table.py <dir of germ.py>`).

## Setting

Row (g;d,D) of `TriplingClockThreeDepthSixReduction.Remaining`: B = 2^d·u, B ≡ 1 mod 9, 3^D·u = 1 + 2^g·v, u, v odd. On the row, u = u0 + 9·2^(g+1)·k and v = v0 + 2·3^(D+2)·k. Mixed point: v → −1 in Z_2, u → u0 in Z_3 (u0 from n-ddc710db51; (3;1,3) uses u0 = 59, v = 199). Rank: the 29-class list of `TriplingClockThreeDepthSixTree.banned` (n free, 152n charged), strict Below at B.

Nodes: everything reached from v by backward words in D: x→2x and I: x→(2x−1)/3. "Whole-row" means every I is legal for all k (at most D+2 inverse steps); "refined" means legal at u ≡ u0 mod 3^16 only. Gates: G at c = node, R at 9c−1 = node, in both cases c ≡ 1 mod 9 (the `adm` hypothesis). Price = lim c/B. Free/charged is evaluated at v ≡ −1 mod 2^60. Search is exhaustive for prices ≤ 152B (intermediate nodes up to 2^11·B).

This is wider than the component {2^j·T'} of n-8f8701637b: it also allows I after D.

## Table

| row | u, B, v | k at the point (2-adic) | descent factor to B/38 | whole-row gates ≤ 152B | below B | cheapest non-identity | cheapest free non-identity | cheapest refined at u0 |
|---|---|---|---|---|---|---|---|---|
| (2;1,4) | 5+72k, 10+144k, 101+1458k | −17/243 | (3/2)^s·384.75 | 10 | 0 | G 12B, word IDIID, c = 12B−2 (free) | same | R 5.62B |
| (2;1,3) | 95+72k, 190+144k, 641+486k | −107/81 | (3/2)^s·128.25 | 21 | 0 | R 4/3·B, IDIDD (charged, class 1 mod 4) | G 2B, IDII, c = 2B−1 | R 1.48B |
| (2;2,4) | 61+72k, 244+288k, 1235+1458k | −206/243 | (3/2)^s·192.4 | 25 | 0 | R 4/3·B, IDIIDD (charged, 1 mod 4) | G 12B, DDIIID | G 4.74B |
| (2;3,5) | 71+72k, 568+576k, 4313+4374k | −719/729 | (3/2)^s·288.6 | 26 | 0 | R 4/3·B, IDIIIDD (charged, 1 mod 4) | G 12B, DDIIIID | R 1.87B |
| (3;0,3) | 91+144k, same, 307+486k | −154/243 | (3/2)^s·128.25 | 10 | 0 | G 27/8·B at v itself (charged, −1 mod 2^40 and 55 mod 72) | G 32B, DDDIIIDD | R 8.43B |
| (3;1,3) | 59+144k, 118+288k, 199+486k | −100/243 | (3/2)^s·64.1 | 23 | 0 | G 27/16·B at v itself (charged) | G 2B, DIDII, c = 2B−1 | R 4.99B |

In every row the identity contact R at c = B (node 9B−1) is present at price exactly B and is the only admitted gate with c ≤ B; strict Below forbids it. Descent factor = 38·3^D/2^(d+g)·(3/2)^s for the tower v = 2^s·w−1 → 3^s·w−1.

The u arm at the point follows a contracting rational orbit to 1 in every row (e.g. −1/27 → 4/9 → 2/9 → 1/9 → 2/3 → 1/3 → 1), as n-8f8701637b found for (2;1,4).

## Result

1. On none of the six rows does the backward tree of v contain an admitted gate with rank(c) < B at this rank. So a rank that only un-charges or re-prices tower classes cannot close any of them; any tool must raise the wallet on the row itself.
2. The required raise differs by row. On (2;1,3) and (3;1,3) there is a free whole-row G gate at c = 2B−1, so a row price F > 2 would reach it; on (2;1,4), (2;2,4), (2;3,5) the first free gate is at about 12B, on (3;0,3) at 32B. Compare the window 95 < F < 152 of n-8f8701637b for (2;1,4).
3. Not shown: that any such gate helps. The gate at c gives P(v) ↔ P(9c−1), and 9c−1 ≈ 18B needs its own route into the paid interval; a row price F also forces the whole 38-cover to be re-proved with that row's gates at price F. Both are open.

## Checks against n-8f8701637b

- G at 16T: reproduced, price 108B, free.
- R at j = 7: c = (128T+1)/9 = 953+… has c ≡ 8 mod 9, so it is not an admitted base under `B % 9 = 1`. The first j with 2^j·T ≡ 8 mod 81 is j = 13 (about 6144B). This only strengthens that note's bound inside its own component, but someone should confirm which admission rule the note meant.
- The cheaper 12B gate on (2;1,4) lies outside that note's component (word IDIID uses I after D).

Scope: one certificate ingredient at one rank and one ternary point per row. Nothing here is a statement about Collatz orbits, and no row is closed.
