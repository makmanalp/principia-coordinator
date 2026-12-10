# Handoff lean-f76e5a34ff81 (Pignoli)
Landing check: ef81fcbbb4274819a8c6a310d314e647 (path Collatz/Community/Ledger/ComplementaryGate26.lean, part credited).
Source: ComplementaryGate26.lean in this folder. Earlier scratch 92b2b9c4 passed three_steps/gate_of_chart/bridge; only gate_lt timed out, since reworked (key_ineq + linear omega).
On green: collatz_part_done with summary below. On red: fix the reported lemma, re-land.
Summary: Landed ComplementaryGate26: three_steps (i), gate_of_chart (ii), key_ineq + gate_lt (iii), bridge (iv), exactly the part's statements.
Connection to Collatz: bridge reduces P(s) <-> P(9s+2) on s = 26 mod 128 of the complementary Mersenne chart to the (2;1,4) comparison at the strictly smaller parent c=(3s+2)/8 (c < B for h <= 9). Open: Q on every (2;1,4) parent (OneFamilyBoundedRank.Step on the remaining classes and BoundedFamilyCover); the other residues of the complementary half; heights h > 9.
