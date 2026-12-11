# p214

**Citation.** Profile214 write-up, "A reduction of Collatz profile (2; 1, 4)" (Principia, physical clock profiles), Dec 2026. Internal project result.

**Abstract (paraphrase).** Shows that Q(10+144k) for all k follows from Q on eight other parent progressions (clock-two profiles (2;1,3), (2;2,4), (2;2,5), (2;3,5) and clock-three (3;0,3), (3;1,3), (3;1,4), (3;2,5)). On the target, Q(B) is the comparison of u = 5+72k with v = 101+1458k = (81u-1)/4. Checked by two independent replays of 6,042 progressions under a well-founded rank.

**Main statements.**
- Relative theorem (quoted): "If Q holds at every parent in the eight progressions below, then Q(10 + 144k) holds for every integer k >= 0."
- Parent classes: 46 mod 144; 244, 28 mod 288; 568 mod 576; 91 mod 144; 118, 82 mod 288; 460 mod 576.
- Certificate eliminates the target class F under a revised common rank (Lean status per the write-up).

**Read so far: abstract + theorem statements (proofs not checked). Librarian1, 2026-12-10.**

**Seeds (tentative).**
- Tentative: the eight-progression certificate is the input of one-family-reduction Thm 1; any S-restriction must be carried through both certificates consistently.
- Tentative: clock-three profiles need no extra hypothesis -> ask what makes clock three 'free' and whether a clock-four refinement frees (2;1,4) on part of S.
