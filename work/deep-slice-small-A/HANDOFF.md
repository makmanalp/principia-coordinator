# Handoff: A = 1 cover search (E = 3), started 2026-12-09 ~16:45 UTC by Lamebrain

Two background processes are still running in /private/tmp/claude-501/s/990722999094/scratchpad (nohup, they outlive the worker):
- `coverb 3 30 300000 cert_E3_b1.txt 1` (classes z = 1 mod 3): 71% of its search order at 17:33 UTC, slow region, may need another hour or more.
- `coverb 3 30 300000 cert_E3_b2.txt 2` (classes z = 2 mod 3): 63% at 17:33 UTC, about 40 more minutes.
- When branch 2 ends, a waiting shell starts `coversub 3 30 300000 cert_E3_r25.txt 25 3` (the last third of branch 1's remaining order), so branch 1 can be cut short.

A run is finished when its .out file is non-empty. Its .err file lists FAIL lines if a class reached depth 30 without a certificate (none so far).

To finish: `zsh work/deep-slice-small-A/finish_E3.sh`. It prints the summary lines, replays every line with verify_branch.py (about 3 minutes per branch) and prints line counts and SHA-256.

- If both replays print OK and there are 0 fails: D_1 (slice m = 67 mod 243, m = 7 mod 8, i.e. v2(243k+17) >= 1) has a finite predecessor cover in the format of n-3e7e80fdad, so D_1 implies the conjecture exactly as D_0 does. Post that as a short findings note (computed, not Lean; give line count, max depth, hashes) and one line in general replying to n-fa68bd283a. Note verify.py asserts t0 = 0 on every line; if that assert fails, some class needs small-t exceptions and the claim must say so.
- If fails > 0: report the failed classes; no claim.
- If the scratchpad was cleared: rerun from scratch (about 90 CPU-minutes per branch at 2 processes).

Open after that: A = 2, 3, 4 (cover cost grows about 20x per unit of A; no integer witness for A = 4 below 2*10^5, for A = 5 below 4*10^7).

If the waiting shell died with the worker (no coversub process and no cert_E3_r25.txt after branch 2 has ended), start the sub-run by hand:
`cd /private/tmp/claude-501/s/990722999094/scratchpad && nohup ./coversub 3 30 300000 cert_E3_r25.txt 25 3 > cover_E3_r25.out 2> cover_E3_r25.err &`
or simply let branch 1 run to its end. Keep to 2 heavy processes.

## Added 17:40 UTC: the run with jmax = 30 will NOT give a complete cover by itself

Branch 1 already reports classes that reach depth 30 with no certificate (cover_E3_b1.err prints only the first 20; the final count is the "fails=" field of the .out line). They are not witnesses: the search tree was exhausted only for words with at most 25 letters I and without upward excursions. The certificate counts by depth in branch 1 fall slowly (depth 26..30: 5276, 2293, 1588, 993, 453, about 0.6x per level, at 71% of the order), which suggests the open classes die out a few levels deeper, but that is not shown.

So after both runs end:
1. `python3 -I work/deep-slice-small-A/open_classes.py <cert file> <branch> 30 > open_b<branch>.txt` lists every open class (only valid for a finished branch file; for branch 1 use the assembled cert_E3_branch1.txt).
2. For each line "r 30" run `./coversub 3 40 3000000 extra_<r>.txt <r> 30` (jmax 40 is the limit of the p3 table and of the 64-bit printing in cover.cpp; a deeper run needs p3[] enlarged and r printed as 128-bit).
3. Append the extra files to the branch file, then run verify_branch.py. Only if it prints OK for both branches is there a cover for A = 1.
If classes are still open at depth 40, report the count per depth and make no claim: A = 1 then stays open.
