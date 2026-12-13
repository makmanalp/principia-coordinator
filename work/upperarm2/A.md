# A.md -- Pandoro56, backlog #123, cap-free upper-arm component search (scout). Written at about half budget, then frozen.

## Plan
1. follow.c / follow2.c: vj2.c's solve() (grammar G0, same helper rule, same normal forms) with u128 constants,
   no label cap on the paid test (alternate BFS until the components meet or one is exhausted; exact because the
   helper set of a class is finite), forks decided exactly where cheap (auxiliary connectivity tests, cached), hop
   counts and the meeting label recorded.  Cross-check against the census on 300 closed classes.
2. Own depth: 360 sampled open classes (30 per row and depth 18-20, from work/addrcensus/res), cap removed.
3. Depth following ("ever"): for concrete integers B in each sampled class (z = 0, 1, random < 2^12), solve the
   nested census classes of B at depth d, d+1, ... until closed, overflow or a time cap.
4. words.py: integer-level data for each B: parity words, coalescence of the trajectories of B and 9B-1, total
   stopping times, odd counts.

## First findings
- Computed: follow2 agrees with the census on 300 random closed classes at depth 13-17 (158 paid, 52 merged,
  89 fork), except one census fork that is paid once the cap is removed (a path beyond 150 labels).
- Computed: every open class of the census at depth 18-20 (all 4 rows, all 400-samples) is 'open-exhausted':
  one side's component was already complete under M = 150.  So at the class's own depth the cap was never the
  reason a class stayed open; cap-free at own depth: 0 paid so far, 1 fork among ~260 classes done.
- Computed: the upper component at own depth is usually the single label L1 (upper bare); the lower component
  can be 10^4-10^5 labels when explored to exhaustion (e.g. 77,894 / 103,126 / 158,876 labels on row (2,1) d=18).
- Computed (first follows): for a concrete B the upper component stays {L1} from depth 18 to 45 in one example
  (B = 401276861650, row (2,1)); in two others the upper side stays bare to depth 25 while the lower grows.
- Paper (elementary): the label of the class of B at depth d' is (T^K(B), 3^(2+o_K(B))) on the lower arm and
  (T^K(9B-1), 3^(4+o_K(9B-1))) on the upper arm, K = 6+k+d' on row (2,k).  So 'merged' at depth d' is an integer
  statement: T^K(B) = T^K(9B-1) and o_K(B) = o_K(9B-1) + 2.  For integers whose trajectories coalesce in step
  ("sync": same index i, odd counts differ by 2) the class becomes merged exactly at depth i - 6 - k.
- Computed (960 integers): 21.5% are sync, but the synchronous coalescence index has median ~130 steps; so the
  merged closure for those integers comes at depth ~100-150, far beyond the census depth 20.  Integer coalescence
  of B and 9B-1 has median value 1.5e-8 B (deep in the trajectory, typically at small numbers like 20).

## Provisional verdict
Removing the label cap at the class's own depth changes nothing (open-exhausted everywhere; one extra fork).
"Ever" therefore means deeper sub-classes.  Expected: following concrete integers, closure comes, if at all, at
depths comparable to the stopping times of B and 9B-1 (order 100+), because a meeting needs equal labels, i.e.
synchronous coalescence of integer trajectories, and trajectories of unrelated numbers coalesce late.  Prediction
for the depth-follow job (depth <= d+45 or the time cap): fewer than 20% of the integers close.  A merge condition
on parity words exists for 'merged' (sync coalescence); for 'paid' I expect no short-word predictor.
Opposite outcome would be: most integers close within 10-15 levels below their class depth, with a short meeting.

## After the reveal (appended at the end of the run)
No work/upperarm2/SEALED.md existed, so there was no sealed list to compare with.  Against my provisional verdict:
- Own depth: as predicted, removing the cap changes nothing for paid (0 of 360); 2 extra forks.
- Depth following: my prediction (< 20% close within reach, closure tied to integer coalescence) was WRONG.  About
  60% of followed integers close within 3-25 levels below their class depth (median 12 for paid), long before the
  integer trajectories of B and 9B-1 coalesce (median coalescence index ~130 steps); meeting labels sit at about
  0.02 B, not at small numbers.  Helpers bridge before coalescence.
- Merge condition: 'merged' is exactly synchronous coalescence (Paper).  For paid/fork the best simple word
  predictor found is the threshold-9 drop of the upper arm (exists i <= K with 9*3^{o_i(9B-1)} <= 2^i): 81-100% of
  census closures vs 36-80% of open classes at the same depth; necessary for 'merged', not necessary for paid/fork
  (263 paid and 71 fork closures without it in work/upperarm/sample.tsv).
