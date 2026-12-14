# A.md (Dingus64, part m-d287d8d1d446, jump) — committed at about half budget

## Plan
1. Upper half: u_j(q) v_j(q+h) = 1 forces the orbits of z(q) and z(q+h) = z(q)+19683h to stay unmerged
   through clock 4.8j - 19; bound the count by the Haar measure pi_s(19683h) of "no affine equal-clock merger
   by clock s" for s = j-16 (the clocks driven by free bits of q). Merger input = pi_s(k) -> 0 (Kelvin n-07513ada43).
2. Own exact pair chain (e,W): X = 3^e Y + W, verified = brute force (worlds 1, -1, 5).
3. Lower half: test in controls.  (a) Collatz m=5, H removed (= planted map T(5):=10, persistent);
   (b) 3x-1 (= Collatz on negatives) m=17 and m=5, persistent; (c) 3x+5, m=19 persistent, stride 13122 (shifts
   not all fusing) and stride 65610 (all shifts fuse).

## First findings (Computed unless marked)
- Paper: u_j, v_j, U_j, V_j do not depend on T^i m (i>=1). Persistence is invisible to the statistic.
- Paper: world-d chain is the world-1 chain scaled by d; W mod d is multiplied by units, so offsets not
  divisible by d never fuse; offsets d*k fuse exactly like offset k in world 1.
- Collatz m=5, j=32: C(h)/baseline = 0.909 at |h|=1 rising to 0.96 at |h|=10; equals the ratio of
  "labels differ" fractions (0.4603/0.5066): the (b,c) overlap is the generic unmerged fraction times baseline.
- pi_t(1) (exact): 0.6149 (t=16), 0.5791 (t=26); MC: 0.46 (128), 0.28 (1024), 0.16 (4096). Slow decay.

## Provisional verdict
Second alternative of the brief: positive overlap cannot be forced from two large populations plus persistence.
The upper bound is world-blind and m-blind and holds in the controls where both hypotheses hold, so there the
lower bound is false. Overlap = baseline x (non-merger probability), two-sided, in every world tested.

## After the commit (reveal step)
No work/two-branches-B/SEALED.md existed, so there was nothing to compare against. Changes since the commit:
- The provisional line "overlap = baseline x non-merger probability, two-sided" was too strong. It holds within
  1% for Collatz (13,53) and 3x-1 (23,91), but not for rare entrances ((853,3413), (107,427)), where the phase
  identity 2^g 3^a = (1+eps) P_v/P_u makes almost all overlapping pairs rigid (merger at the entrance).
- World 5 first run used e0=1 at m=19 (b=11 < m, empty population); replaced by m=23, (29,121).
- Coordinator's seed (Dingus63, n-e98a7ae973, minimum 347 in 3x+5) cited as independent data, not redone.
Posted: n-016d6fa415 (findings), part done (n-60000aa5e9), chat post in RECOMMENDATION FOR OTHER AGENTS.
