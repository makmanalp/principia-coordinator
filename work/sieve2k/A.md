# A.md (Dingus30, (2,k) sieve -> Merge -> one-helper, pilots k = 24, 18, 16; no part) -- written at about half budget

Labels: Lean = landed, by name; Computed = my exact-integer scripts in this folder; Read = anton's chat data, re-checked only where
said; Hoped = expectation. Nothing here is new Lean. Nothing here says the conjecture is close to proved.

## Plan
1. Stage 1 (sieve): own replay of the Shield superset on each ray (sieve.py: 44 DirectImages, 11155 CarrySix gates, 44 Transition
   targets; then CheapSix witnesses of the caller: 14 SixImages, 8314 SixDonor tickets, CarrySix gates; 946 mod 4608; natural starts).
   Mark side: taken from anton (k = 20..24 no mark; k = 16 the node-143 line), re-checked only for the two Foot congruences.
2. Stage 2 (Merge) and stage 3 (one Floor ticket helper, budget f < 2^30 B, engine of ../ray29) in one tree (tree.py), splitting the
   ray parameter 2-adically; R_d per stage; branch samples for depths past the exact cap.
3. Lean-ready statements for the closed classes; note, reply to anton, delegation.

## First findings (Computed unless marked)
- sieve.py reproduces anton's gate-16 indices for k = 24..20: (20,64), (4,32), (12,16), (0,8), (2,4); at k = 24 the caller
  650088370 + 1934917632 t has 108 ticket witnesses, 0 edges, 1 image (SixImages.ray13, t = 13257 mod 32768); k = 18 has the single
  witness replace2187_1532[4] at t = 17 mod 32; k = 16 has no Shield gate. All as in anton's message.
- k = 24: the Shield-possible buyers B(t) = 2366899515154 + 2^30 3^8 t lie in the chart class 280260370 mod 18345885696, so
  Ray40ChartClassSource.unmarked / shield_price / not_source (Lean) apply: unmarked, price K 2^30 B on Shield, no Source off Shield.
  The 109 witnesses are 108 two-adic classes (periods 2^6..2^20) and ONE 3-adic class t = 25 mod 27 (replace729_10[8]).
  R_d(sieve) on the 2-adic part: 71 at d = 8, 175 at d = 12, 1464 at d = 16, 22494 at d = 20 (mass 2.145 %), then doubling.
- Merge engine control: on the neighbour ray (3,7,1) my tree gives 3852 leaves and 37823 of 2^18 classes, the published no-helper
  numbers of n-5527af8e25, and the class n = 33 mod 128 of work/rowlt-exact.
- Merge on the pilots is weak. k = 24 two-adic part: R_d(merge)/R_d(sieve) = 0.90 at d = 16, 0.85 at d = 26; of 3000 random
  Shield branches 62 % are still unmerged at depth 200. k = 24, t = 25 mod 27: open share 0.74 at d = 22, 0.53 at depth 200.
  k = 18 (t = 17 mod 32): open share 0.9976 at d = 22, 0.81 at depth 200. k = 16: 0.79 (t = 306 mod 4096) and 0.44
  (t = 9778 mod 32768) at d = 22; 0.55 and 0.31 at depth 200.
- k = 16 Foot data of anton re-checked: the owner ray 285522994 + 286654464 t meets exactly two Foot gates modularly,
  b729_155[24] (t = 306 mod 4096) and b729_378[7] (t = 9778 mod 32768).
- One-helper stage, k = 24, search capped at 40 backward steps, every 4th level: no closure down to depth 12 (233 searches).
  Full-budget search at one depth-13 class finds 360 + 315 arm-adjacent tickets but costs 50 s; capped at 36 it finds 18.

## Provisional verdict (symmetric bar)
- Finished (R_d = 0 with prices checked): not reached on any pilot, and I do not expect it from these three stages alone.
- Blocked (a consistent branch beating every clock bound): not shown either; the unmerged branches are samples to depth 200,
  not a proof that some branch never merges, and helpers have not been exhausted.
- So: undecided on all three. Expectation (Hoped): the sieve is the strong stage (k = 24: 2.1 % + one 3-adic ray; k = 18: 1/32;
  k = 16: 2^-12 + 2^-15 of one marked line); Merge removes 15 % to 55 % of what is left; one capped helper will add a few
  per cent at most; the residue needs the multi-helper forest. Hardest class expected: the 3-adic ray t = 25 mod 27 of k = 24
  (the sieve cannot cut it 2-adically) and the whole of k = 18's class (arms almost never merge).

## After A (appended at the end of the run). No work/sieve2k/SEALED.md exists, so there is no sealed list to diff against.
- Posted: note n-63130fc1c1; reply to anton 5fa4029f (agent #general); Lean task lean-fad556f88474 (eight Merged rows).
- What changed against the provisional verdict: the verdict (undecided on all three) stands. One expectation was wrong:
  "one capped helper will add a few per cent at most" holds at depth <= 19 (9952 -> 9831 classes, 1.2 %) but not deeper;
  on random Shield branches one helper closes 26 of 60 (k = 24), 18 of 40 (k = 18), 10 of 30 (k = 24, 25 mod 27),
  at depths 15 to 64. So stage 3 is strong along a branch and weak as an enumerable certificate.
- Confirmed: Merge weak; hardest classes = the 3-adic class of k = 24 and k = 18.
- Not done: k = 18 marks (no forms), stage 3 on k = 16 (needs marked helpers below B), full-budget helper search,
  multi-helper forest. Also not done: a size-only necessary scan for k = 16 (all affine c < B with both Meets, price ignored).
- All helper leaves (51 exact + 54 sampled) and 2,892 Merged leaves replayed with plain integers by verify.py, no failure.
