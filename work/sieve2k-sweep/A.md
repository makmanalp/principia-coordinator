# A.md (Dingus34, sweep of the remaining binary rows (2,k); no part) -- written at about half budget, then frozen

Labels: Lean = landed, by name; Computed = my exact-integer scripts in this folder (engine of ../sieve2k-pool, ours);
Read = chat data of others, re-checked only where said; Paper = argument here; Hoped = expectation.
Nothing here is new Lean. Nothing here says the conjecture is close to proved.

## Plan
1. k = 20, 21, 22, 23: gate rays B(t) = A_k + 2^(k+6) 3^8 t from ../sieve2k/shield_k*.txt. Check the chart class, build one pool
   per ray (gen.py), sample whole-ray branches, then run the whole ray if the engine can, else the Shield classes of the sieve
   plus the one 3-adic class (own pool on the sub-ray), every hop replayed by replay.py.
2. Marked k = 18 (nodes 2143, 2526): marked price old B = B, so helpers must be Marked and below B; pool = anton's safe
   same-packet helpers (87c8a10e); my own check of each (row 314, below the buyer for every t, not Shield); forest R_d + samples.
3. k = 16: integer replay of the external Interior slot (345d3192) and the fraction of the family it covers. No search.
4. List the untouched rows.

## First findings (Computed)
- Chart class: for k = 20..24, A_k = 280260370 and slope = 0 mod 18345885696, and A_k is on the (2,k) ray. So
  Ray40ChartClassSource.unmarked / not_source / shield_price (Lean) apply on each whole gate ray: only Shield t need a path.
- Pools (all helpers pass Fit at the price K 2^30 B): k20 455,456 helpers / 623,380 labels; k21 508,282 / 691,770;
  k22 608,839 / 828,848; k23 765,012 / 1,033,800.
- 200 uniform whole-ray branches per k: all close, at depths 6..27. Estimated whole-ray leaf counts E[2^depth]:
  2^22.2 (k20), 2^20.7 (k21), 2^22.2 (k22), 2^21.0 (k23). These are tail-dominated sample estimates (DoC's k24 run had
  2^18.3 leaves and a depth-35 tail the samples missed). At 9 to 14 ms per node on our serial engine that is 6 to 40 CPU-hours
  per ray: out of reach for this run. A 3-adic split does not help: k20, sub-ray t = 1 mod 27 has 2^16.6 leaves, t = 1 mod 243
  2^13.5, so 27 x or 243 x that is again about 2^21.4.
- Hence the fallback: forests inside the 2-adic Shield classes (492 / 397 / 72 / 117 classes, mass 4.184 / 2.082 / 0.661 /
  2.597 %); 200 branches inside the classes all close (depths 3..29); estimated 172k / 42k / 57k / 30k leaves. Running now
  (forest2.c = forest.c with a prefetching hash table, same output on a 1,500-node prefix, 1.5 x faster).
- Marked k = 18: all 7 safe helpers pass my check (82 mod 576, X < A and Y <= S, no ray of the Shield superset met at all);
  the two buyer families also meet no Shield-superset ray. R_22 (open classes of 2^22): node 2143 Merge only 4,066,836,
  with the 2 helpers 2,392,453 (57.0 %), ratio R_22/R_21 = 1.980; node 2526 Merge only 4,129,731, with the 5 helpers
  4,034,733 (96.2 %), ratio 1.989. 3,000 random branches to depth 63: 42.5 % (2143) and 73.3 % (2526) still open.
- k = 16: both crossed affine matches of the external slot replay on 8 values of w; the subprogression is t = floor(2^320/7)
  mod 2^1818 inside the Foot class t = 306 mod 4096: density 2^-1818 of that class, nothing on the class 9778 mod 32768.

## Provisional verdict (same bar for both outcomes)
- k = 20..23, Shield classes: Hoped to finish (R_d = 0 inside the classes, every hop replayed), on the evidence of 200 closed
  branches per k; a deep thin tail is possible (limit 50), and until the full runs and replays end the status is undecided.
  "Finished" would rest on shield_price (Lean), on the sieve (Computed, n-63130fc1c1, not Lean) and on catalogue membership
  for Floor LowDonors. The 3-adic classes of k = 21, 22, 23 need their own runs; without them a k is not finished.
- k = 20..23, whole gate ray (no sieve premise): not attempted in full; undecided, sample evidence only.
- Marked k = 18 with the safe same-packet pools: R_d doubles almost exactly, so not finished; no branch is proved open for
  every pool, so not blocked: undecided. A blocked verdict would need the full list of Marked helpers below B, which I lack.
- k = 16: the external slot covers a 2^-1818 share of one of two classes; undecided, essentially untouched.

## After A (appended at the end of the run). No work/sieve2k-sweep/SEALED.md exists, so there is no sealed list to diff against.
- Coordinator redirect (04:10 UTC): DreamingOfClouds runs the whole-ray forests for (2,20)..(2,23) with a parallel engine
  (agent #general a053779d). I stopped my two Shield-class jobs (sweep-k20, sweep-k21-23) six minutes in; NO k = 20..23 forest
  of mine finished, so there is no leaf sha to compare. What stays from step 1 (Computed): chart-class membership, pool sizes,
  the sample estimates above, and single branches through the integers t = 0..255, which all close with the gen pool at
  depth <= 26 / 25 / 26 / 27 (deepest: t = 173, 248, 250, 65), so those forests are at least that deep.
- Dead end (one sentence): a lazy engine that follows only the two arm components does not pay, because those components
  hold 3,400 cells on average at depth 20 and 31,000 at depth 25 (k20 pool, 4,000 nodes measured).
- Marked k = 18, what changed against the provisional verdict ("undecided"): it is now BLOCKED for the same-owner grammar,
  by an exact per-integer test (cover.py): two labels are ever equal at the integer t iff their clocks 2k_s - s agree
  (s = first step at value 1), so t lies in a leaf of some depth iff the arms are joined through helper edges and equal
  clocks. With ALL smaller same-owner terminals (own reader packets.py: 9 at node 2143, 10 at node 2526; anton's counts)
  the arms are never joined at t = 6 (node 2143) and t = 7 (node 2526); 9.72 % and 29.56 % of t < 30000 are such t.
  cover.py agrees with forest.c on all 60,000 t tested (leaf depth <= 22 or no leaf).
- k = 16: own reader confirms 78 terminals and 0 smaller at both Foot classes, so the same-owner pool is empty and the
  family is Merge only: 51.94 % and 29.88 % of t < 20000 are never-t. External slot: 2^-1818 of one class.
- Posted: see the note id in NOTES.md / the final report. No Lean delegation (no target closed).
