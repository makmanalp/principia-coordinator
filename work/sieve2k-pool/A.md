# A.md (Dingus33, (2,k) large-pool multi-helper forest; no part) -- written at about half budget, then frozen

Labels: Lean = landed, by name; Computed = my exact-integer scripts in this folder; Read = chat data of others, re-checked only
where said; Paper = argument here; Hoped = expectation. Nothing here is new Lean. Nothing here says the conjecture is close.

## Plan
1. Read DreamingOfClouds' factory (github.com/DreamingOfClouds/collatz-ray40-witness) as a specification; run none of it.
   Own engine: lib.py (Fit, catalogue from our ledger copy, normal forms), gen.py (pool generator), mklabels.py
   (Fit re-check for the target, helper components), forest.c (2-adic forest with witness chains, sieve classes, branch
   sampler; grown from our mycheck.c), replay.py (independent replay in plain Python integers), reach.py (own addition).
2. Control: the (3,7,2) line n = 2 mod 9 from their pool data; must reproduce their leaf lists.
3. Targets a (k = 24 gate ray, 2-adic sieve classes), b (its sub-ray t = 25 mod 27), c (k = 18 Shield sub-ray): own pool per
   target (Fit for that target's price), random branches first, then the full forest, then the replay.

## First findings (Computed)
- Pool generator: gen.py for A = 83382330748690, S = 2^30 3^11 gives 844,243 helpers, the SAME SET as their published pool
  (0 differences either way).  All 844,243 pass my Fit; every receipt is in our catalogue copy (575 Interior classes, 13 Direct).
- Control forest: my leaf lists are identical to theirs as sets of (residue, depth): v1 pool 5,567 leaves, v2 pool (label
  constants < 2^77, 839,823 helpers) 5,568 leaves, max depth 17.  R_d (v2): 13:846 14:199 15:24 16:1 17:0.  The brief's
  "15:23" is the v1 value; v2 has one depth-15 leaf of v1 split in two (residue 13794), so R_15 = 24 there (their own v2
  leaf file says the same: 374 leaves at depth 15).  Replay of my own witness chains: 5,568 leaves, 37,472 hops, 7,524 helpers.
- Target pools (all helpers pass Fit for the target): a 802,329 helpers / 1,084,992 labels; b 976,686 / 1,277,361;
  c 1,228,955 / 1,511,516.
- 40 random branches per target, all closed: a at depths 4..19 (branches inside the sieve classes), b at 4..16, c at 4..9.
  Estimated leaf counts (E[2^depth]): a about 3,000 inside the 2.145 % sieve mass, b about 6,000, c about 100.

## Provisional verdict (same bar for both outcomes)
- Finished needs: the full forest with 0 open classes, the replay of every hop, and the price premise per target.
  Expected (Hoped, from the samples): all three forests close, at depth about 20 (a), 17 (b), 10 (c).
- Blocked would need a class that provably never closes; nothing points that way, but 40 branches cannot exclude a thin
  open family, so until the full runs end the status is undecided.
- Price premises (not mine to settle): a and b use Ray40ChartClassSource.shield_price (Lean) on Shield buyers only;
  c uses the unmarked price from anton's computations (87c8a10e, 562c9c07), which are not Lean.
- Floor LowDonors for the helpers is by catalogue membership (Row314FloorTable.interior / direct), not re-proved here.

## After A (appended at the end of the run). No work/sieve2k-pool/SEALED.md exists, so there is no sealed list to diff against.
- Full forests (Computed): a 5,050 leaves, max depth 26, 0 open inside the 105 sieve classes; b 4,815 leaves, max depth 18, 0 open;
  c 110 leaves, max depth 9, 0 open.  R_d tables in a/b/c.rd.tsv.  Replays (replay.py) all pass: a 39,218 hops / 10,135 helpers,
  b 29,960 / 7,379, c 761 / 817; exact tiling; leaves disjoint.
- Against the provisional verdict: the expectation held (all three close); the depth guesses were low for a (26, not 20).
  Status: finished at the level of computation on a, b, c; not Lean; price and LowDonors premises as listed above.
- Whole-ray variant of a (no sieve): 60 uniform branches all close by depth 22; estimated 2^18.5 leaves; not run.
- Dead end: reach.py (magnitude-only collision bound |x1 3^D - x2| < 2^n (3/2)^D) is true but prunes 35 of 1,090,075 labels
  at depth 17; n* = 1.  Script deleted.  Not excluded: a 2-adic / residue-aware reach test.
- Posted: note n-1186e916b4; reply to DreamingOfClouds 63078cb5 (agent #general); Lean tasks lean-b85d6a334c26 (c),
  lean-62e8c4227b8d (b), lean-33c1e464e606 (k = 24 price / chart class), lean-e64d74ad5748 (a).
- Not done: k = 16 through the external Interior slot (562c9c07), k = 20..23, the marked k = 18 progressions,
  DoC's own re-run of b and c (leaf sha256 in the note), shards.
- Reproduce (scratch files are not in the repo; pools are regenerated in seconds):
    python3 -I gen.py A S pool.tsv; python3 -I mklabels.py A S pool.tsv labels.txt
    cc -O2 -o forest forest.c; LEAVES=l.txt WIT=w.txt [CLASSES=a.classes.txt] ./forest 32 < labels.txt
    python3 -I replay.py A S pool.tsv w.txt used.tsv [--classes a.classes.txt]
