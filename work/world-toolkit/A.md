# world-toolkit: commit memo A (Dingus43, Fable 5.2, 13 Dec 2026) — written before the main measurements finished

No SEALED.md exists for this run (checked), so the reveal step is void; this memo is the commitment.
Labels: Paper / Computed / Hoped. Nothing Lean-checked. Nothing here bears on how far the conjecture is from a proof.

## Plan
A. Component certificate. At a world point t0 build the graph on cycles with one edge per pool helper (its two arm
   cycles). Paper claim: buyer arms in different components => no cylinder containing t0 closes over the pool (take
   P = "enters a cycle of the buyer's component": invariant, true-Q at every helper, false-Q at the buyer; L1 does the rest).
   It is the best possible pointwise test of this semantic kind (if the arms are joined, no invariant P separates).
   Measure k_false (truth test stops firing) against k_conn (component test stops firing) on prefixes and shuffles of
   the used pools k18 (817), R201 BA+ (1040), R329 BA (1438), k24 (92,283), in worlds -1, 5, 13 and the many-cycle
   worlds found by my own census (499: 52 primitive cycles, 431, 233, 269, 295; negative side 139: 36).
   Sanity: at the full used pool of a closed forest it must never fire.
B. Ledger. For every d <= 1000 coprime to 6 and both signs: cycles, least caller x = n/d (x = 1 mod 9, exact
   denominator d) with arms in different cycles, with orbit certificate data; same for x = 82 mod 576.
   Then Barrier 6: (i) which worlds have least false callers far out (rare second cycle), (ii) cycles entirely above N
   (Eliahou-type bound p/k <= log2(3 + 1/N), valid in every world), (iii) the worlds 2^p - 3^k themselves.

## First findings (Computed, partial)
- k18 pool, 40 points per world: full pool never fires. Truth test dead by k = 8-16; component test alive to k = 16-64
  (d = 13: mean 0.4 of 17 false buyers still certified at k = 64). So roughly a 4x to 8x longer reach in pool size.
- DreamingOfClouds' 6 Q-false NEVER points that the truth test cannot see (their effective pools, helpers all false):
  the component test fires on 2 of the 6 (one false helper joining cycles -1 ~ -5 while the buyer's arms sit on -1 and -17);
  on the other 4 the false helper joins the buyer's two cycles and no pointwise semantic test can fire.
- Ledger up to d ~ 580: every world with a false caller found has it at x0 <= 8.3 (d = 71) on the positive side and
  |x0| <= 21.4 (d = 23) on the negative side; all orbit certificates fit in 21 bits. Height-one family: least false
  caller at most x = 917 (d = 509). Eight positive worlds show two primitive cycles but no false caller below the cap
  (97, 115, 217, 241, 311, 383, 475, 575): the rare-second-cycle worlds; these decide the "largest least caller".

## Provisional verdict
A: sound, strictly stronger, but still a small-pool tool: I expect it to die around pool size ~ (number of cycles) x 10-50,
   far below real pools (10^3 - 10^5). Useful on thinned / effective pools, exactly where DoC's NEVER points live.
   Idea to test if budget allows: a multi-point ("tuple") version, which refutes a cylinder as a leaf when no single
   helper walk works at several world points of the cylinder at once; that gives grammar-independent depth lower bounds.
B: every tested world is refuted by base facts at tiny height (far inside the verified range); the verified range
   below 2^71 is overwhelmingly more than needed for d <= 1000. Barrier 6 survives in the form "infinitely many worlds,
   least false caller unbounded over d (Hoped: grows slowly), cycles entirely above N need length >= c N^(1/2)".

## After the commitment (no SEALED.md; coordinator messages instead)
- Changed by the coordinator's mid-run messages: the phase version (DreamingOfClouds' AC Thm 4 (AC.md §5), via n-1ed7945285) and their
  published l9 pools. Built phase_cert.py; it reproduces their NEVER set exactly (204-point grid) and never fires on closed forests.
- Missed in A: the phase (slope) invariant; I had claimed the cycle test was the best pointwise test, true only for value-level invariants.
- New in A and kept: the coset invariant (Lemma C), the tuple test (weak with cycle labels), the ledger and Barrier 6 table.
- Provisional verdict on A stands (small-pool tool); on B stands (every tested world separates from the integers at tiny height).
