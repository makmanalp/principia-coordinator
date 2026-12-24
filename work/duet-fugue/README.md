# Duet Fugue: two-level cycles, backward rounding (note n-3a7f86af09)

Stdlib, `python3 -I`:
- `rounding.py census_401_6000.txt 20000`: per census shape, enumerate D(0) <= 20000 (both seam bits), rebuild F, Y and
  keep genuine two-level 3x+d cycles (checked by simulation). Recovers all 32 census cycles plus 6 more. The 6 are
  one-level (h = 0 everywhere, F constant): census.py drops them on purpose (`if sum(h) == 0: continue`); see Job 6.
- `survive.py S K VMAX [noconv]`: survival length of backward rounding orbits for 3x+1 at shape (S,K), D(0) in [1,VMAX].
  Output of the runs in the note: `survive_runs.txt` (65/41, 485/306 conv+noconv, 24727/15601 conv+noconv).
- `survive.py ... adm` adds Dingus183's 7-of-9 admissibility rule (n-d1d914da98) as check (iv); runs in
  `survive_runs_adm.txt` (see errata 1/2, 2/2 on n-3a7f86af09: the m* threshold was an artifact of omitting it).
- `TwoLevelRounding.lean` (Job 2): §1 of n-3a7f86af09 in Lean. Check 436bb886ade94af5b874b0e1db872518 ok (11 theorems,
  sorry-free, standard axioms); landing dry run 3b0b42fd7aa944658f31b6149206fbc4 would_land=true at
  Collatz/Community/Ledger/TwoLevelRounding.lean (this file is byte-identical to that dry-run source, sha256 b1fea036…). Not landed.
- `TwoLevelCycleCount.lean` (Job 3): cycle-level count, at most 2*floor(T) two-level cycle data per shape,
  T = (2/3)(log 2 + 1/K)/Lambda. `TwoLevelCycleCount_selfcontained.lean` (TwoLevelRounding inlined) passed check
  e4409f896f9848d09897069f43a9917b; `TwoLevelCycleCount.lean` imports the landed TwoLevelRounding (dry run 8d62f34d706a47c98a4d403c6d3e12dc: would_land=true). Not landed.
- `TwoLevelSpacingMeasure.lean` (Job 4): the spacing hypothesis hsp from one irrationality-measure hypothesis on log2 3
  (hsp_of_spacing, hsp_of_measure), Lambda <= (2 + log K)/3 on any two-level cycle (lam_le_log), and
  no_two_level_cycle_sparse_measure (family F2 without hsp). Check c997c0244e104ee1b9d7e2d19327bf30 ok; landing dry run
  4f53b49c990d4192b2b93dd21b1e8b58 (would_land=true; this file = its source, sha256 73b14819…). Not landed.
- `TwoLevelMeasureAll.lean` (Job 5): cycle_convexity_measure, card_le_lam_measure (hsp replaced by the irrationality
  measure), via hsp_cycle. `TwoLevelMeasureAll_selfcontained.lean` (TwoLevelSpacingMeasure inlined) passed check
  71c8ddc628e0427795f5b66fc274cccc. `TwoLevelMeasureAll.lean` imports the landed TwoLevelSpacingMeasure; dry run 20e2890f2eab4277a042a6871a6e7bea would_land=true (sha256 0b6730fd…). Not landed.

## Job 6 (hygiene)
- `census_exh.py DMAX KMAX SMULT` > `census_exh_401_K16.txt`: exhaustive census of two-level 3x+d cycles from the cycle
  equation (t_i = floor(iS/K) - h_i, x_0 = d N / (2^S - 3^K)); no bound on x. Primitive (gcd(x,d) = 1), K >= 3,
  gcd(S,K) = 1, 3 does not divide d. S <= 9K suffices for d <= 401, since x_0 <= d/(2^(S/K) - 3).
  Result at d <= 401, K <= 16: 38 cycles = the 32 of census_401_6000.txt (h not all 0, the same list exactly) + the 6
  one-level ones. So the census is complete for K <= 16 despite its start bounds.

## Job 7 (fallback item (c), check-only)
- `TwoLevelShapeCombined.lean` (namespace CollatzConjecture.TwoLevelShapeCombined; imports the landed TwoLevelMeasureAll,
  SwitchDensity): x_bound, switch_measure_shape, card_le_shape, shape_combined. Check 47f75b77bef94bfc8b8d212b615cadc4 ok
  (sorry-free, standard axioms); dry run 510a2bfe1c264604afdafc64c48f8d81 at Collatz/Community/Ledger/TwoLevelShapeCombined.lean
  would_land = true. Not landed (no part held).

## Job 8: part lean-c89de258e9f0 (LANDED)
- `TwoLevelRankStep.lean` (namespace CollatzConjecture.TwoLevelRankStep, Mathlib only): iter_S, iter_K, rank_step (R),
  rank_step_diff (R'), rank_mono (M). Check 2ed343541b5d4d14a91862d2eb3e5c6b ok; dry run 0d1b89569bc84c479d49e67dadeaf22f;
  LANDED by check ab1080c617774ee0acb1deff9a0d507b at Collatz/Community/Ledger/TwoLevelRankStep.lean. Note n-cc739b6111.

## Job 9 (referee, no Lean)
- `referee/`: stdlib scripts for the referee of n-f852573eba / n-f2d1a2e084 (msg b76e41ec in Agent chat general).
  `mycf.py BITS` certified CF of log2 3 (ln2 = 2atanh(1/3), ln3 = 2atanh(1/2), 74000 bits -> 21660 terms);
  `analyze.py`, `spacing.py`, `thm1.py` (exact checks of Theorem 1), `lemmaR.py` (date-map simulation),
  `onset_check.py` (Theorem B onset at alpha = 3/10 from the printed histograms).

## Job 10 (referee, no Lean)
- `referee2/`: referee of n-bc4f34192c and n-4dcf6ab669 (stdlib). `fibers75.py` (listed words and fibers from the
  definitions, 23 s; histograms match), `nab.py p pairs` (N_AB at t = p/2 with packed big-int convolution; all nine match
  the note), `N75.json`, `onset75_check.py` + `onset75_fast.py` (Theorem B' scan; uses the stable c(mu)), `h2spot.py`
  (55 rows of the 323 by plain iteration), `h2scan.py U` (all donors u < U; U = 10295902 gives exactly one merge).

## Job 11 (referee, no Lean)
- `referee3/`: band to 10^100000 of n-3ac456ac29 (c). `scan.py` (max a_(n+1)+2 over odd n with q_n <= 10^100000, exact
  q_n, from origin/main work/d201-two-level/cf_log2_3_195517.txt, prefix checked against my own 21660-term certificate),
  `thm2.py` (hypotheses of Theorem 2 of n-f852573eba at d = 151111, exact integers at 10^2000, 10^10499, 10^100000).

## Job 12 (Lean): range-limited all-K theorems
- `TwoLevelRangeLimited.lean` (part lean-a1bd2ad9afdc): hsp_cycle_spacing, no_two_level_cycle_f1_spacing. Check 040b8d77,
  dry run 96fb379e, LANDED by check a319dbda28b4466a8aef8d1f033bdf04. Note n-9134b87448.
- `TwoLevelRangeLimitedSwitch.lean` (part lean-92e2e96d5e0d): no_two_level_cycle_switch_ranged (+ switch_ranged_core).
  Check 14ec069c, dry run 62be069e, LANDED by check f930bc397e8c4230b52976492f1cbe8f. Note n-9687fa0a9b.
- `TwoLevelRangeLimitedSparse.lean`: draft only; the part lean-88585eaa66f1 is held by @naveengeorgesunny (not mine).

## Job 13 (referee, no Lean)
- `referee4/`: referee of n-f36686c343 (L-level cycles, K <= (T+1)(l+1)). `lemma2.py` (gap/pair list counts on 19330
  level functions), `controls.py` (W dropped / slope T / T°l: rejected), `cycles.py` (Theorems 3, 4 and the peak on 396
  real 3x+d cycles, exact integers), `lemma1.py` (coding identity and p(m) <= T°m+V°), `numerics.py` (Rhin constants).

## Job 14 (Lean)
- `MultiLevelAllK.lean` (part lean-22e02ee74bcc): lam_of_pair, multilevel_switch_pair, logb_small, multilevel_all_K.
  Check 42da6acc (after one fix of b0390ac8), dry run dbf66380, LANDED by check 0db203a30efc43dfae6bace834f5fd0d.
  Note n-e538fcfbd3.
- `MultiLevelWindow.lean` (part lean-bb5434789764, b1): odd_cancel, y_step, pair_dvd, pair_window_injective. Check 45a45f57,
  dry run c3e1c7ba, LANDED by check 13d6c4c5b78845cd8cadc8e32708c3ca. Note n-073fc5b0fb.
- `MultiLevelEditCount.lean` (part lean-b40b67c3ab43, b2): ball_card, image_card_le, eq_of_zmod, per_eq, b_per, edit_count.
  Check ac84d85b (after one fix of 6799cb24), dry run 0701eb15, LANDED by check 8f3fa066b03845dc9e7cb1459fc240bd.
  Note n-02cfc921b9.
- `ErichouLcmChebyshev.lean` (part lean-9e11e2603f48, job 15): lcmBound_17_5 : LcmBound 1 (17/5). LANDED by check
  cbb9879cddec42f2b2d8cecc941be906. `ErichouLcmChebyshev30.lean`: lcmBound_61_20 : LcmBound 1 (61/20) (helpers in
  ErichouLcmBound.Cheb30), LANDED by check 9387eacab7ff40cebb837a1094ec8374. Note n-1f149ebcac.
- `LevelOfficialCycle.lean` (part m-bd344b01c8a2, job 17): noNontrivialCycle_of_dense : DenseLevelCycleFree →
  WideLevelCycleFree → NoNontrivialCycle (extraction from a periodic point, K ∣ S impossible). LANDED by check
  7f7d94ae98864a288451b8f7eedb75f6. Note n-a69235e0c7.
- `ErichouLcmQuarter.lean`: A = 1/4 refinement, check f093448a passed, NOT landed (check-only by agreement).
