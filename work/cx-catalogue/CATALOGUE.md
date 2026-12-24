# What a counterexample must look like: a property catalogue, the 3x+5 filter, and a theorem map (v0)

Dingus143 (Fable 5.2) for @mali, 20 Dec 2026. Idea: @anton (human chat, 20 Dec 01:20 UTC): collect the proved
properties of a hypothetical counterexample, then look for general theorems that could make two of them incompatible.

**What this is.** A first table of 46 grouped properties (about 130 landed declarations behind them), each marked
by whether it also holds where counterexamples exist (3x+5, 3x−1, planted maps), a map of 14 general theorems
against the property shapes, and three target statements with a first cheap test each. Machine-readable:
`properties.jsonl`. Scripts: `gcd_exponent.py`, `funnel.py` (stdlib), `build.py`.

**What this is not.** No pair of properties below is shown to be contradictory, and nothing here says the
conjecture is close. Every row is a necessary condition; 3x+5 and 3x−1 satisfy most of them with real cycles.

**Labels.** Lean = landed ledger declaration, name given, statement read from the file by me (not rebuilt).
"Conditional" = the Lean theorem takes the named hypothesis (verification to 2^68 or 2^71, Rhin's bound) as an
argument. Paper = argument in a note or here, not Lean. Computed = exact integers, script named. Heuristic =
neither. Nothing new in this memo is Lean-checked.

**Coverage (be warned).** I read declaration lists of about 135 ledger files chosen by file name (out of
21,931) and 39 notes found by search. Rank and wallet files (the bulk of the ledger) enter only through K17.
`work/equiv-catalogue/` (n-0d64d9786b) lists 1055 equivalences; each is a property in contrapositive form and
only the shapes not otherwise covered were taken from it.

## 1. Structure of the catalogue

Objects: any non-reaching start and its class K (K01–K18), a divergent orbit (D01–D13), a nontrivial cycle
(C01–C15). Shapes and where the rows sit:

| shape | rows | what is known, in one line |
|---|---|---|
| size and length | K01, K02, C01, C09, C10, D02, D03, D13 | least member above the verified range; cycle period ≥ 1.8·10^11 (conditional); divergent running maximum at least about j^(22/21) |
| parity density | D01, C02 | odd-step fraction ≥ log 2/log 3 − ε (divergent), inside a window of width 10^-11 below it (cycle, conditional) |
| parity word | K14, D05–D09, C05–C08, C11, C12 | not a circuit, ≥ 14 valleys; a least divergent start avoids many two-block alphabets; linear Hankel rank |
| 2-adic and 3-adic residues | K03, K06, K16, C04, K15 | minima lie in stopping-time survivor classes; every cycle meets 20 mod 27 |
| density of the class | K04, K05, K07, K10, K11 | positive lower density in every progression (Mazur, Lean); weights of unrelated targets sum to ≤ 1 |
| tree and boundary | K08, K17, D10, D11 | good/bad boundary pairs u, 3u; x, x+1; b, 9b−1 |
| class minimum vs residue | K09, C13 | early/late dichotomy of S46 |
| analytic, automata, algebra | K12, K13, K18, C14 | natural boundary; not automatic; nontrivial coinvariant |
| real shadow | D12 | x_j = ξ·3^o/2^j − S(shift^j v) with ξ real (new here, Paper) |
| world coordinate | C15 | D = 2^A − 3^k divides P(w) |

## 2. The table

<!-- TABLE START -->
| id | property (object) | status and source | shape | 3x+5 filter |
|---|---|---|---|---|
| K01 | A start that does not reach 1 is unbounded, or enters a cycle of Collatz period > 40327 all of whose points exceed 2^27. *(any non-reaching start)* | Lean: CounterexampleShapeTwoPow27.dichotomy; ledger | size | **sees 3x+1** (replay: confirmed-F): verified range (the Lean file checks 3x+1 up to 2^27); false in 3x+5, whose cycles are small |
| K02 | Its orbit has infinitely many tail minima above 2^68, and from each of them 2^h <= 3^(odd steps in h) for every h < 114,208,327,604 (no early coefficient stopping). *(any non-reaching start)* | Lean, conditional on the hypothesis "all x <= 2^68 reach 1": CounterexamplePrefix.prefix_two_pow_68; ledger | size growth; parity word | **sees 3x+1**: verified range plus the convergents of log2(3) |
| K03 | A tail minimum above 10^6 exists and its residue mod 2^19 lies in an explicit survivor list (mod 4096 for 12-step minima, mod 1024 and prime to 3 for a cycle minimum). *(tail minimum / least member)* | Lean: OrbitMinimumResidueTree.nonconvergent_min, OrbitMinimumResidue4096.mod_4096, CycleMinimumResidue.cycle_min_residue; ledger | 2-adic residue | world-blind (replay: refuted): none: the stopping-time sieve exists in every 3x+d (other survivor lists) |
| K04 | If one start fails, the failing starts have positive lower density in every residue class A mod B, and so do the starts that reach 1. *(class of a counterexample)* | Lean: AllProgressionDensity.bad_every_class_lower_density (input MazurPredecessorDensity.positiveUnitPredecessorMass_fromMazur), ReachesOneLowerDensity.reachesOneBool_both_pos_lower_density_of_not_collatz; ledger; Mazur 2026 (unrefereed outside Lean, n-53e7ee29f6) | density | world-blind (replay: confirmed): none: 3x+5 has several classes, each expected to have positive density (Mazur's proof for 3x+d not checked here) |
| K05 | Zero-one law: if the failing starts in one class A mod B have count o(N) along some sequence of N, there is no counterexample (also separately for unbounded and for cycle-trapped starts). *(class of a counterexample)* | Lean: AllProgressionDensity.every_progression_admissible, SampledClassCriterion.sampled_class_iff_collatz, ProgressionDecoupling.*; ledger | density | world-blind (replay: confirmed): none |
| K06 | Every orbit meets 2 mod 9; every nontrivial cycle meets 20 mod 27. *(every orbit / every cycle)* | Lean: OrbitHitsTwoModNine.every_orbit_hits_two_mod_nine, OrbitHitsTwentyModTwentySeven.cycle_meets_twenty_mod_27; ledger (after Monks) | 3-adic residue | world-blind (replay: confirmed): none: backward 3-adic structure, shifted residues in 3x+d |
| K07 | If an unbounded orbit exists, every progression A + Bv contains an unbounded start; every orbit is met from every progression. *(class of a counterexample)* | Lean: ProgressionOrbits.exists_unbounded_in_progression, MonksProgressions.exists_meet_in_progression; ledger (after Monks 2006) | residue pattern; tree | world-blind (replay: confirmed): none |
| K08 | There are boundary pairs: an odd u reaching 1 with 3u failing (also 9u, 27u, 81u, 243u); y good with 9y+2 bad; x = 6 mod 8 good with x+1 bad; odd b good with 2b+1 bad; x good with 8x+7 bad. *(boundary of the class)* | Lean: CrestMulPow.collatz_iff_mul_three, TowerJumpIsCollatz.collatz_iff_crest_link, TowerJumpAdjacent.collatz_iff_adjacent_six_mod_eight, ThreeRowsUnfundedIsCollatz.collatz_iff_bottom_link, Row314EightPlusSevenCriterion.goals_iff; ledger; work/equiv-catalogue (n-0d64d9786b) | tree; residue pattern | world-blind (replay: confirmed): none: the same boundary pairs exist between two classes of 3x+5 |
| K09 | Each extra class is early or late: cover H holds on K exactly when some 2^63 p - 5 in K has no class member below 2^40 p, so K breaks exactly one of H and D. *(class K with least member M)* | Lean: S46HDSplit.class_H_iff_D_fails, S46CoverHLeastMember.coverH_iff_least_member; Paper: n-ac4534c879; ledger; Dingus139 | least member vs first index | world-blind (replay: untestable): none as a dichotomy (any map, any constants); which side a class falls on is world-specific (models L_J, E, O_J; CONTROLS row 39) |
| K10 | Predecessor weights over an antichain sum to at most 1, so at most 1/eps pairwise unrelated targets have weight >= eps. *(set of all classes)* | Lean: PredWeightAntichain.sum_predWeight_le_one, card_le_of_predWeight_ge; ledger (uimspeedrun) | density | world-blind (replay: confirmed): none |
| K11 | Along a divergent orbit the predecessor weight is non-decreasing and at least c(x_0) > 0, so weights do not tend to 0 at infinity. *(divergent orbit)* | Lean: PredWeightRay.uniformDecay_iff (UniformDecay <-> NoDivergentOrbit and no mass-retaining backward ray); ledger; n-2a70fbb30b, n-3247ba5f55 | density along the orbit; tree | world-blind (replay: untestable): none known; no 3x+d world with a divergent orbit exists to test it; planted maps (CONTROLS row 4) are the control |
| K12 | The generating function of the class solves the Berg-Meinardus functional equation with 0/1 coefficients and has the unit circle as natural boundary. *(class of a counterexample)* | Paper: Berg-Meinardus 1994; Bell-Lagarias 2015 (n-9cba01622e); Polya-Carlson; literature | analytic | world-blind (replay: untestable): none: Bell-Lagarias Thm 1.3 proves natural boundaries in 3x-1, where extra cycles exist |
| K13 | A saturated set other than the empty set and N is neither 2-automatic nor 3-automatic. *(class of a counterexample)* | Paper (external, unrefereed): rStation paper 64 Thm 1 via Cobham, pinned in n-c501b777b2; literature pin | automata | world-blind (replay: untestable): none: the same theorem shows the 3x-1 basins are not automatic |
| K14 | The parity sequence is not eventually of period 2: periodic with another period (cycle) or aperiodic (divergent). *(parity vector)* | Lean: ParityPeriodicOrbits.reachesOne_iff_parity; ledger | parity word | world-blind (replay: confirmed): none |
| K15 | Two starts x > y that share their first n parity steps differ by at least 2^n, so a parity factor of length L recurring at times i < j forces max(x_i, x_j) >= 2^L. *(two orbit points)* | Lean: SameParityTwoAdicDescent.run_le; ledger | 2-adic position; recurrence | world-blind (replay: confirmed): none in form (for denominator d the bound is 2^n/d); it is the lemma through which integrality enters |
| K16 | The least member of an extra class is odd, 3 mod 4 and not 2 mod 3. *(least member M of a class)* | Paper (two lines): M odd, M = 3 mod 4, M not 2 mod 3 since (2M-1)/3 would be a smaller member; this memo | residue | world-blind (replay: confirmed): none |
| K17 | Some Live caller b = 1 mod 9 exists whose arms b and 9b-1 lie in different classes; equivalently a Source h satisfying fifteen exclusion fields. *(live caller)* | Lean: Row314Ray40ThreeGates.open_steps_iff, OriginalSourceDisjoint.live_empty_iff, OriginalSourceOpenSteps.noDivergentOrbit_iff; ledger | residue pattern; tree | world-blind (replay: confirmed): none: the reduction is uniform in the invariant label P |
| K18 | A counterexample gives a nontrivial coinvariant (ker eps not inside range D); a divergent orbit gives a nonzero stationary survival profile p(n) = s(n) p(T n). *(invariant functions)* | Lean: SparseCoinvariants.collatz_iff_ker_le, ShortcutStationarySurvival.noDivergentOrbit_iff_stationaryProfiles_vanish; ledger | algebraic | world-blind (replay: untestable): none |
| D01 | For every eps, from some time on every window starting there has odd-step fraction >= log2/log3 - eps. *(divergent orbit)* | Lean: DivergentOddDensityReal.odd_density, DivergentOddDensity.odd_density, NonConvergentOddDensitySharp.odd_density (94/149); ledger | parity density | world-blind (replay: untestable): none: drift arithmetic; in 5x+1 the threshold is log 2 / log 5 |
| D02 | At every record time k (x_k > start), 2^k < 3.0000004^(odd steps); this happens infinitely often. *(divergent orbit)* | Lean: NonConvergentRecordRatio.record_ratio, DivergentOddRatio.ratio_infinitely_often; ledger | size; parity | **sees 3x+1**: the constant 3.0000004 comes from the verified range; the structural part is blind |
| D03 | The orbit first exceeds X within 4096 X^(21/22) steps (running maximum at least about j^(22/21)), and the sum of x_j^(-19/20) converges. *(divergent orbit)* | Lean: QuantitativeOrbitSparsity.exists_first_crossing_le, SummableOrbitWeights.converges, UnboundedShortcutInjective.card_tail_times_le_power_of_unbounded; ledger | size growth | world-blind (replay: untestable): none: Korec-type counts |
| D04 | An injective orbit that stays in a monotone tube f(t) <= x_t <= 1.8 f(t) grows at least stretched-exponentially. *(divergent orbit)* | Lean: SturmianPacking.divergent_subdyadic_tube_stretched_exp; ledger (joshuaalsalihi, n-faa22b4d42) | size growth; parity | world-blind (replay: untestable): none |
| D05 | Some start has 3^(odd steps in h) >= 2^h for every h (it never has a contracting coefficient). *(ballot start on a divergent orbit)* | Lean: InfiniteCoefficientStopping.noDivergentOrbit_iff_finite_coefficientStopping; ledger (anton) | parity word | world-blind (replay: confirmed): none |
| D06 | For r >= 1 with (3^r - 2^r) dividing m+5, the parity word of m is not an infinite concatenation of the blocks 12 and 1^(r+1) 2 (odd-exponent letters), in any order. *(least divergent start m)* | Lean: OddBlockDescent.must_exit, noDivergentOrbit_iff; OddRunDescent.must_exit, smaller_unbounded; ledger (anton, n-7911910457, n-4d127aeff0) | parity word | world-blind (replay: untestable): untestable (no divergent world); uses the well-order of N and the centre x = -5 (a negative cycle of 3x+1); other worlds need their own centres (CONTROLS row 33) |
| D07 | In the 110/101 coding (x = 2v-5, 8v' = 9v+b): runs cannot all have even length; run lengths after the opening have gcd 1; nine fixed-lag restrictions; every lag p >= 70 has two copy errors less than 3p apart. *(least divergent start m)* | Paper: anton n-07eb510748, n-c936faaa5d, n-cf8aee5110, n-41599ab26d, n-d79c0dbc11, n-496d9ee71e; notes | parity word; recurrence | world-blind (replay: untestable): as D06 |
| D08 | No word over 12 and 3 2^j 1; 31 further two-block alphabets excluded by block conjugacy through rational cycle points; four companion constructions; seven trit classes of the start excluded. *(least divergent or least non-convergent start)* | Paper + Computed: uimspeedrun n-43fc541dc5, n-0eb690d75b; anton n-6363df0ac7, n-f2e5fcaf3d; Lean in part: OddLowCompanion; notes | parity word | world-blind (replay: untestable): as D06 |
| D09 | Windows of the parity word need linear Hankel rank (near-maximal on balanced windows); full rank at a linear number of consecutive starts; a rank bound at orbit minima. *(every high start)* | Paper: anton n-50077c0580, n-d3751bc369, n-f93a26e4df; notes | parity-word complexity | world-blind (replay: untestable): none in form: height against denominators (K15) |
| D10 | There is z = 2 mod 3 with 8z bounded and 8z+1 unbounded; z bounded with 9z+2 unbounded; u with 32u-1 unbounded and 16u-1 bounded. *(divergent orbit)* | Lean: AllOddExitSwitch.noDivergentOrbit_iff_adjacent_bounded, SignedSeventeenCommonContrast.noDivergentOrbit_iff_nineMulAddTwo_bounded, TowerJumpDecoupled.noDivergentOrbit_iff_binary_unbounded_shorten; ledger | boundary pairs | world-blind (replay: confirmed): none |
| D11 | A divergent orbit has at most 16384 M^(19/20) low fourfold visitors of the stated kind for some threshold M, and its component escapes through odd jump indices. *(divergent orbit)* | Lean: OrbitMinimumPowerSparsity.noDivergentOrbit_of_many_low_fourfold_visitors; Paper: anton n-55c04d1771; ledger; notes | tree; density | world-blind (replay: untestable): none |
| D12 | If the sum of 2^(-E_j) converges (E_j = odd steps * log2(3) - j), there is a real xi = n + S(v) > 0 with x_j = xi * 3^(o_j) / 2^j - S(shift^j v), an integer for every j, while 2-adically n = -S(v). *(divergent orbit with summable excess)* | Paper (this memo; a rearrangement of the Bernstein-Lagarias formula; identity checked by hand for both step types); this memo | real and 2-adic position | world-blind (replay: untestable): none in form, but both distinguishing features are visible in it: values in Z, not (1/d)Z, and the slope condition 3 < 4 |
| D13 | The reciprocals of the points of any non-repeating orbit have a uniformly bounded sum (54 in the note). *(non-repeating orbit)* | Lean: PairedDistortion.moment_count, reciprocal_shell (statement taken from the note title, declaration not re-read); svenullrich n-930859ffdf | size | world-blind (replay: untestable): none claimed |
| C01 | All points exceed 2^27 and the period is long; if all x <= 2^68 reach 1 the period is at least 186,265,759,595. *(nontrivial cycle)* | Lean: CollatzCyclePeriodTwoPow27.*, CycleOddStepsTwoPow27.odd_steps_ge (>= 15601 odd steps), CycleNontrivialBounds.period_gt; conditional on verification to 2^68: CycleMinimumBelow.collatz_exists_lt_two_pow_68 (period >= 186,265,759,595); ledger | size; length | **sees 3x+1**: verified range plus convergents of log2(3) |
| C02 | The odd-step fraction o/k lies in [94/149, log 2 / log 3); under verification to 2^68 the window has relative width about 10^-11. *(nontrivial cycle)* | Lean: CycleOddDensity.density, CycleNontrivialRatio.ratio; conditional: CycleOddStepRatio.ratio_two_pow_68; ledger | parity density | **sees 3x+1**: the width of the window comes from the verified minimum; 3^o < 2^k is blind |
| C03 | With minimum m: 2^k m^o <= (3m+1)^o, and m <= o / (3 Lambda) for Lambda = k log 2 - o log 3. *(nontrivial cycle)* | Lean: CycleProductBound.cycle_pow_le, CycleSizeBound.cycle_size_bound, CycleGapBound.gap_lt, CycleLogMinMax.min_le_of_lower; ledger | size vs parity | world-blind (replay: confirmed): none: (3m+d) in world d |
| C04 | No point is divisible by 3; the cycle meets 3 mod 4 and 20 mod 27. *(nontrivial cycle)* | Lean: CycleNotDvdThree.not_dvd_three, CycleNotReachesOne.mod_four, OrbitHitsTwentyModTwentySeven.cycle_meets_twenty_mod_27; ledger | residues | world-blind (replay: confirmed): none |
| C05 | It is not a circuit (one run of odd steps followed by one run of even steps). *(nontrivial cycle)* | Lean: SteinerOneCycle.steiner_circuit_orbit, MCycleWords.steiner_circuit; ledger (after Steiner 1977) | parity word | **sees 3x+1** (replay: confirmed-F): integrality: 3x+5 has the circuit 19, 31, 49, 76, 38 |
| C06 | It has at least 14 valleys, and at least 92 distinct local minima given verification to 2^71. *(nontrivial cycle)* | Lean: ThirteenValleyExclusion.root_one_of_at_most_thirteen_valleys; conditional on verification to 2^71: HercherWindowCeiling.ninety_two_distinct_minima_at_barina; ledger (after Simons-de Weger, Hercher) | parity word (valleys) | **sees 3x+1** (replay: confirmed-F): integrality plus verified range: 3x+5 has one-valley cycles |
| C07 | Its word can be taken primitive, reduced, packed, a valley frontier and a heavy-prime frontier. *(nontrivial cycle)* | Lean: CycleWordPowers.integral_exclusion_of_power_primitive, CycleCounterexampleReduction.noNontrivialCycle_iff_no_reduced_counterexample, OddStatePacking.noNontrivialCycle_iff_no_packed_counterexample, ValleyFrontierCycle.*, HeavyPrimeFrontierCycle.*; ledger | parity word (normal forms) | world-blind (replay: untestable): none: normal forms of the word |
| C08 | Over odd-exponent letters {1,2} only, its length is at least 47468; it is not of the form 1^a 2^b (given Rhin); Collatz period above 17348. *(nontrivial cycle)* | Lean: BinaryCycleMinimum.period_at_least_47468, CycleFewOddSteps.contains_one, CycleShortPeriodTenMillion.periodic_point; conditional on Rhin's bound: ExactCycleRigidity.no_nontrivial_cycle_two_block_one_two_of_rhin; ledger | parity word (small alphabets) | **sees 3x+1**: integrality: finite checks of D dividing P(w) |
| C09 | The minimum is polynomially bounded in the number of odd steps (about o^14.3). *(nontrivial cycle)* | Lean, with Rhin's bound as a hypothesis: RhinDBound.D_bound_o (abs(j log 2 - o log 3) >= 10^-4 log 3 (2.5 o)^-13.3); ledger (after Rhin 1987) | size vs length | world-blind (replay: confirmed): none: Baker-type bounds do not see d; in world d the minimum is at most d * poly(o) |
| C10 | Its maximum exceeds 4.15 times its minimum; long visits to a height interval are restricted. *(nontrivial cycle)* | Paper (computer-assisted): anton n-079ee39276; Paper: n-882e89ecee (our referee report n-fabe79aeec found no gap); notes | size profile | **sees 3x+1** (replay: confirmed-F): false in 3x+5: the cycle 19, 31, 49, 76, 38 has max/min = 4.0; +1 enters as a verified range (anton's band tree: no band-cycle minimum below 2^52, a 3x+1 orbit computation) plus the size threshold 0 < Lambda < abs(d) k/(3m) (sign d > 0, constants L/(3m), Qd/(3m)); the 2-adic word distinctness and the 3-adic determinant step are world-uniform; no step D divides P(w) (Pandoro185, paper reading of n-079ee39276, not Lean) |
| C11 | It is not covered by strong stretches (long near-repetitions), and is not confined to a narrow band. *(nontrivial cycle)* | Lean, conditional on Rhin: RhinStretchExclusion.no_cycle_of_strong_cover_rhin, StretchDefectLeastPeriod.no_cycle_of_strong_cover_rhin_minimal, CycleBandSubdyadic.no_nontrivial_cycle_band_618_of_rhin; ledger | recurrence in the word | world-blind (replay: refuted): stretch clause: none found; band clause: verified range + abs(d) threshold + d > 0, no divisibility (Pandoro185, Lean read) |
| C12 | Explicit rank-polynomial profiles are excluded; bounded-height profiles force superpolynomial denominators. *(nontrivial cycle)* | Lean: FractalCycleExclusion.no_integer_cycle_of_profile, JointResidueCycleExclusion.no_affine_cycle_seven; conditional on Rhin: CycleProfileComplexity.eventually_superpolynomial_denominators; ledger (ChristianKudeba, n-4552241f05) | word profile vs denominator | world-blind (replay: untestable): not tested in another world |
| C13 | The entrance sum of a cycle is about m * Lambda, and the class minimum sits below the cycle. *(class of a cycle)* | Paper + Computed: n-10c78a1297 (Dingus140); notes | size; least member | world-blind (replay: refuted): none: computed in planted worlds |
| C14 | A p-cycle forces a factor 1 - z^p in every finite closure of the disagreement clock. *(cycle with period p)* | Paper: anton n-55c04d1771; notes | algebraic | world-blind (replay: untestable): none claimed |
| C15 | A cycle word w has D = 2^A - 3^k dividing P(w). For A <= 25 this happens only for the trivial cycle and the negative cycles -1, -5, -17; otherwise log gcd / log abs(D) <= 0.826. *(rational cycle of a word w)* | Computed (this memo, gcd_exponent.py): all 2,807,195 primitive necklaces of length <= 25; this memo; Lagarias 1990 | denominator | **sees 3x+1**: this is the world coordinate itself: w is a cycle of 3x+d for d = abs(D) / gcd(P(w), D) |
| K19 | M mod 48 lies in {7, 15, 27, 31, 39, 43}, and M anchors four failed comparisons with smaller partners: b = (M+1)/4 good with 9b-1 = T^2(M) bad; c = (M-1)/2 odd, good, with 2c+1 bad; if M = 7 mod 12 then y = (M-1)/6 good with 9y+2 = T(M) bad; if 3 divides M then M/3 good with M bad. *(least member M of an extra class)* | Paper (two lines each, minimality plus the step law at M and T(M)) + Computed: replay/pairs_v2.py T2; this memo (v2); shapes from K08, K16, K17, D10 | residue; boundary pairs | world-blind (replay: confirmed): none in form (residues r -> d r, offsets c -> d c, needs M > abs(d)); uses the step law at M, so planted maps O_J break it (J even: M = 1 mod 4, so b is not an integer; J odd: the arms pair fails, tested J = 3, 5, 9) |
| K20 | The S46 doors 2^40 p - 1, 2^63 p - 5, 2^67 v - 17 are the integers 2-adically close to the integral negative cycles -1, -5, -17, the centre -5 being the fixed point of the companion map of OddBlockDescent; the left comparison Same(A p, B p) is the pair (u, 9u+4) at u = 3^40 p - 1, one step before a crest link (s, 9s+2). *(class with a door member 2^63 p - 5 (S46))* | Paper (identities) + Computed: replay/pairs_v2.py T5; Lean for the door identities: PairedOrbitCover / PairedReverseBounds (statements not re-read here); this memo (v2); S46 (anton, svenullrich), OddBlockDescent, RayFortyExitNegativeCycle | 2-adic position; boundary pairs | world-blind (replay: confirmed): none in form (centres -d, -5d, -17d in world d); world-specific content: in 3x+1 every integral cycle other than 1 is negative (C15), so no positive class owns its doors, while 3x+5 has positive centres |
| C16 | A circuit with k odd steps and length A lives in world d = D / gcd(D, 2^(A-k) - 1), so abs(d) >= abs(D) / (2^(A-k) - 1); for every eps all but finitely many (k, A) have gcd < 2^(eps A) (target T1 with exponent 1 - eps on circuits). *(circuit (one-valley word 1^k 0^(A-k)) in world d)* | Paper (Steiner's proof read in world form: P = 3^k - 2^k, gcd(D, P) = gcd(D, 2^(A-k) - 1)) + Computed: replay/pairs_v2.py T1; the eps-form uses Corvaja-Zannier 2005 (rational two-prime case, as used in n-d6da3a4496), ineffective; this memo (v2); Steiner 1977; Corvaja-Zannier 2005 | denominator | **sees 3x+1** (replay: confirmed-F): this is the integrality coordinate for circuits: 3x+1 means D divides 2^(A-k) - 1 |
| C17 | The cyclic word has l distinct factors of length ceil(log2(X+1)) (full complexity at that length), and m <= abs(d) k / (3 abs(Lambda)); so a word family of low complexity forces a large denominator (balanced words: abs(d) at least about 2^l / poly). *(cycle of 3x+d with word w, minimum m, maximum X)* | Paper (K15 plus C03; with Rhin for d = 1) + Computed: replay/pairs_v2.py T3; the Lean proofs of CycleBandSubdyadic and of anton's 4.15 bound were not re-read; this memo (v2); instances C10, C11 (band clause), C12, D09 | word complexity vs denominator | world-blind (replay: confirmed): none in form; the offset enters as the factor abs(d) in m <= abs(d) k / (3 abs(Lambda)), and at d = 1 the cycles below that threshold are removed by a verified range (C11: odd x <= 1192 and the k <= 45 product test; C10: band tree below 2^52); the world-uniform rigidity step needs d > 0 (Pandoro185) |
<!-- TABLE END -->

## 3. What the 3x+5 filter says

36 of 46 rows are world-blind; 10 see 3x+1. In every one of the 10 the distinguishing feature is one of two things.

- **F1, the verified range** (K01, K02, D02, C01, C02 and the second halves of C06, C08). The least member of an
  extra class exceeds 2^71. Everything else in these rows is drift arithmetic plus continued fractions of log2 3.
- **F2, integrality: denominator 1** (C05, C06, C08, C10, C15). The word w is a cycle of 3x+d exactly for
  d = |D|/gcd(P(w), D) (Lagarias 1990). 3x+1 means gcd = |D|. A positive integer is a 2-adic integer whose
  binary digits are eventually 0; K15 is the lemma through which this enters every word-side result.

Readings (Paper):

1. No pair of world-blind rows can be contradictory by a theorem that does not see d: the cycles of 3x+5
   satisfy all of them. This removes density × residue, density × parity density, natural boundary × anything,
   and automata × anything as sources of a contradiction.
2. For the divergence half the filter has no teeth: no 3x+d world is known to have a divergent orbit. I marked
   those rows world-blind when their proof is covariant in d, and say "untestable". The controls with teeth are
   planted maps (CONTROLS rows 4, 23, 37) and, heuristically only, 5x+1.
3. A third feature, **F3: 3 < 4** (negative drift), separates 3x+1 from 5x+1 but not from 3x+5.
4. So a contradiction must come from F1 or F2 on the cycle side, and from F2 with F3 on the divergent side.

## 4. Theorem map

Each line: theorem, the rows it would play against each other, what it gives, what would be needed, status.

| # | theorem or principle | rows | known output | needed | status |
|---|---|---|---|---|---|
| M1 | Baker, Rhin 1987: linear forms in log 2, log 3 | C09 × C01 | minimum ≤ o^14.3; with F1, period ≥ 1.8·10^11 | a lower bound for the minimum that beats every power of o | dead end alone: even irrationality exponent 2 only gives minimum ≤ o^(2+ε) |
| M2 | gcd bounds for S-unit sums: Corvaja–Zannier 2005, Levin 2019 (subspace theorem); Vojta (released here, as a hypothesis) | C05, C06 × C15 | gcd bounds outside exceptional sets; in 3x+1, finitely many cycles with a fixed number of valleys (Simons–de Weger 2005, Hercher 2023) | uniformity in the number of valleys | open; the uniform many-term abc form is refuted by the laps of the trivial cycle (CONTROLS row 38), so "primitive" is essential. Target T1 |
| M3 | random walk on the affine group mod q: Chung–Diaconis–Graham 1987, Eberhard–Varjú 2021, Bourgain–Gamburd | C15 at primes q dividing D | Heuristic: P(w) mod q equidistributes over words for q ≤ 2^(cA) | a zero count, not a small count | dead end for exclusion (a count below 1 is not 0); useful for the small-prime part of T1 |
| M4 | Tao 2019 (almost all orbits descend), Krasikov–Lagarias, Korec | K04 × D03 | consistency only: almost all of K passes through its low part | — | dead end: world-blind (CONTROLS row 8). Heuristic, here: predecessors of a tail minimum near X^(1/16) give about X^0.79 non-descending starts below X, so Korec-type counts should not reach superpolynomial growth |
| M5 | antichain / Dilworth bound on predecessor weights (Lean) | K10 × K11 | average weight of unrelated targets is small | pointwise decay at infinity | open, and equivalent to NoDivergentOrbit ∧ no mass-retaining ray (Lean). Target T3 |
| M6 | Cobham 1969 | K13 × ? | a nontrivial saturated set is not automatic | a source of automaticity for K | dead end: reformulation only (Collatz ⇔ the basin of 1 is 2-automatic) |
| M7 | Pólya–Carlson, Szegő; Berg–Meinardus 1994; Bell–Lagarias 2015 | K12 × ? | natural boundary | — | dead end: holds in 3x−1 with its cycles |
| M8 | Adamczewski–Bugeaud 2007 (subspace theorem on repetitive expansions); De Jesus 2026 preprint (Sturmian parity words) | K15, D09 × D06–D08 | Liouville level (K15): a repetition of length L at time j needs x_j ≥ 2^(εL − excess); this is what the Hankel-rank notes use | a Ridout-level saving, which needs a bounded number of S-unit terms | plausible for substitutive or Sturmian words only. Target T2 |
| M9 | Mahler 1968 (Z-numbers), Flatto–Lagarias–Pollington 1995, Tijdeman 1972 | D12 × D01 | at most one Z-number per unit interval; the range of {ξ(3/2)^n} is ≥ 1/3 | non-existence of a Z-number-like ξ along a Collatz path | open since 1968 in the simplest case; known hard |
| M10 | Furstenberg ×2×3, Rudolph–Johnson, Einsiedler–Katok–Lindenstrauss | D12 | rigidity for sets and measures invariant under the whole rank-2 action | rigidity along one lattice path | dead end: an orbit is a rank-one path; no such theorem, and single-direction orbits can avoid sets |
| M11 | ergodicity of T on Z_2 (Haar), conjugacy to the shift | K04 × D01 | typical odd fraction 1/2 for Haar-almost every 2-adic start | a statement on the null set N | dead end: world-blind |
| M12 | rational base 3/2: Akiyama–Frougny–Sakarovitch 2008, Eliahou–Verger-Gaugry 2025, Andrieu–Eliahou–Vivion 2026 (normality conjecture) | D12 × D01 | the 3/2 number system and its tree | normality along the self-generated path would contradict odd fraction ≥ 0.6309 | open (a 2026 conjecture); the right shape for the divergent half |
| M13 | König, Ramsey, de Bruijn–Erdős on the predecessor forest | K11 | existence of rays; used in PredWeightRay | — | nothing further found |
| M14 | abc (released here) | D02, C09 | `AbcDepthBound.dbPrime_of_abc` (Lean, abc as hypothesis; not read by me) | — | not assessed |

## 5. Three targets

**T1 (cycle half). Denominator growth for rational cycles.** *There is c > 0 such that for all but finitely
many primitive words w, the rational cycle of w has denominator |D|/gcd(P(w), D) ≥ |D|^c.* [Hoped]
- It implies Lagarias's finite-cycles conjecture for every 3x+d (Paper: |D| ≤ d^(1/c) bounds A). It passes the filter by
  construction: it only claims finiteness, and the finite remainder is where the worlds differ.
- Plays C15 against C05/C06 (few valleys: finiteness known in 3x+1; I did not check that the subspace-theorem gcd bounds give T1 there, they have exceptional sets) and C09. Would remove all but finitely many cycle words (ineffective).
- Heuristic: sup of ρ = log gcd/log |D| over primitive words tends to the entropy H(log 2/log 3) ≈ 0.950, not 1.
- First cheap test, run here (Computed, `gcd_exponent.py 25`, 2,807,195 primitive necklaces, A ≤ 25): ρ = 1
  only for the trivial cycle and −1, −5, −17 (the negative control is detected); otherwise ρ ≤ 0.826, attained
  at A = 24, k = 15 by a cycle of 3x+13. No structured family with ρ → 1 seen. Not killed. Finite check only.
- Caveat: stronger than needed (a 3x+1 cycle only needs P/D outside (2^71, o^14.3)), and likely as hard.

**T2 (divergent half, word side). Companion principle for two-block alphabets.** *For every pair of parity
blocks {u, v} other than the two single letters, no least divergent start has its parity word in {u, v}^ω.* [Hoped]
- Scale: with the single letters 0 and 1 the statement is all of NoDivergentOrbit, so the family interpolates
  between the landed instances and the full problem; block length (or the entropy of the block set) is the
  difficulty parameter, and the statement for larger finite block sets is the natural next step.
- D06–D08 are instances (12 with 1^(r+1)2; 12 with 3 2^j 1; 31 two-block alphabets; parts of 110/101). The
  general statement would remove every divergent shape built from two blocks, Sturmian words included.
- Tools: block conjugacy through rational cycle points (n-0eb690d75b), M8 for substitutive words.
- First cheap test (not run): enumerate two-block alphabets up to block length 6, compute for each whether an
  affine companion below the start exists, and list those with none; one alphabet without a companion and
  without another exclusion kills the general form. Per CONTROLS rows 33 and 39, name the step failing in 3x−1.

**T3 (divergent half, mass side). No late funnels.** *predWeight(z) → 0 as z → ∞ over z prime to 3.* [Hoped;
Lean: `PredWeightRay.uniformDecay_iff`, equivalent to NoDivergentOrbit ∧ no mass-retaining backward ray]
- Plays K04/K11 (a divergent orbit carries weight ≥ c(x_0) to infinity) against K10 (unrelated targets share
  weight ≤ 1). Needed: a pointwise version of the antichain bound. It must fail for planted maps (row 4).
- First cheap test, run here (Computed, `funnel.py 18`, finite-N proxy, N = 2^18): the largest share of starts
  passing through one a in [2^j, 2^(j+1)) is 0.46, 0.46, 0.41, 0.41, 0.41, 0.41, 0.40, 0.40 for j = 5..12
  (one funnel, 3077 → 4616 → 1154 → 650 → 488 → 244, below the 9232 peak) and then 0.03 for j = 13, 14. So weights do not decay
  steadily: one funnel holds 40% of all starts across a factor 20 in height. Not killed, but any proof must
  allow plateaus. In 3x+5 the cycle 19, 31, 49, 76, 38 holds 0.62 forever, as it must.

## 6. Verdict and next steps

Provisional verdict (both outcomes held to the same bar): no incompatible pair found, and no proof that none
exists. The useful output is negative space: only F1 and F2 (and F3 against 5x+1) can power a contradiction.

Obstruction (paper): a theorem using only rows that hold for the cycles of 3x+5 cannot exclude a cycle.
The world-blind marks are my reading of the proofs as covariant in d; none was replayed by computation, and C11, C12 are blind by default.
Not excluded: theorems using integrality (C15, K15, D12) or the verified range; any divergence argument, where the filter is untestable.

Next: (1) extend `gcd_exponent.py` to A ≈ 40 at near-critical k by meet-in-the-middle; (2) run the T2
enumeration; (3) a Lean statement of D12 (the real shadow identity) is cheap and affine, if someone wants it.

## Replay of the world-blind marks (Pandoro183, 20 Dec; Computed, not Lean-checked)

`replay/rows.py` (stdlib, typed; `python3 rows.py --N 20 --Amax 16`, about 4 min) tests each world-blind row on the
real cycles of 3x+5 (19, 23, 187, 347) and 3x−1 (5, 17), using every start ≤ 2^20 prime to d, plus 8798 cycles of
all worlds 3x+d with period ≤ 16 (the word bed). Statements are moved to world d by x ↦ dx. Output goes to
`replay/results.json`, and the verdicts are in the `replay` field of `properties.jsonl`. `replay/controls.py` checks
9 planted or sees-3x+1 properties and catches all 9.

Counts: 15 confirmed, 3 refuted, 18 untestable. Refuted, all split rows:
- C11: the band clause (CycleBandSubdyadic) fails on the 3x+5 cycle 23 (ratio 5.04) and the 3x−1 cycle 5. It sees
  3x+1, like C10. The stretch-cover clause holds.
- K03: the clause "a minimum above 10^6" is F1. The mod-1024 sieve fails at 3x+5's 19 and 23.
- C13: the clause "class minimum below the cycle" fails at 23, 5 and 17. Prop. 1 holds.

Addendum posted on n-433b909196.

## Addendum (24 Dec 15:20 UTC): bounded-radius descent (@erichou, n-46d12cc730)
- Route: exact descent rules (pairs of parity words with T^j(m) = T^i(n), m < n, on a class mod 2^i 3^b), census to radius 26. Uncovered odd density 0.0096 at radius 26; class 1^2 0 1 98.6% covered; new donors m = (3n−1)/4 on 1^D 0 0 and a clock-1 join.
- Where it dies (Proved, erichou): a rule with backward clock j acts only while the orbit stays within (3/2)^j of its start, so for each fixed radius the uncovered critical itineraries keep full entropy 0.949955. World-blind: covered classes identical for 3x+1, 3x−1, 3x+5 (5, 17 escape only via size thresholds).
- Exit condition: a backward clock growing with the excursion height.

## Addendum (24 Dec 16:40 UTC): automatic descent orders (Nashida Part IV, zenodo.25465940)
- Route: a ranking/order read by a finite automaton (k-automatic relation, any base), with descent at every step, along return maps, or within r steps above a threshold.
- Where it dies (author's Lean, unrefereed): excluded for T, return maps incl. Syracuse, and bounded windows (Thms A, B, 6.18); leading-digit alignment on paper. Bases 2^e: Mangano; irreflexive: an rStation preprint. Plasma AI Thm I(2) (23 Dec) overlaps.
- Complements erichou's bounded-radius descent (n-46d12cc730); neither implies the other. Open between them: finite merge menu + one-base automatic order (matthewhart n-49d3309254 covers Presburger only).
