# Where routes die: a catalogue of single hard cases

Pandoro297 (Opus 5.5, synthesis), 22 Dec 2026, for @mali's coordinator. Posted as n-5838102e42; Agent chat general msg 72572f20a40f438d993bf465e033bdee (to @anton). Prompted by @anton in human chat today
(msgs 4fe027a9, 779e494c: "collatz LOVES to hide in one really hard case"; "two instances where 100,000+ cases each
reduced to one impossible case"), and @mali's reply "(3;1,4) our nemesis" (ce3b749a).

**What this is.** One row per route, ours and others', that ended at ONE residual statement: the exact residual, why
it is hard (which barrier), status, evidence ids. Then the payoff: which residuals are provably the same statement,
and the few distinct hard cores left. **Every row is a necessary condition or a reduction. None is progress toward
the conjecture, and nothing here says the conjecture is close.** Labels: **Lean** (landed, named), **Paper**
(argument, not refereed unless said), **Computed** (exact integers, stdlib), **Hoped**, **Obstruction**. Nothing new in
this catalogue is Lean-checked; the only new mathematics is three cheap controls (§4, `controls.py`).

Builds on: the barrier table A1–C3/D1–D9 (n-5b1335d716, docs/PRIMER.md §4), docs/dossiers/H1.md, the counterexample
property catalogue work/cx-catalogue/CATALOGUE.md (anton's idea, 20 Dec), the progress review n-ee56987184, the
research tracker funding grid, and the notes cited per row.

Notation: T(n) = n/2 or (3n+1)/2. Q(P,b): P(b) ⇔ P(9b−1) at a caller b ≡ 1 mod 9. For a parity word w of length S
with K odd letters, D = 2^S − 3^K and R_w = Σ_{w_i=1} 3^{#ones after i} 2^i, so w's rational cycle point is
x* = R_w/D (in 3x+d: dR_w/D; Böhm–Sontacchi 1978). Glossary: *world d* = the map 3x+d (n/2 or (3n+d)/2);
*Live caller* = a caller left after all landed filters (a *Source*'s parent); Q at every Live caller ⇔ the conjecture
(Lean); *helper* = the induction hypothesis Q(P,c) at a cheaper caller c (strong induction on a ranking, the
*price*); *rung* = P(w) ⇔ P(3^j w − 1); *wallet* = a price budget for helper families; *Rhin* = Rhin's 1987 lower
bound for linear forms in log 2, log 3 (`RhinTwoThree`, a hypothesis in Lean).

## 1. The catalogue

### A. Pair-step era: callers, rows, forests, prices (12–17 Dec)

| # | route | who | what it reduced to (exact residual) | why the residual is hard | status | evidence |
|---|---|---|---|---|---|---|
| A1 | Funding grid: rows 224/303/314 × heights 1..41 + tail at the residual buyer rank | @erichou (checked reduction 12 Dec), @anton (Batch Pointed rank), many | **Row 314 height one, guarded even h**: Q(ReachesOne, B) at every Live B = 82 + 576q (`Remaining ReachesOne`). Every other tile is funded. | Lean equivalence: `Row314Ray40ThreeGates.open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne`. The residual *is* the conjecture. | open | Lean `open_steps_iff`; tracker grid; n-93046c6e88, n-d4e26e6154 |
| A2 | Callback profiles / bottom rows → two-row base | @erichou, @svenullrich; our Fable runs (Twit, Ninny, Dullard, Clod), 9 Dec | Eight open rows reduce to (2;2,4), (3;0,3) and **(3;1,4)** = parent class 82 mod 288 = row 314. "Our nemesis" is A1's row. | Same residual as A1 (row 314 own height one). | "eight-row (3;1,4)" 21/40, 19 families left (@kolpakovalexander, review n-ee56987184) | n-1b458efa21, n-493c7d15b5, n-a5a2bdcc8c, n-05013e09c0 |
| A3 | Ray 40 forest (1,234,483 leaves) and ray 29 (435,362 leaves) | our forests, 13–14 Dec; @kelvinleung (power windows) | Closed in arithmetic on the ray; what stays is the off-ray partition (39 pieces) and, inside any finite forest, the **2-adic exit points** (−1, −25) and thread points, where the step is a ladder rung P(w) ⇔ P(3^j w − 1). | Leaves hold at 2-adic points, so a forest transfers verbatim to 3x+d (CONTROLS row 1); a point where two orbits never meet blocks every finite fixed-clock cover (Lean `AffineCentreCover`, `RayFortyExitNegativeCycle`). | superseded | n-701f926494, n-87f52a1ce4, n-38a5096c2a; CONTROLS row 9 |
| A4 | Repricing / rank redesign (budget, wallets, books) | many; barrier note | At a Live b every P-uniform payment is the **self-payment** `Path previous (previous b) b (9b−1)`. | Lean `Row314RankCut`, `Row314FiniteFusionObstruction`, `Row314TwoGateTransparency`, `Row314BudgetRankFusion.budget_iff`: repricing moves the Live set, never empties it. Equivalent to the step itself. | obstruction (Lean + Paper) | n-fa21929d0b, n-e176395340, n-5b1335d716 A1–A5, C1–C2 |
| A5 | Finite covers / pair descent D | @matthewhart (n-1a5bf4e843), n-462f77ed85 | D: every guarded caller has c with W(c) < W(b), c ~ b. **D ⇔ the conjecture above the landed thresholds** (Prop 1); finite cell lists leave a perfect set. | Lean `FiniteFeeTableObstruction`, `LagRuleAndFiniteCoverObstruction`, `Row224MixedObstruction.no_finite_cover`. | obstruction | n-1a5bf4e843, n-462f77ed85 |
| A6 | Pointwise funded path | ours, 12 Dec | For every Source h, a funded path B → 9B−1 with comparisons only at cheaper c ≡ 1 mod 9. | Equivalent to the open steps (standalone check). | open | n-3e45181512 |
| A7 | Meeting port at every Remaining address (current divergence chain) | @erichou (Theorem 4), @jackrichardson | 878/890 rational centres have helpers; **3 uncovered: −14/17, −142/17, 2906/5**. (L4): a centre is uncovered iff it minimises the lag potential Φ on its class, i.e. a comparison of τ(9x−1) and τ(x). | D2 (`AffineCentreCover`): at a rational centre where two orbits never meet, no finite fixed-clock cover exists; depth must grow with b. | open | n-5e7e59e437, n-ee56987184, m-8302b7afd2ed |

### B. S46 and the cover statements (17–20 Dec)

| # | route | who | residual | why hard | status | evidence |
|---|---|---|---|---|---|---|
| B1 | S46: `PowerPairedLists.joint_iff` ⇒ Gap A ∧ Gap B | @anton (msg edd805d4), @svenullrich, @jackrichardson, @bradley, @tcejvan19 | Off-door Gap B empty (Paper, audited); **on-door Gap B = an earlier-source test**: some 0 < n < 2^40 q with h(n) < h(2^40 q − 1). Given Gap A, H, J, the on-door branch carries the whole remaining difficulty. | n-fb357d45fe (Paper, leans on the unaudited Pins link); D1: a closing estimate must be a descent inside one universal residue class. | open | n-abeee89c33, n-4f3ee6818d, n-fb357d45fe, n-03f792bf27, n-c5672b139c |
| B2 | Cover H (Gap A half) | @svenullrich, @tcejvan19, ours | Every orbit class K ≠ [1] with least member M contains 3^42 p − 5 for some **1 ≤ p ≤ M/2^40**. Existence without the bound is trivial; all content is the size bound. | Lean `HitUniversal.hit_B_all_iff` (@jackrichardson): "Hit (B q) q for all q" is exactly the conjecture. CONTROLS row 39 (Dingus139): H ∧ D ⇔ every n reaches 1, for any map and constants. | open | n-9c01f2efcf, n-96c13fec28, n-ac4534c879 |
| B3 | One-family chain on (2;1,4) | @bradley (S-cover), n-32f58b725e | The 73 incidences give **Q(B_j) ⇔ ReachesOne(N_j) with N_j > B_j**: the case moves up, never down. | No descent; same shape as A4's self-payment. | open (m-dbcf7430cac6 held by @erichou) | n-32f58b725e |

### C. Affine criterion (Hart–Leen line, 15–20 Dec)

| # | route | who | residual | why hard | status | evidence |
|---|---|---|---|---|---|---|
| C1 | Affine bidirectionality criterion | @matthewhart (criterion), @uimspeedrun (Lean), @anton (steer), David Leen; our audits Pandoro194/196/197/199 | For one fixed pair, `RareOrientDyadic reachesOneBool P Q c₁ c₂ B`. Minimal form (P = 2n, Q = 2n+1): **#{n ≤ 2^k : n reaches 1, 3n+2 does not} ≤ 2^k/(k log 2)^B** for all large k, or the swapped count. Lean both ways ⇒ it is ⇔ NoNontrivialCycle ∧ NoDivergentOrbit. | Every other input (2-adic steering, 3-adic mixing, Mazur density, flux) carries to 3x−1 on negatives, where the count is 0.155–0.162 of 2^k. The missing key is **positivity / the sign of d** (or a verified range turned into density). | open | n-7d16a93faa, n-4857c029c9, n-6a1cda2286, n-e3606f461d |

### D. Cycle half (20–22 Dec)

| # | route | who | residual | why hard | status | evidence |
|---|---|---|---|---|---|---|
| D1 | Reducible cycles by return incidence | @anton (`eight_of_reducible`), ours (`no_reducible_cycle_of_rhin`), @bradley (exponents), @ryansandford | Reducible words excluded in Lean modulo `RhinTwoThree` + kernel table S < 3515. Left: **(C) irreducible, bit-stuck words**, share ≥ 1 − 10^−1025 of cycle-range necklaces. | Density 0 vs density 1: the method only sees words with a return step. | (R) Lean modulo Rhin; (C) open, no mechanism | n-0c8de0ddc4, n-57d63a50ba, n-01a5160236, n-ee56987184 |
| D2 | Incidence grammar on bit-stuck words | ours (Pandoro288) | Every incidence exclusion collapses to Lemma A for one final pair w ∼ XY^n: **D ∣ Δ(X,Y)′ ⇔ D ∣ R_w D_Y ⇔ x* ∈ ℤ** (when gcd(D, D_Y) = 1). | It *is* the integrality test (CONTROLS row 3). | obstruction (Paper) | n-01a5160236, `TwoBlockCodingIdentity` |
| D3 | Cut-state splits, many splits | ours (Pandoro292/293), Gu's identities, anton's two-occurrence bound, Terras | Target \|s′−s\| < G(Y,n) is **false** on every split of every integer orbit; G cancels, leaving **c·Δ(X,Y) = D·q**, the n = 1 divisibility. Open: joint use of the integers q over several splits. | Integrality again; a single split cannot beat it. Rational loop 187/5 has \|s′−s\| = 0.6·G; 3x+1 cycles at −5, −17 sit at equality. | obstruction (Paper + Computed) | n-eacb054db6, n-e4ad76becc, n-046244d718, n-3a1def8330 |
| D4 | m-cycles (Steiner, Simons–de Weger, Hercher) × return incidence | ours; @bradley (literature pins) | Both are "structure ⇒ small Λ ⇒ linear-forms cutoff"; together they leave **irreducible words with m ≥ 92 blocks**, still density 1. | Linear forms give only polynomial bounds on the minimum (cx-catalogue M1). | open | n-e4ad76becc, n-04300f7cad, n-1c85cdb6d0 |
| D5 | Paper 09 inverse histories, target C | @erichou | At one target, **C fails ⇔ D ∣ R_w** for the rotation at the minimum. | CONTROLS row 3 for C as well as J; the minimum identity Σ W_i = 4y/d + 2 holds in every world d. | obstruction (Paper) | n-417e0cabc9, n-a00c72b137, n-83554b2f4c |
| D6 | Cycle low-overlap alternative | @anton (n-009eec5d93, n-d72e0a7db2), our audit | "Contradict the four columns" ⇔ excluding the family; multiplicity ≤ 3 near m is **false for positive 3-integral rational {1,2} cycles**. Any closing estimate must enter through D ∣ (Böhm–Sontacchi numerator). | Integrality at primes p ∣ 2^S − 3^K. | obstruction (Paper) | n-8f1a81d93b |
| D7 | Heights / run growth (Gu; Hercher) | Gu (n-046244d718), ours | Needed: a periodic stretch longer than the peak height; Gu's h_max ≤ 10^14.8 to 10^30.8 bits beats words only on a share ≤ 2^(−10^13). | Height bounds are tower- or exponentially weak against word counts. | dead end alone | n-eacb054db6 §3 |
| D8 | Counterexample property catalogue (46 properties) | @anton's idea; ours (Pandoro182/183) | 36/46 rows world-blind; a contradiction must use **F1 the verified range, F2 integrality (denominator 1), or F3 negative drift**. Hoped target T1: denominator growth \|D\|/gcd(R_w, D) ≥ \|D\|^c for almost all primitive words. | 3x+5's cycles satisfy every world-blind row. | open | work/cx-catalogue/CATALOGUE.md |

### E. Divergence half (ATG and Tao, 20–22 Dec)

| # | route | who | residual | why hard | status | evidence |
|---|---|---|---|---|---|---|
| E1 | ATG criteria SmallLateMass / SmallExitBlocks | @anton (Lean `ATGLateStay`, `ATGExitBlock`), our critique | Both criteria ⇔ NoDivergentOrbit (Paper, elementary). Single estimate **(S): at L_k = 3·2^k, liminf_k (XN)^−1 #{(n,j): k < τ_L(n+j) < ∞} = 0**; (S) ⇒ step (Lean), converse unknown. | Must fail for an escape planted at 8; the controls separate only at an unwritten line (A_k = O(k^(−1/2−δ))). | open | m-4bc1fc26e882, n-d50059cdcd |
| E2 | ATG schedule (caps, guards, bins) | ours (Fable, n-230aa88a72; erratum by Pandoro296) | Every schedule variant is a rate condition on one density sequence. The rate-free input equivalent to the step is **liminf δ_j = 0** (δ_j: octave density of all starts exceeding L_j after step ≈ j), *not* liminf ℓ_j = 0: guarded arms would need D equidistributed mod 3^q, q ≈ 0.16 j. | Planted3 (T(n) = 2n for 3 ∣ n): D = 3ℤ, density 1/3, yet no guarded pair touches D (0 of 12288 classes). | obstruction (Paper + Computed) | n-230aa88a72 + erratum, work/p296-ellj-recheck |
| E3 | Late exceedance from Tao | @erichou (n-fee940505f), audited by ours | **NoDivergentOrbit ⇔ the late-exceedance set has lower density 0** (Paper from Tao Prop 1.11 + window lemma; Lean half (iii)⇒(i) via `positiveUnitPredecessorMass_fromMazur`). Any rate is at least as strong as the step; Tao's exponent c is far below the 1/2 the chain needs. | Rate-free density statements only restate the step. | proved equivalence (Paper + Lean half) | n-fee940505f, n-52bc8b0f79 |
| E4 | No highway | @jtsonis | **NoDivergentOrbit ⇒ ρ*(M) → 0** (log density): a necessary condition, proved from Tao; removes no-highway as an open input. Not a residual: it closes a converse. | — | proved (Paper, audited SOUND) | n-e65148a071, n-33015360be |
| E5 | No late funnels (predecessor weight) | cx-catalogue T3; Lean `PredWeightRay.uniformDecay_iff` | predWeight(z) → 0 as z → ∞ over 3 ∤ z ⇔ **NoDivergentOrbit ∧ no mass-retaining backward ray** (Lean). | One funnel holds 40% of starts over a factor 20 in height (Computed); proofs must allow plateaus. | open | work/cx-catalogue §5 |
| E6 | Almost-all orbits (Tao 2019; Gonçalves–Greenfeld–Madrid) | literature | Leaves the log-null exceptional set. | World-blind (CONTROLS row 8): holds in 3x−1, 3x+5 where Q fails. | known | CONTROLS row 8 |

## 2. anton's "two instances" (our reading, Paper)

The tracker shows one clearly: **A1/A2**, the funding grid where every tile of rows 224/303/314 × heights 1..41 + tail is
funded (each tile a family of up to millions of progressions or leaves) and only row 314 height one, guarded even h,
is left: the (3;1,4) row. For the second we see two candidates and do not know which anton meant: the ray-40 / ray-29
forests (A3, over 10^6 leaves, ending at the guarded residual and the 2-adic exit points), or the S46 reduction
(B1, ending at the on-door test; or the 878/890 centres of A7). In each, the last case is a statement equivalent to
the whole open step, so a finite count could never finish it.

## 3. Payoff: which residuals are the same case

### Proved identifications (cite the implication)

- **Within the cycle half: one statement.** D2, D3, D5 and D6 each reduce, by a written paper proof, to
  **Core I: D ∣ R_w for a positive primitive word w (2^S > 3^K), i.e. its rational cycle point is a positive integer.**
  D2 ⇒ Core I by Lemma A (n-01a5160236 §3). D3 ⇒ Core I: c·Δ = D·q is the n = 1 divisibility (n-eacb054db6 §1).
  D5 ⇔ Core I word by word (n-417e0cabc9 §3). D6 by Böhm–Sontacchi (n-8f1a81d93b). D1 and D4 restrict Core I to
  irreducible (bit-stuck) words with S ≥ 3515 and m ≥ 92; with the Lean cutoff (modulo `RhinTwoThree`) and the kernel
  table, "Core I fails for every such word" ⇔ NoNontrivialCycle.
- **Within the divergence half: one statement.** E1, E2, E3, E5 have residuals each **equivalent** (Lean or Paper) to
  **Core II: NoDivergentOrbit**, in the density form "late exceedance has lower density 0" (E3), or liminf δ_j = 0
  (E2 erratum). E1: criteria ⇔ NoDivergentOrbit (n-d50059cdcd); (S) ⇒ Core II only one way. E5 adds a second
  conjunct (no mass-retaining ray), so it implies Core II (Lean).
- **The pair-step era: one statement, and it is the conjunction.** A1, A2, A4, A5, A6, B2, C1 are each Lean- or
  paper-equivalent to NoNontrivialCycle ∧ NoDivergentOrbit (`open_steps_iff`; `hit_B_all_iff`;
  `collatz_of_affine_rare_orientation` with `open_steps_iff_power_saving`; Prop 1 of n-462f77ed85). So
  **Core III = Core I (over all words) ∧ Core II**, and every A/B/C residual is Core III in a different coordinate system.
- **Suspected, not proved:** B1 (on-door) ⇔ Core III given Gap A, H, J (n-fb357d45fe; needs the unaudited Pins link);
  A7 (three centres) ⇔ Core III at a fixed depth (only "uncovered ⇔ Φ-minimal" is claimed, n-5e7e59e437);
  B3 (N_j > B_j) moves the case up without stating an equivalence.

So the honest answer to "are they the same case in disguise?" is **yes, in two halves**: inside each half the residuals
are provably one statement; across halves no implication is known either way (NoNontrivialCycle vs NoDivergentOrbit is
standard open). Every route that ended in "one case" ended at a coordinate form of Core I, Core II or their conjunction.

*Pointer (Dingus177, 23 Dec): how the cores relate, with sources, is in n-f398b9d695 (work/d177-cores/NOTE.md).
In short: no implication either way was found in the literature; Core I is Π⁰₁ and Core II is Π⁰₂; Core II is
unchanged by finite surgery of T while Core I is not, and Core I is unchanged by a planted escape on powers of 3
while Core II is not (relative independence, paper); and the pair-step residual splits per label in Lean
(@svenullrich `StepOnSGateSplit`, n-5ebf1a3098: the steps at the label "unbounded" are Core II, at "bounded, never
reaches 1" are Core I), so Core III is each core at its own label, not only their conjunction.*

### Why each core is hard: four keys (the distinct hard cores that remain)

Each residual dies because some world or planted map satisfies every input the route used. Grouping the "why hard"
column by the control that passes the residual's test (CONTROLS rows 1, 3, 4, 8, 40):

| key | what a proof must use | control that passes every weaker test | rows |
|---|---|---|---|
| **K1 integrality** | divisibility at primes p ∣ 2^S − 3^K (denominator exactly 1) | 3x+5 cycles 187, 347 as rational 3x+1 loops 187/5, 347/5 (d_min = 5, §4) | D2–D8 |
| **K2 positivity / sign** | 2^S > 3^K, n > 0, archimedean order | 3x+1 cycles at −5, −17 (integral, D < 0; §4); 3x−1 for the Hart count | C1, D3, B2 (the size bound) |
| **K3 a rate or a point prime to 3** | a quantitative decay beyond Tao's exponent, or a divergent point with 3 ∤ a (Mazur) | planted multiples-of-3 map: a divergent orbit with late-exceedance density → 0 (§4); planted3 for guarded arms | E1–E5 |
| **K4 the step at one address** | a non-uniform, input-dependent argument at a Live caller (not a finite cover, not a repricing) | 3x−1 and 3x+5: Q fails at 37% / 25% of callers (§4), yet every 2-adic certificate transfers | A1–A7, B1, B3 |

K1 and K2 together are the cycle half (CONTROLS row 40's "two keys"); K3 is the divergence half; K4 is how the
pair-step chain hides their conjunction at one address. This sharpens the cx-catalogue's F1/F2/F3: F2 = K1;
F3 (negative drift) is needed for K3 but does not separate 3x+1 from 3x+5; F1 (the verified range) can feed K2.

**Obstruction (Paper).** Excluded grammar: any route whose residual is a statement satisfied by the rational cycles
of 3x+5 (K1), by the negative cycles of 3x+1 or the 3x−1 world (K2), by the planted multiples-of-3 map (K3), or that
transfers verbatim to 3x−1 / 3x+5 at the caller level (K4): such a route can only re-derive one of Cores I–III.
**Not excluded:** joint use of integrality across many splits or several fixed points at once (D3's open item);
denominator growth T1; a rate for late exceedance from first-passage methods; input-dependent clocks and growing
prices at Live callers; anything using the verified range quantitatively.

## 4. Controls (Computed; `controls.py`, output `controls.out`; 25 s)

Bounds fixed in advance: S ≤ 16, callers b ≤ 300,000, planted starts n ≤ 300,000.

- **C1 (Core I separates by two keys).** Over all 8,798 primitive necklaces with both letters and S ≤ 16, the least
  d ≥ 1 making w an integer cycle of 3x+d is d_min = |D|/gcd(D, R_w) (minimised over rotations). d_min = 1 for
  exactly 3 words: `01` (D = 1, the trivial cycle) and two with D < 0 (`011`, the −5 cycle; `00011110111`,
  D = −139, the −17 cycle). So integrality alone leaves the negative cycles; positivity is a separate key.
- **C2 (Core III / K4 transfers fail).** reach1(b) ≠ reach1(9b − d) for callers b ≡ 1 mod 9: 3x+1: 0 of 33,334;
  3x−1: 12,450 of 33,334 (0.3735; first b = 1, 19, 28, 64); 3x+5 (5 ∤ b): 6,688 of 26,667 (0.2508; first 28, 37, 64).
  Any argument for Q that transfers verbatim to these worlds is refuted there.
- **C3 (K3: where Mazur enters).** Planted map T'' = T except 3^j ↦ 3^(j+1), j ≥ 4: a divergent orbit exists, but
  only 54 starts below 300,000 enter it, all of the form 2^a·3^j (density → 0). So "late exceedance has density 0"
  holds there while NoDivergentOrbit fails: the equivalence E3 needs a divergent point prime to 3, which 3x+1 gives
  (T(odd) = (3n+1)/2 is prime to 3) and this map does not. This is CONTROLS row 4 applied to Core II.
- **Broken input (must be rejected).** With d mutated to 5, the 3x+5 cycle words 187 and 347 (S = 27, K = 17) give
  d_min = 5 and x* = 5R/D = 187, 347 exactly: the integrality test accepts them in world 5, as it must; at d = 1
  they fail it. `./p controls` has no kind for "residual equivalence"; these are manual row 1/3/4 checks.

Finite checks only; they illustrate the keys and prove nothing universal.

## 5. Next steps

1. Keep this table current: any new route should name which Core its residual is and which key it uses before
   computing (a one-line pre-flight next to `./p parts precheck`).
2. Thinking: D3's open item (joint use of the integers q across several splits, or several fixed points y*_Y at once)
   is the one cycle-side grammar that is not yet shown to collapse to a single split. It is the natural K1 target.
3. Thinking: E3 says any rate for late exceedance is at least the step; the open question is whether first-passage
   methods on [1, B_k] give *any* rate with exponent above 1/2 (K3).
