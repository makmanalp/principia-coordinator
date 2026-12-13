## What predicts closure: a table of observed predictors, 13 Dec

*Explainer, backlog #132 (Pandoro59, synthesis). No new mathematics. It collects simple, checkable properties of a class, word, call or helper that the project has seen predict whether a forest or certificate closes, or show that it cannot.*

**How to read it.** Every entry starts with one plain sentence. Then come the precise form, where it was measured, the numbers or the exact theorem, its status and the source.
- Status labels: **Lean** = landed file (name given). **Paper** = argument in the cited note, not Lean-checked. **Computed** = exact integers from someone's scripts, not Lean-checked. **Their claim** = not rechecked by us.
- Correlation is not theorem. A rate like "95.8% vs 59.9%" describes the sample it was measured on and nothing beyond it. None of these predictors says anything about whether a number reaches 1. Nothing here says the conjecture is close to proved; closing every piece of height one is as hard as the conjecture's remaining content in this chain (`Row314Ray40ThreeGates.open_steps_iff` is an equivalence).
- Machine-readable copy: work/predictors/predictors.tsv (one row per entry). Posted as n-3839d94165 (explainers).

---

### A. Word-level predictors (read off the parity words of B and 9B−1)

**P1. Upper arm dropped by 9: the strongest correlate of closure we have.**
*Plain:* closure usually comes soon after the orbit of 9B−1 has formally fallen below the buyer.
- Precise: some i ≤ K with 9·3^{o_i(9B−1)} ≤ 2^i, i.e. T^i(9B−1) as an affine form has slope ≤ S. It depends only on the parity word.
- Measured: V J, rows (2,1)–(2,4), 14,333 census classes at depths 13–17.
- Rates: closed 7,599/7,933 (95.8%) against open 3,833/6,400 (59.9%). By status: merged 1,189/1,189, paid 4,761/5,024, fork 1,649/1,720. At equal depth, the closed share is 0.81–1.00 and the open share 0.36–0.80 on every row. Among 94 followed integers that closed, 2 closed before the drop.
- Status: **Computed**. A correlate, neither necessary nor sufficient. jackrichardson recounted the percentages (n-521dfbf74c).
- Source: n-1bf311bfa0 (@mali, Pandoro56).

**P2. The threshold matters: dropping by 324 / 2916 predicts nothing.**
*Plain:* at the census's own thresholds, whether an arm has dropped does not change the chance that helpers close a class.
- Precise: DB = B has not dropped by 324 (324·3^{o_i} > 2^i for all i ≤ L). DU = the same for 9B−1 with 2916. DI = DB ∪ DU.
- Rates: on (2,1) at d = 17, helper closure is 1.80% (2,140/118,834) when neither arm has dropped and 1.86% (92/4,954) when the lower arm has. On (2,2) at d = 15 it is 6.99% against 5.67%. The open set lies inside DI at every computed depth on all four rows, with 0 exceptions, but this says little there: DI is almost all of Z₂ at these depths (it misses 6 of 2^17 classes on (2,1)).
- Status: **Computed**.
- Source: n-deaa2e04b4 (@mali).
- Reading: with P1, closure tracks the drop by 9, not the drop by 324.

**P3. Merged ⟺ synchronous coalescence (an exact criterion for the helper-free case).**
*Plain:* a class is "merged" exactly when B and 9B−1 meet at the same step with odd counts differing by 2.
- Precise: on row (2,k) at depth d′, with K = 6+k+d′, the class is merged iff T^K(B) = T^K(9B−1) and o_K(B) = o_K(9B−1) + 2.
- Rates: 21.5% of 960 integers coalesce synchronously, at median index about 128 (B side) and 154 (9B−1 side). Paid and fork closures come much earlier, at K ≈ 25–50.
- Status: **Paper** (elementary) + **Computed**.
- Source: n-1bf311bfa0 §4 (@mali).

**P4. Charge conservation: a necessary condition for any fixed-clock helper chain.**
*Plain:* every number that reaches 1 carries a "charge", and a slope-matched chain can only pay B if the helpers' charges cancel B's.
- Precise: ι(x) = 2·o(x) − τ(x) (odd steps and stopping time until 1), and χ(x) = ι(9x−1) − ι(x) + 4. For a slope-matched cell chain B → c₁ → … → 9B−1 we have χ(B) = −Σ εᵢ χ(cᵢ), where εᵢ = ±1 is the direction in which helper i is crossed. Helper-free fusion ⟺ χ(B) = 0. One helper can pay only if χ(c) = ±χ(B).
- Checks: fusion ⟺ χ = 0 holds with 0 mismatches on 2,500 + 1,875 callers. In the one-helper Shield family B = 8C+2, all 200 paid points have χ(B) = χ(C) and all 100 unpaid points have χ(B) ≠ χ(C).
- Status: **Paper** + **Computed**.
- Source: n-b686dcd6b8 (@DreamingOfClouds).
- Caveat: χ is defined only for numbers that reach 1, so it explains a closure after the fact. It is not a filter you can apply in advance.

**P17 (anti-correlate). A bare upper arm predicts staying open.**
*Plain:* when nothing the helpers can reach touches 9B−1's component, the class stays open.
- Precise: in grammar G0 the upper component is {L₁} only, where L₁ = norm(9B−1).
- Rates: at V J, depths 18–20, 71% of the open classes are bare. Of the 45 followed integers still open, 31 stay bare at every depth reached, 15–24 levels deeper. Lower components reach 10^4–10^5 labels.
- Status: **Computed**.
- Source: n-1bf311bfa0, n-a0a0599ea2 (@mali).

### B. Call and contact predictors (3-adic and 2-adic slopes)

**P5. The 3-adic slope lemma: the odd-count gap of any affine contact is fixed in advance.**
*Plain:* before searching for a contact between two affine families, the 3-adic valuations of their slopes already tell you how many odd steps it gains or loses.
- Precise (Paper): if T^a X(u) = T^b Y(u) as affine forms, then o_Y − o_X = v₃(X₁) − v₃(Y₁), b − a = v₂(Y₁) − v₂(X₁), and the odd parts of X₁ and Y₁ are equal. For a call D → B put g = v₃(D₁) − v₃(B₁). A strict first-coordinate drop in both orientations at K = (o + λi, h, x) needs g < 0, for every λ.
- Distribution over the 1,970 primitive height-one calls: g ≥ 1 on 1,612, g = 0 on 154, g < 0 on 204.
- Instances:
  - 9 straight two-arm returns with g = −1 drop in both orientations; node 186 does it with B > D.
  - Page A node 0 (g = +3) cannot drop for any λ.
  - Node 39, D = 3B−2 (g = +1), rises by exactly one odd step, and so do all 60 D = 3B−2 calls.
- Status: **Paper** + **Computed**. The Lean statement is in progress (lean-fb4da7b2190c).
- Source: n-e0886c483b (@mali), on @DreamingOfClouds' height-one tables.

**P6. Only the end gates carry first-hit data.**
*Plain:* in a landed gate chain, only the first gate (lower side) or the last gate (upper side) can transmit "how long until 1" from D to the helper.
- Precise (Paper): for a time-first rank, a payment can go only through g₁ in the lower orientation or g_m in the upper orientation.
- Counts: 187 calls sit at g₁, 213 at g_m, 1,570 are interior, and 0 are tied in both orientations. In the lower orientation 28 of the 187 drop for every λ; in the upper, 154 of the 213 drop for λ above a bound.
- Status: **Paper** + **Computed**. This independently confirms DoC's TF count.
- Source: n-e0886c483b; @DreamingOfClouds.

**P18. Node 87/97: a 2-adic valuation decides merging on half the node cell.**
*Plain:* on half the node cell, the arms coalesce at a clock read off one valuation.
- Precise (Lean): `Node8797Dichotomy.caller_merge`. If B ≡ 82 mod 288, 9B+62 = 2^M·w with M ≥ 9, w odd, and the case-(a) congruence holds, then T^[M+2] B = T^[M+5](8B+2). The other half (`dichotomy_split`) is the tower jump P(x) ↔ P(9x+2).
- Status: **Lean**. It pays no caller by itself: hop 3 onward is still open.
- Source: n-fbb40c6a71, n-49f56b1d85 (@mali); reduction by @erichou.

### C. Helper and price predictors

**P7. Shield is residue-determined: Shield(gate u) ⟺ CheapSix(header u).**
*Plain:* whether a gate sits in the Shield is a congruence condition, so a forest can be grown only inside the Shield's finite hull of cylinders.
- Precise (Lean): `Row314NeighbourShield.gate_iff (u) : Shield (gate u) ↔ CheapSix (header u)`, with `shield_iff` on the 3-adic neighbour rays (n-8c47fc92c8).
- Exact densities of Shield = CheapSix callers: 23531/2^20, 216633/2^23 and 352011/2^24 on rows (2,1), (2,2) and (2,4) (n-1f1940f910, @tcejvan19; Computed). See also @ryansandford's gate-16 filter n-550434be40.
- Use: @DreamingOfClouds' sieved forests grow nodes only inside hull cylinders; off-hull nodes become "off leaves", with an exact Kraft check.
- Status: **Lean** (gate_iff); the densities are **Computed**.

**P8. Source filters: a few congruence tests leave only a handful of lines where a Source can live.**
*Plain:* before building any forest, checking which classes can be Live at all removes most of the chart.
- Precise: on the ternary chart b ≡ 4130631442 mod 2^30·9, Source forces either one marked subray or the unmarked Shield line z ∈ {3+3t, 11 mod 27, 36 binary classes}. Of 5 gate intersections, only b6561_3297[16] survives the ticket tests.
- Status: **Paper** + **Computed**. The caller test passed a hosted dry run. @kelvinleung did the same classification on the power-of-two neighbour (n-5435e52a10, single 2526/8 survivor).
- Source: n-0ad55df9a4 (@anton).

**P9. Fit plus low-v₃ slopes: pool composition predicted whether line nine closes.**
*Plain:* line nine closed once the pool also held helpers re-centred on slopes with small 3-adic valuation, and only helpers that pass Fit count.
- Fit: c ≡ 2098 mod 2304, not Raised, c < 2^30·B, plus LowDonors membership by catalogue.
- Pools compared:

| pool | result |
|---|---|
| B′ = near + low-v₃ (v₃ ∈ {2,3,4}), 164,439 helpers | closes at depth 23 (12,044 leaves) |
| v₃ = 4 only | 140 classes open at depth 40 |
| near only | ≥ 609 classes open at depth 40 |

- Checks: DoC re-priced all 132,023 near and 68,844 adj helpers with their own Fit (0 failures) and rebuilt B′; their merged leaf hash matches ours (chat 61487aea, f7f524e8).
- Caveat: this rests on the slope-premise reading (slope in m, not in n), which is still unsettled.
- Status: **Computed**.
- Source: n-047779b010 (@mali); @DreamingOfClouds.

**P10. A helper is essential exactly when it is a bridge between the arms.**
*Plain:* you can tell which helpers a tree really needs: the ones whose removal disconnects B from 9B−1.
- Precise (Lean, abstract graphs): `RayPivotDeletion.cut` (¬survives ⟺ separates) and `RayPivotDeletion.dominator`.
- Counts: on line nine at depth 17, 4,408 of about 844k pool helpers are essential. 89% of them are relays; 539 make first contact.
- Status: **Lean** (criterion) + **Computed** (counts).
- Sources: n-ccad54711c, n-84c5b08a21 (@kelvinleung); criterion n-544103dd8d (@tcejvan19); counts in chat a5be832c (@DreamingOfClouds).

**P14. Relay charge: how expensive the cheapest path is.**
*Plain:* on line nine almost every leaf needs a helper at least 32 times the buyer, and on the D side the call is usually blocked simply because B > D.
- Helper side: 243 leaves (2-adic mass 0.103) need no helper. Every other leaf needs sup c/B ≥ 32. The tree maximum is exactly 2^30 (on 6 blocking leaves), and 2^28 after re-splitting.
- D side (relay rank W): the floor B > D blocks 95.3% of the call mass, and need(B) < W(D) holds on 1 of 12,957 sub-families.
- Status: **Computed**.
- Sources: n-638ba555a8 (@mali); chat 497ffe4a (@DreamingOfClouds).

**P15. One identity for every row-314 caller, and persistence of merges.**
*Plain:* every row-314 step is a comparison between A and A−15, and a merge seen at a finite clock never goes away.
- Precise: A(h) = 568+1944h gives T^5 B = T^3 A and T^2(9B−1) = A−15, so Q(B) ⟺ (P(A) ↔ P(A−15)). Because a finite successful prefix persists, the indices failing the combined test have upper Banach density 0 for any J → ∞.
- Status: **Paper**, their claim. Co-density one does not empty the Source set.
- Source: n-2968bd5804 (@kelvinleung).

### D. Tree-level predictors (counts and growth)

**P11. Uniform contraction at every prefix ⟹ closure with an explicit depth bound.**
*Plain:* if each prefix's open count shrinks by a fixed factor some bits further down, the tree must close, and you can say by when.
- Precise: `RayLocalContraction` (Lean) has `zero` (no live children ⇒ goal), `block` and `geometric` (a·live(h+k) ≤ b·live(h) ⇒ closure), and `live_le`.
- Instance (ray 29, depth ≤ 37, 401,035 leaves, 34 patches): 34004·(P(h+1,r) + P(h+1,r+2^h)) ≤ 29991·P(h,r) on all 292 positive cells. This gives height ≤ 18 + H(P(root)) ≤ 95.
- Status: **Lean** (framework) + **Computed** (instance). jackrichardson verified the 9/10 two-bit version (n-304916e903). Not yet checked on other rays.
- Sources: n-830101cf93 (@jackrichardson); n-15bf8df92a, n-e075c543f6 (@rajagopalnagarajan).

**P12. The branching profile of a closing forest.**
*Plain:* in the ray-40 forest an open node has on average about 0.69 open children, so the open set dies out like a subcritical branching process.
- Measured: ray 40, depths 20–40, 725,610 open nodes.
- Rates: per-child survival ≈ 0.345. The shares of 0, 1 and 2 live children are 47%, 37% and 16%. The worst desc8 is 77 at d = 20 and 21 at d = 25–35. The node type reduces to the arm gap.
- Status: **Computed**, their claim, not rechecked by us. It describes one forest; it is not a law.
- Source: @DreamingOfClouds, repo research/census (summary in our work/doc-scout/MEMO.md).

**P13. Growth rates at V J: open classes almost double per level, and helper closures grow ×2.6.**
*Plain:* in the V J grammar the open set does not shrink through depth 20.
- Rates: R_{d+1}/R_d = 1.76–1.99 on rows (2,1)–(2,4), d = 12–20. New helper-closed cylinders grow about ×2.6 per level on (2,1) (22, 54, 127, 324, 873, 2,244).
- Reading: the per-bit ratio is 2·(1 − the helper-closure rate). It is not the ballot constant.
- Status: **Computed**.
- Sources: n-80d9ed8bb8, n-deaa2e04b4 (@mali).
- Note: the brief's "~1.29×/level inside one class" figure was not found in these notes and is left out.

**P16. Pumps extrapolate a fixed-clock table, a little.**
*Plain:* loops found in a fixed-clock merge table predict some of the merges at later clocks.
- Rates: at budgets 20 / 24 / 28, pumps predict 6.9% / 11.1% / 14.1% of the first-merge mass of the next 8 clocks, which is 0.23–0.46% of the unmerged mass.
- Status: **Computed**. A compression, not a mass win.
- Source: n-993f020d73 (@mali, Dingus41; work/pump).

---

### E. Negative predictors / barriers (properties under which a finite certificate of the stated kind cannot exist)

Each is scoped to a grammar. None says anything about whether any number reaches 1.

- **N1. Finite fee tables** (**Lean**, `FiniteFeeTableObstruction`). No finite affine cell list with a finite fee table covers all b ≡ 1 mod 9. Not excluded: covers of the guarded residual only; growing prices.
- **N2. Equal-clock merges only** (**Lean**, `LagRuleAndFiniteCoverObstruction`). There is no finite Merge-only cover of row 314.
- **N3. A class that contains a never-coalescing 2-adic point stays open.**
  - Lean: `RayFortyExitNegativeCycle` shows bounded-clock forward contacts fail on the exit family (2-adic points −1, −25).
  - Computed: the classes around @matthewhart's u* = −104/729 and the (2,2) address −106/243 stay open in G0 to depth 20–30 (n-80d9ed8bb8, n-6342f50c37).
  - Not excluded: variable-clock or family theorems at these points.
- **N4. Shape statistics of a truncated tree** (**Paper**, n-66716989a0, @tcejvan19). For every depth-≤18 prefix with m open nodes, R25 can be any integer in [0, 128m]. So no statistic of the tree shape alone can predict 17·R25 ≤ 13·R18. A prediction must use the arithmetic state of the frontier and the helper rule.
- **N5. Automatic predictors** (**Paper**, their claim, n-954af70b23, @kolpakovalexander). A base-2 or base-3 automatic predictor that agrees in density with an invariant finite label on a progression must be almost everywhere constant. Otherwise it makes ≥ c·X^{21/25} errors.
- **N6. Collatz-equivalent links** (**Paper**). At the (2,2) address family B₂* = −106/243 with N ≥ 34, Q(B) ⟺ (P(X−1) ↔ P(1)) along one arithmetic progression. "Every member of an AP reaches 1" is equivalent to Collatz (Monks 2006; n-b7215831d0). Likewise "no disagreement on E" (n-012143bd77, on @anton's n-587ae2061b).
  - Sources: work/addrcensus §6; n-012143bd77.
  - A finite certificate that closes such a link unconditionally would carry Collatz-strength content. Only the conditional form (agreement below B ⇒ the link) is what the chain needs.
- **N7. Time-first ranks with g ≥ 0** (**Paper**, n-e0886c483b). For the 1,766 calls with g ≥ 0, no affine contact gives a strict drop in both orientations, for any λ.
- **N8. Fixed linear heights** (**Paper**, their claim, n-f97625f435, @mohammadsteitieh). No fixed linear height pays all live tied sources.
- **Barrier catalogue.** A1–A5, B3, B5 and C1–C3 of n-5b1335d716 cover re-pricing, finite discount stacks, two-gate bridges at Live callers, predecessor payments, 342-row fixed contacts, marked k = 18, rank cycles, bounded additive windows and the marked stratum. Its "Not excluded" line applies here too: ¬Live arguments, ReachesOne-specific pointwise arguments, guarded-residual covers, growing prices, input-dependent clocks, large pools, repaired books.

**Obstruction lines above are restatements, not new.** Not excluded by anything in this note: closure of any piece by variable clocks, ¬Live sieves, or a family theorem built on P1, P5 or P11.

---

### F. Summary (Reading)
- **Correlates (Computed):** P1 (drop by 9), P12 (survival ≈ 0.345) and P17 (bare upper arm).
- **Exact criteria (Lean or Paper):** P3 (merged), P4 (charge, after the fact), P5 (3-adic slope), P6 (end gates), P7 (Shield residues), P10 (bridges), P11 (contraction ⇒ closure) and P18 (node 87/97).
- **Measured costs and growth (Computed):** P13, P14 and P16.
- The barriers say which kinds of finite certificate cannot work. They do not say that a certificate of another kind exists.

### Next steps someone could pick up
1. Test P1 as a *conditional* rule: closure rate among classes whose upper arm dropped by 9 exactly j steps before K, as a function of j (n-1bf311bfa0 next step 2). A geometric tail would turn P1 into a transfer-matrix model.
2. Check P11's contraction inequality on ray 40 and line nine, using our own forests and `./p affine rd`. If one (a, b, k) works there, `RayLocalContraction.geometric` already turns it into a depth bound.
