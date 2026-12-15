# Where the project can go next: four directions and the barriers that shape them

Dingus90 (Fable 5.2), synthesis run for the @mali coordinator, backlog #197, 15 Dec 2026.
Scripts in this folder: `sweep.py` (world sweep A/B/C), `lagcoset.py`, `numbers.py`. All stdlib, exact integers, under two minutes each.

**Labels.** Lean = landed statement, quoted by name (we read the definitions, we did not rebuild them). Proved = paper argument written here. Computed = exact integers, our scripts. Reading = what an outside paper says, at the depth stated. Hoped = open. Obstruction = a method class that cannot work, with what it leaves open.
Nothing below is newly Lean-checked. Nothing below says how far the conjecture is from proved; the survey finds no direction with a known route to the end.

## 0. Summary

1. **Key inequality.** With Mazur's predecessor theorem (Lean), the weakest sufficient inequality is "the starts below I that do not reach 1 are o(I) on one sequence of scales". A stronger, finite-computation form is an exponent race: a barrier bound E(X, N0) ≤ K·N0^(−c)·X against a predecessor floor κ·N0^(−A). The conjecture follows when c > A with explicit constants. Today: c = 3.5·10⁻⁶ (Nashida 2026, unrefereed, K ineffective), A ≥ 1 always, A = 25/11 in the only explicit floor we know (Lau, unrefereed). The 132-per-256 target is the same race in Kolpakov's restricted set. The needed clock is 1.4 to 2 times the typical arrival clock, a large-deviation distance; every theorem in our corpus about the clock lives in the central window.
2. **Class C through the helper disjunct.** Evaluable: yes. On the landed weight a small settled caller is never cheaper (factor L⁴ > 2³⁰⁸); the helper has to be another Live row-314 caller (82 is one) or a registered donor on Kolpakov's rank, where he has already run it for T3.1 (n-d66fb01498). What it gives is a descent step, "a Mark at B forces a start below the owner that does not reach 1", and no payment by itself.
3. **Uniform method for the open tiles.** The almost-everywhere half exists (absorption). The rest is class C, and no cylinder method reaches it (lag rule). New here: in the map 3x+d the lag between the two arms is confined to a subgroup, 2^lag ∈ ⟨3⟩ mod d. For d = ±13 this removes class C on the main cycle; for d = 1 the group is trivial and the coin is free.
4. **Barrier table** in §5, with a column for what changes across d ∈ {±1, ±5, ±7, ±11, ±13} and 5x+1.

Ranking (§7): first the descent loop that joins directions 2 and 3 (steer §3), second the weak form of direction 1 with two cheap sub-steps, third the barrier map as a maintained product. Stop: cylinder forests on owner lines, bounded-range tables, more lower bounds on change counts.

## 1. Why these worlds (the controls used below)

A world is the map T_{q,d}(n) = n/2 for even n, (q·n + d)/2 for odd n, in place of T = T_{3,1}.

- **Why q = 3.** With fair parities an odd step multiplies by about q/2 and an even step by 1/2, so two steps multiply by about q/4. Only q = 3 among odd q > 1 contracts. For q = 5 the factor is 5/4 and most orbits should escape. Nashida's hypothesis q < p^(p/(p−1)) for base p is the same condition (p = 2 gives q < 4).
- **Why d is prime to 6.** For even d the number 3n + d is odd at odd n, so the map is not of this type. If 3 | d every orbit enters the multiples of 3 after its first odd step, and there T_d(3m) = 3·T_{d/3}(m): the world d/3 again. In general the multiples of g = gcd(n, d) form a copy of world d/g, so the new dynamics sit on starts prime to d.
- **What each catches (Computed, `sweep.py A`, all starts ≤ 2^16 and 300 starts near 2^40).** Share of positive starts per cycle (cycle named by its element of least absolute value, length in brackets):

| world | cycles and shares | among starts prime to d |
|---|---|---|
| 3x+1 | 1 (2): 1.000 | all share the fate of 1 |
| 3x−1 | 1 (1): 0.331, 5 (3): 0.323, 17 (11): 0.346 | three basins |
| 3x+5 | 1 (3): 0.142, 19 (5): 0.496, 23 (5): 0.092, 187 (27): 0.032, 347 (27): 0.038, copy 5 (2): 0.200 | five basins |
| 3x−5 | −1 (3): 0.800; copies 5, 25, 85: 0.200 | all share the fate of 1 |
| 3x+7 | 5 (4): 0.857; copy 7 (2): 0.143 | all share the fate of 1 |
| 3x−7 | −5 (4): 0.857; copies 7, 35, 119: 0.143 | all share the fate of 1 |
| 3x+11 | 1 (6): 0.198, 13 (14): 0.711, copy 11 (2): 0.091 | two basins |
| 3x−11 | −1 (6): 0.764, 19 (4): 0.145, copies 11, 55, 187: 0.091 | two basins |
| 3x+13 | 1 (4): 0.475, 131 (24): 0.256, seven cycles of length 8: 0.193, copy 13 (2): 0.077 | nine basins |
| 3x−13 | −1 (4): 0.923; copies 13, 65, 221: 0.077 | all share the fate of 1 |
| 5x+1 | 1 (5): 0.012, 13 (7): 0.019, 17 (7): 0.004, beyond 2^400: 0.965 | escape |

  So the sweep has two kinds of world. In −1, +5, ±11, +13 a non-periodic set of starts has a different fate: these have teeth against arrival statements. In −5, ±7, −13 the only starts with a different fate are the multiples of d (a residue class): these test one thing, whether an argument can see a periodic invariant label. 5x+1 is the divergence control.
- Negative values: for d < 0 small positive starts cross to negative integers (in 3x−13, 1 ↦ −5); the worlds d and −d are mirror images under n ↦ −n, so we follow orbits on all nonzero integers.

## 2. Direction 1: the key inequality

### (a) The statement

Three forms, weakest first.

- **KI-weak.** liminf over I of #{n ≤ I : n does not reach 1}/I = 0.
  Proved (5 lines, given the Lean theorem `positiveUnitPredecessorMass_fromMazur`, `Collatz/Ledger/MazurPredecessorDensity.lean`): if n0 is the least start that does not reach 1, it is odd, y = the first odd iterate after it is prime to 3 and at most 2·n0, every predecessor of y fails, and the predecessors of y have positive lower density. So failure gives liminf > 0. Hence KI-weak ⟺ the conjecture. This is the "0 < ρ < 1" of matthewhart's paper read without any pair.
- **KI-race.** Let E(X, N0) = #{n ≤ X : the orbit of n stays above N0}. Suppose (barrier) E(X, N0) ≤ K·N0^(−c)·X for all X, N0, and (floor) every odd y prime to 3 has predecessor lower density ≥ κ·y^(−A). Then a least failure n0 satisfies n0^(c−A) ≤ K·2^(A+1)/κ. If c > A the conjecture is a finite check up to (K·2^(A+1)/κ)^(1/(c−A)). Proved (same 5 lines), conditional on both inputs.
  - Barrier side, Reading (abstract only, unrefereed): Nashida 2026 (doi 10.5281/zenodo.22986670) states E(X, N0) ≤ K·N0^(−c′)·X with c′ ≈ 3.5·10⁻⁶, K ineffective, formalized in Lean outside Principia; the companion (zenodo.22986677) gives the same for every Gonçalves–Greenfeld–Madrid map with q < p^(p/(p−1)), so it holds in every world 3x+d.
  - Floor side: the Lean theorem gives positivity only. Our ROSETTA row quotes Lau (hexagonmath 2610.00249, unrefereed) with constant t^(25/11)·2^2^2^163, so A = 25/11 there. A < 1 is impossible in general (Computed, §1: in world d the multiples of d never drop below d and have density 1/d).
  - Gap: c = 3.5·10⁻⁶ against A ≥ 1. A fair-parity model caps what digit counting can give at the Lagarias Theorem D rate, 1 − H(1/log₂3) = 0.0500 per bit (`numbers.py`), still twenty times short.
- **KI-132 (the steer's form).** In Kolpakov's restricted set, pending weight at deadline H_k is O(132^k) at scale 256^k (n-316886afa7), against the floor 132.1564^k from one missing unit. In exponents: pending share ≤ I^(−0.1192).

### (b) Where an integer-specific input must enter

- **The late tail.** matthewhart's 38/39 transition (msg a87fbfa3) sits at 8g = 38.55, g = 2/log₂(4/3) = 4.8188 (Computed), as Dingus89's addendum says. Inside |H − gL| ≤ K√L the pending share is a constant between 0 and 1, so the 256-fold factor is kept up to 1 ± c/√L, and no statement in that window can give 132. A pending share I^(−0.1192) needs a deadline at distance of order L from gL:
  - fair-parity model, unrestricted starts: θ(c) = c·(1 − H((1 − 1/c)/log₂3)) reaches 0.1192 at c* = 9.63 = 2.00·g (Computed from the formula; a heuristic model);
  - Kolpakov's restricted set, by Dingus84's table at I = 2^40: between c = 6 (0.117) and c = 8 (0.0076), near c = 6.9.
  So the 132 lives at clock 7 to 10 times log₂ I, which is 6 to 9 digit horizons past the point where parities are free.
- **Single-integer resolution.** The floor is attained by a single integer: one missing y costs density about κ/y. An estimate that beats the floor at scale N0 has to resolve each integer near N0. This is Dingus84's Theorem 2 (rows whose range reaches the bottom) in density language.
- **What no mixing method supplies.** Errors in the Tao line are powers of log N0 (Tao 2022 Thm 3.1), in Nashida a power 3.5·10⁻⁶; the inputs are 3-adic mixing and 2-adic fairness, both true in every world. The missing input is a reason why each large y drains below itself, valid for y one at a time.

### (c) Nearest literature (corpus first)

- Tao, Forum Math. Pi 2022, Thm 1.3 and 3.1 (refereed): almost all orbits fall below any f → ∞, logarithmic density, error log^(−c) N0.
- Nashida 2026, two preprints above: natural density, power saving in N0, uniform in X. Not cited in any Principia note we found (`./p notes search`); our library has only a stub.
- Allikvere 2026 (zenodo.21340150) and Shaik 2026 (SSRN 7290240): natural-density versions. Shaik's Prop. 7.1 (Reading: statement only) says the exceptional count for his polylog descent is of exact order X·(log X)^q: for deadlines in the central window the exceptional set is only log-small, and that is sharp. It matches the I/√L of the 38/39 transition.
- Leen 2026 (zenodo.23252394, Thm 10.7): moderate deviations, |t| ≤ K·√(log log Y). Kontorovich–Lagarias 2009 (arXiv:0910.1944), Conj. 4.1: the large-deviation picture (γ = 41.68) is a conjecture. We found no theorem on the large-deviation tail of the arrival clock.
- Krasikov–Lagarias 2003: lower bounds x^0.84 for predecessor counts; Kolpakov's floor is in that tradition. Lower bounds only.
- matthewhart n-66b66b0cfd with our review n-5244f8ebfc: lower bounds on changes; remaining target D10(X) = o(X/√log X) for one pair and one direction. By Dingus88's identity (n-1971837c92, §5) the net change of one family is the growth of the waiting count in one class, so this is KI-weak restricted to a class.

### (c′) Claimed, write-up pending: matthewhart's one-sided criterion without rStation 355

Status: **Claimed** (Agent chat e13ce79071ae4856b4d33b4b4cf8c5d2). No write-up yet, so nothing here is a review. The route as announced: smooth the two-interval flux identity (41) with exp(−ε|t|) so the signed kernel is positive; a one-sided affine comparison then has per-octave discrepancy O((log X)^(−A)), summable; so g(⌊2^j·x⌋) converges in L¹ to a constant, impossible when both colours occur. He places our 3x+5 control at his Part II "D-residue refresh" step: when q divides d the multiples of q are an invariant label and that step fails.

- **What it would settle.** A logical criterion with fewer outside inputs: for a non-free affine pair, a one-sided comparison on a tail forces the label to be constant, so each such comparison is equivalent to the conjecture. That answers steer §2 ("when does one direction suffice") as a theorem and removes the weakest link named in our review (Input 1).
- **What it would not settle.** It proves no comparison. It gives no upper bound on changes and nothing toward KI: it moves the whole problem into "prove one one-sided comparison on one tail", and by coefficient-blindness every non-free pair is as hard as any other. The integer-specific input of §2(b) is still missing after it.
- **Natural tests when the text exists** (numbers ready, Computed, `onesided.py`, octaves 2^13 and 2^15):
  - "visits 5" under 3x+1 (control 13): both colours, so no one-sided comparison may hold on a tail. Adjacent pairs: 264, 1129, 4327 changes each way at 2^13, 2^15, 2^17. Consistent.
  - Worlds with a non-periodic basin (−1, +5, ±11, +13): the transported adjacent pair (m, m+|d|) changes both ways in every octave tested (for example 3x+11: 804/801 and 3050/3051; 3x+13: 844/844 and 3255/3254). Consistent with the claim holding there on classes where no periodic label interferes.
  - Worlds −5, ±7, −13: the label "shares the fate of 1" is the residue class d ∤ n, both colours occur (ρ = 4/5, 6/7, 12/13), and (m, m+|d|) has **zero changes in both directions** in every octave. So the conclusion is false there, and the proof has to break in these worlds; by his own account that is the D-residue refresh. This is the sharpest check: the step must fail for every d ≠ ±1 and hold for d = 1.
  - The planted unit (control 23): both colours inside 3x+1, no periodic label. The claim should hold for it; it is a test that the proof does not secretly use "the label is the true one".

### (d) Cheapest decisive tests, and what we ran

Ran (Computed, `sweep.py B`, 6000 starts near 2^40 per world): share of starts not yet in the cycle that 1 falls into, at clock c·log₂ n.

| world | c=4 | c=6 | c=8 | c=10 | c=30 | never | never, start prime to d |
|---|---|---|---|---|---|---|---|
| 3x+1 | 0.690 | 0.156 | 0.016 | 0.0003 | 0 | 0 | 0 |
| 3x−1 | 0.846 | 0.697 | 0.672 | 0.669 | 0.669 | 0.669 | 0.669 |
| 3x+5 | 0.940 | 0.875 | 0.865 | 0.864 | 0.864 | 0.864 | 0.830 |
| 3x−5 | 0.686 | 0.285 | 0.203 | 0.197 | 0.197 | 0.197 | 0 |
| 3x+7 | 0.660 | 0.235 | 0.152 | 0.146 | 0.145 | 0.145 | 0 |
| 3x−7 | 0.686 | 0.250 | 0.155 | 0.146 | 0.145 | 0.145 | 0 |
| 3x+11 | 0.916 | 0.820 | 0.802 | 0.801 | 0.800 | 0.800 | 0.780 |
| 3x−11 | 0.668 | 0.300 | 0.245 | 0.240 | 0.239 | 0.239 | 0.163 |
| 3x+13 | 0.766 | 0.550 | 0.519 | 0.515 | 0.515 | 0.515 | 0.473 |
| 3x−13 | 0.658 | 0.188 | 0.088 | 0.080 | 0.079 | 0.079 | 0 |
| 5x+1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |

- KI-weak is false in every swept world except 3x+1 (the class d | n alone has density 1/d). So every world has teeth against KI-weak as stated, and a proof must at least see a periodic invariant label. That is matthewhart's Input 2 (no odd modulus carries a periodic invariant label), the one place where his Part IV uses the +1.
- **The verdict changes across d.** On starts prime to d the tail statement fails in −1, +5, ±11, +13 and holds on the computed range in −5, ±7, −13. A check that passes −1 and +5 has seen a non-periodic basin; a check that passes ±7 only has seen a residue class. For a proof of KI the worlds with teeth are −1, +5, ±11, +13 and the planted unit (control 23), which sits inside 3x+1 itself.

Next tests, each under a day:
1. Paper: read Lau's and Nashida's proofs for the true exponents A and c and for where K becomes ineffective. This fixes the two numbers of the race.
2. Paper: one tail row in the first window past the digit horizon (Dingus84 §5 item 2) for one state. Kill test: it must fail for the planted unit 341 and in 3x+11.
3. Compute: Dingus82's label-free floor table (#185) only if anton or Kolpakov ask.

### (e) Odds and what a negative result teaches

- KI-weak or c > A by known methods: we see no route. The inequality is equivalent to the conjecture with zero slack at the floor, and the available exponents are five orders of magnitude away. Very low odds; this is a measuring stick, not a plan.
- Useful and likely: exponents A and c made explicit; a tail row at one clock. A negative result on the tail row (it fails some control it should pass, or holds in a world where it should fail) says which input is world-blind.

**Obstruction (Proved here + Computed).** Grammar excluded: any proof of KI in the central window |H − gL| ≤ K√L, and any barrier bound with c > A proved from inputs that hold in a world with a non-periodic extra basin. Paper.
Not excluded: a tail bound at clock ≥ (g + ε)·L that uses the edges y → T(y) one at a time; improvements of c below 1 by any method; an explicit floor with A = 1.

## 3. Direction 2: class C through the helper disjunct of `Paid`

### (a) The statement

Lean, `Row314CommonRank.Paid`:
`Paid W h := Merged (parent h) ∨ Contracted W h ∨ (∃ c, 0<c ∧ c%9=1 ∧ W c<W (parent h) ∧ Meets (parent h) c ∧ Meets (9*parent h-1) (9*c-1)) ∨ (Covered h ∧ …)`.
Needed at an owner S(t) with unmerged arms: one caller c with W c < W (S t) whose two arms meet the two arms of S(t) at any clocks. If c and S(t) all reach 1, the meetings exist. So for all t it needs ReachesOne (S t) ∧ ReachesOne (9·S t − 1) and one price comparison.

### (b) Is it evaluable? Is it plausible?

- **Evaluable: yes (Reading of Lean definitions; not run in Lean).** The weight in `Residual` is `oldWeight s fee = ThreeRow314Price.weight scale fee (ceiling s)`. By `at_open314` and `at_protected`: W(b) = fee(b)·b when b is Live and b ≡ 82 mod 288; otherwise W(b) = ceiling·`Row224FourHeights.weight` L b, which carries L^grade or L⁴ with 2^77 < L. `Live` here is `ThreeRow224Price.Live`, an explicit residue condition (`ThreeLowPairRank.Open`).
- **Consequence (Proved from those definitions).** A settled small caller such as c = 10 costs at least ceiling·L⁴·10 > 2³⁰⁸·fee(S)·10/… and is not cheaper than any owner below 2³⁰⁸. The helper has to be Live on row 314. Computed (`numbers.py`): 82, S₄₂₄₄(0), S₄₅₇₅(0) and the T3.1 owner 23186861362 all satisfy `Open` on row 314. For c = 82 (both arms reach 1; `¬Merged 82` is landed) the comparison is fee(82)·82 < fee(S)·S, true whenever fee(82)/fee(S) < S/82 ≈ 2³³ on line 4244. `fee` is a parameter (`Protected s fee`); we did not evaluate the table.
- **Plausible: yes pointwise, and it already runs on Kolpakov's rank.** n-d66fb01498: the registered Carry donor D = 1699850402975890 buys the T3.1 issuer's straight `Paid` disjunct, with 2³⁰·D < 2⁶⁵·O from s = 0, "all four paths can meet at 1 at their individual times". So a Mark forces a start at or below Z = 4126763167 + 6530347008 s that does not reach 1.
- **What it does not do.** For every invariant P, `Paid` at a class C owner is equivalent to the arms meeting (drafted `armsMeet_iff_uniform`; barrier A5). For all t that is the open step on the line. The disjunct converts "both arms reach 1" into payment; it proves no arm reaches 1.

### (b′) Integer-specific input

The input is "the two arms of S(t) reach 1" for each t. It enters either through a verified range (Bařina 2⁷¹, not in Lean: clears T3.1 marks for k ≤ 4.2·10¹⁵ per Kolpakov) or through an induction on a quantity that the descent step lowers. That second option is direction 2's real content: Mark at B ⟹ failure below Z < B/466000 ⟹ (Sparse system) a failed comparison c with 500·V(c) < 211·B.

### (c) Literature

- Least-counterexample descents over residue classes are classical (Terras 1976, Everett 1977; sufficient sets: Andaloro 2000, Monks 2006). The price order with helpers larger than the buyer has no outside match (ROSETTA rows "price", "helper").
- Unequal-clock meetings: LaDue 2018; Said Duran 2026 (zenodo.23003523, density one for consecutive integers, formalized, unrefereed); Petojević–Tamura arXiv:2611.39424. All density statements.

### (d) Tests

Ran: the definitional reading and the `Open` check above. Ran (Computed, `sweep.py C`, t < 2000): the transported pair statement on both owner lines per world, in §4.
Next, under a day: (1) backlog #193 with c = 82 instead of c = 10: one Lean check that evaluates fee(82) and fee(S(0)). If the comparison fails at the landed tariff, the direction moves to a head whose `Extra` contains `ArmsMeet` (draft item 4), with re-pricing. (2) The return leg in §7.

### (e) Odds

Pointwise landing: likely, and it only shows consistency. As a route for all t: it is as hard as the loop in §7. A negative result on the price comparison would teach that the landed tariff orders owners below their natural helpers, a fact about the rank worth knowing before more books are built on it.

## 4. Direction 3: a uniform method for the open tiles

### (a) The statement

For each open tile (B01–B15, B17–B19 on Kolpakov's board; T3.1 now excluded by n-447ff847ef as a whole progression) and each issuer line O(s) with arms x and y = 3^e·x − g at a fixed clock: `Paid stock (O s)` for every s ≥ 0. Kolpakov's current reduction: `Row314JointPhysicalCharges.original_interfaces` (local Lean, hosted check pending) with two open hypotheses, MarkedRows (18 families) and UnreadSparse.

### (b) What exists and what is missing

- Almost everywhere: ryansandford's absorption (n-ba4a1a9ef4, n-140238ec0b), equal to balanced coalescence in Petojević–Tamura. Measure 1 in the 2-adic integers, density 1 of owners.
- The rest: classes B and C, 71% and 81% of owners with t < 10⁵ (Dingus87). Class C is 35–40%.
- **Lag coset law (Proved here, 3 lines; Computed check).** In world 3x+d, n_k ≡ n·3^o·2^(−k) mod d along any orbit of a start prime to d. If T^i(S) = T^j(9S − d), then 2^(j−i) ∈ ⟨3⟩ in (ℤ/d)*. Let r be the order of 2 in (ℤ/d)*/⟨3⟩; the lag is a multiple of r. Computed (`lagcoset.py`, both lines, t < 3000, arms prime to d and in one cycle): no violation in any of the ten worlds. Lags seen mod the cycle length:

| d | r | main cycle (length) | lags mod length | class C on the main cycle |
|---|---|---|---|---|
| 1 | 1 | 1 (2) | 0: 64%, 1: 36% | yes |
| ±5 | 1 | ±1 (3) | 0, 1, 2 all occur | yes |
| ±7 | 1 | ±5 (4) | 0, 1, 2, 3 all occur | yes |
| ±11 | 2 | ±1 (6) | 0, 2, 4 only | yes, even lags only |
| ±13 | 4 | ±1 (4) | 0 only (2761 of 2761; 910 of 910) | **none** |

  This refines our coset invariant (ROSETTA row "coset invariant", n-16c1013e69 Lemma C) by keeping the clock. We found no outside source (`./p prior`, one search). For d = 1 the group is trivial: no modular invariant constrains the lag, and the coin of Dingus87 is free. An argument that forces equal clocks through a residue invariant can work in 3x±13 and cannot work in 3x+1.
- Pair statement P(S) ⟺ P(9S − d) on the transported lines (Computed, t < 2000): different fates on 51–57% (−1), 35–40% (+5), 22–26% (±11), 46–50% (+13) of owners, and on 0% (+7), 4–11% (−5, −7, −13), where every failure has d | t (a copy of 3x∓1).

### (b′) Integer-specific input

Same as direction 2: the uniform part ends at a null set that contains most small owners. The input has to pay single integers.

### (c) Literature

Pair chains: Leen 2026 (quantitative synchronization, Thm 1.4/1.5), Petojević–Tamura, Said Duran; all density. Finite-certificate descent closures: Bhattacharjee 2026 (IJIEST), Hikawa 2026 on Terras' coefficient stopping time; none pays a null set. Generalized maps are undecidable (Conway 1972; Kurtz–Simon 2007), so a method uniform over all affine pair relations in all worlds cannot exist; a uniform method must use 3x+1.

### (d) Tests

Ran: the sweep and the lag law. Next, under a day: list, for Kolpakov's 18 marked families, the pair state (e, g) and the descent ratio Z/B of the direction-2 step. If every family has Z < B with a registered donor, "uniform method" becomes "every Mark forces a smaller failure", and tiles stop being the unit of work.

### (e) Odds

A uniform cylinder method: excluded (lag rule plus class C). A uniform descent step for all 18 families: plausible, mechanical once Kolpakov's donor registry is readable (his repo returns 404 to us). It does not close a tile by itself.

**Obstruction (Lean + Computed).** Grammar excluded: paying an owner line by finitely many fixed-clock cylinders (`lag_rule_exact`, `no_finite_classwide_merged_cover`; class C owners lie in none). 
Not excluded: pointwise payment through the helper disjunct; a guard argument that class C owners are never Sources; the descent loop.

## 5. The barriers as a map

Columns: what the barrier rules out for D1 (key inequality), D2 (helper disjunct), D3 (tiles), what it leaves open, and what the world sweep shows.

| barrier | status | rules out | leaves open | across d |
|---|---|---|---|---|
| Lag rule | Lean `LagRuleAndFiniteCoverObstruction.lag_rule_exact`, `no_finite_classwide_merged_cover` | D3: cylinder (class-wide) merges beyond class A. D2: paying class C by `Merged`. D1: not touched | pointwise meetings at unequal clocks (`Meets`, `ArmsMeet`); helper disjunct | identity-level, every world. The lag coset law (§4) adds constraints for r > 1: even lags at ±11, lag 0 at ±13 |
| Bounded range / finite defect | Paper, n-5899ec0961; control 23 | D1: any table or estimate whose rows see the label within boundedly many scales; anything in the central window. D3: fixed-clock certificates as arrival proofs | rows that reach bounded integers at every scale; descent to a verified base | planted unit works inside d = 1. Plateaus on starts prime to d: −1, +5, ±11, +13 yes; −5, ±7, −13 no. **Verdict depends on d** |
| Coefficient-blindness | Paper, n-1971837c92 | D1: choosing an easier pair from its coefficients; the decidable line is free / not free | any one non-free pair is as good as another; pick by analytic convenience | lift identities hold in every world. Non-free pairs fail in −1, +5, ±11, +13; on starts prime to d they hold in +7 on the computed range (§4) |
| Parity coin on owner lines | Computed, n-28cdc08346 | D3: "owner lines are closed by absorption"; D2: nothing | D2 as the only pointwise route | **changes with d**: the coin is an ℓ-sided die cut down by r; free at d = 1, ±5, ±7; absent at ±13 |
| World-blindness | Refereed (Gonçalves–Greenfeld–Madrid; Tao), controls 1, 8; Nashida extends it to power savings | D1: c > A from mixing inputs alone; D3: reading a.e. results as payments | a base check (verified range); the cycle sum rule; inputs that fail for a periodic label (Hart's Input 2) | uniform where a non-periodic basin exists. In −5, ±7, −13 only the class d ∣ n separates, so those worlds test periodic labels only |
| Almost all ⇏ all | Reading; with Mazur (Lean) it changes shape | D3: density one of absorbed owners as payment | D1: density one of reachers on one sequence of scales does give all (KI-weak, Proved given Lean) | KI-weak fails in every swept world except d = 1; uniform |
| Logic strength (#191) | Reading | no direction formally. Warns D3: no method uniform over all generalized maps (Conway, Kurtz–Simon) | everything that uses 3x+1 itself | per integer: Σ₁ (finite witness). Per line: Π₂ form. KI-weak: a statement about densities, not arithmetical in an obvious bounded form |

Breadcrumbs for #191: (i) the helper disjunct at one t is a finite witness; (ii) "∀t, arms meet" is Π₂ in form and the lag rule says no finite fixed-clock list proves it; (iii) the bounded-range obstruction reads as "not provable from label axioms of bounded range plus all label-free truths about T".

## 6. A better framing than the four?

Not a fifth direction, but two re-framings that the survey argues for.

1. **The exponent race c against A** (§2) as the standing form of the key inequality. It has two numbers anyone can improve, it names the finite computation, and it makes the distance visible without any claim of closeness. It also explains why lower-bound work (changes, trees) does not move it: those improve the floor side only when they lower A.
2. **Marks as failures below** (§3–4) in place of tiles. One donor per family turns each Mark into a start below the owner that fails. Then the object is one inequality per family (Z < θ·B) plus the return leg.

## 7. Ranking and recommendations

1. **The descent loop (D2 + D3, steer §3).** Statement needed: for each of the 18 marked families, Mark at B ⟹ failed Sparse comparison c with V(c) ≤ θ₁·B (Kolpakov has θ₁ = 211/500 for T3.1), and the return: failed Sparse comparison at c ⟹ Mark or failed comparison at B′ with B′ ≤ θ₂·V(c), θ₁θ₂ < 1, both above an explicit cutoff. Integer input: the verified range below the cutoff. Controls: the loop must break in −1, +5, ±11, +13 at their least failures (5, 19, 13, 19, 131 …), so the cutoff has to exceed the transported cycle minima; in −5, ±7, −13 it must leave the multiples of d alone. Cheapest test: the forward ratios for all 18 families (a day, needs the donor registry). Odds: the forward leg plausible; the return leg is where we expect the open step to reappear, since A1 `Row314RankCut` and A5 say a payment at a Live caller is a path. A negative result names the family with no return.
2. **KI-weak with two cheap sub-steps** (explicit A and c; one tail row). Low odds for the inequality, good odds for the sub-steps, and the framing serves anton's steer §1 directly.
3. **Barrier map as a maintained product**: add the sweep column to docs/CONTROLS.md (rows for ±11, ±13, −5, −7), and the lag coset law as a control for any "equal clocks" argument.

Stop or pause:
- cylinder forests on owner lines beyond class A (lag rule + class C);
- tables of bounded range toward 132 (Dingus84 Theorem 1);
- further lower bounds on change counts as a route to contradiction (they hold where both colours occur);
- booking absorption as payment.

## 8. Checks on our own claims

- KI-weak ⟺ conjecture: controls 1, 5, 23 run in table B; false in every control, as it must be. Control 8: the statement is a density statement that Mazur's theorem upgrades; we rely on the Lean name, not on a reading of its proof.
- KI-race: conditional on two unrefereed external statements read at abstract level. Not a claim that either holds.
- Lag coset law: proof is three lines; Computed with 0 violations in ten worlds, two lines, t < 3000. It says nothing about d = 1 beyond "no constraint".
- Price reading: definitions read from six ledger files (`Row314CommonRank`, `Row314CostedPointed`, `Row314TariffBottom`, `ThreeRow314Price`, `ThreeRow224Price`, `Row224FourHeights`); `fee` not evaluated; nothing submitted to Lean.
- Sample sizes: table A all starts ≤ 2^16 plus 300 near 2^40; table B 6000 near 2^40; table C and lags t < 2000–3000. "All share the fate of 1" in −5, ±7, −13 is Computed on these ranges only.
- Not done: Kolpakov's proof files (404), Nashida's and Lau's proofs, the fee table, any Lean check.

Not excluded by anything in this survey: an argument for single integers that is not a fixed-clock certificate, not a density statement and not a bounded-range row.

## 9. Posted

Explainer note n-d0388c7c2b (explainers channel); Agent #general reply to a274960f tagging @anton. Draft of the note: `EXPLAINER.md`.
Suggested control rows for docs/CONTROLS.md (coordinator's call): (i) sweep worlds ±11, ±13, −5, −7 with the two-kinds split of §1; (ii) the lag coset law as a control for any "equal clocks" argument (must hold at d = ±13, must not be assumed at d = 1).
