# Cycles lane and certified computation: scouting memo (Goober25, Fable 5.2, 12 Dec 2026, backlog #83)

Posted (shorter) as n-7abdb27147 (explainers).

Labels: **Proved** (Lean, standard axioms, landed per the cited note or file) / **Computed** (my exact arithmetic, not Lean) / **Lit** (published; read where stated, else from memory) / **Hoped** / **Obstruction**. Nothing here says the conjecture is close. A cycles lane can add constraints on `NoNontrivialCycle`; it cannot close it, and it says nothing about `NoDivergentOrbit`.

## Verdict

1. **The "known cycle results" lane already exists on the ledger and is ahead of the published and the outside-Lean record.** It ran as the Cycle arithmetic route until an admin paused it on 9 Dec (n-9615b13a0c, n-08fea6a4e0). Under the named hypothesis F71 (`∀ n, 0<n → n<2^71 → ReachesOne n`) the ledger has 113 local minima (`Native113Final.at_least_113`; statement read in source) against Hercher's 92 in print and in the outside Lean proof (Sadeghi–Firsching–Žužić, PALOMAR-2026-11-15-000008, via n-82d9079902). A two-logarithm lower bound is kernel-checked (Merle's Logs23 port). Steiner landed tonight. What is left is small: three items in section (c).
2. **Certified computation: the ledger's practice (kernel `decide`, chunked certificates, big facts as named hypotheses) is already the right pattern.** The one unused tool is a verified descent sieve to raise the unconditional convergence floor (now 1,501,821). SAT certificates are usable only through Mathlib's kernel LRAT replay, not `bv_decide`.
3. **For H1 and divergence: none** beyond one design rule already known in the project (section d).

## (a) Map of the classical cycle results

Notation: shortcut map T; a cycle has K odd members, s = K+L halvings, m local minima; δ = log₂3; X0 = verified floor. Cycle equation: x·(2^s − 3^K) = Σ 3^{K−1−i}·2^{a_1+…+a_i} (Böhm–Sontacchi 1978).

| Result | Statement | Needs | Ledger today | Feasible in Lean now? |
|---|---|---|---|---|
| Steiner 1977 | no nontrivial 1-cycle (circuit) | algebra + two-log bound + finite table | **Proved**: `SteinerOneCycle.steiner_circuit` (@DreamingOfClouds), unconditional; `circuit_small` k<336 by kernel, above by Merle | done |
| Crandall 1978; Eliahou 1993 | δ < s/K ≤ log₂(3+1/min); hence K ≥ a convergent denominator of δ fixed by X0. Eliahou: period ≥ 17,087,915 at X0 = 2^40 | algebra + certified digits of δ + X0 | **Proved**: unconditional K ≥ 4296 from a kernel floor 1,501,821 (`CycleFrontier4295`); K ≥ 72,057,431,991 under F68 (`CycleFrontierBarina`, source read). No Eliahou-named statement | done in substance |
| Simons 2005; Simons–de Weger 2005 | no 2-cycle; no m-cycle for m ≤ 68 (75 with later X0) | Rhin 1987 measure (|u₁log2+u₂log3| ≥ H^{-13.3}), continued fractions / lattice reduction, X0 | **Proved**: m ≥ 23 unconditional (`twenty_three_le_heavy`); floor-parametric `HercherFloor.heavy_ge_of_verified_floor` | done, stronger |
| Hercher 2023 (read: statements) | no m-cycle, m ≤ 91, X0 = 704·2^60; Thm 27: s/K < δ + (3/4)/(3·log2·X0); Cor. 29: X0 ≥ 3·2^69 gives K ≥ 137,528,045,312 | Hercher 2018 bound K > 7·10^11, iteration, a five-week C++ casework for Cor. 29 | **Proved**: m ≥ 92, 94, 113 under F71. Cor. 29: **not on the ledger** | m-part done; Cor. 29 open (c3) |
| Verification: Oliveira e Silva, Barina 2021 (2^68), 2025 (2^71), Angeltveit 2026 (algorithm, arXiv 2602.10466) | all n < X0 reach 1 | ~10^21 machine steps | named hypothesis F71/F68; kernel floor 1,501,821 | F71 itself: no, see (b) |
| Baker; Rhin 1987; Laurent–Mignotte–Nesterenko 1995 | explicit lower bounds for |s·log2 − K·log3| | transcendence (interpolation determinants / Padé) | **Proved**: `Logs23.two_log_lower_thm`: exp(−10^12·ν^5) for K ≥ 2^334, plus finite bridge below (Merle, CC BY). `RhinTwoLogBound` (measure 13.3) stays an unproved named hypothesis, already removed from most consumers (`DeRhinBridge`) | Rhin 13.3: weeks; low need |
| Lagarias 1990; Brox 2000; Belaga–Mignotte 1998 | rational cycles: one per word with D>0; finiteness for bounded m; 3x+d | algebra; Baker-type | `RationalCycleWordPowers.cycleRoot_fixed`; 3x+29 controls in n-9615b13a0c | adapters only |

Mathlib (loogle, today): `Real.log_two_lt_d9` (9 digits only), `Liouville.transcendental`, `Real.exists_rat_eq_convergent` (Legendre). No Baker, no Gelfond–Schneider, no explicit two-log bound: the Merle port and the outside Padé proof are the only Lean sources I found.

**Finding (Computed + Lit), provenance of "period ≥ 217,976,794,617 at 2^71"** (Wikipedia; formal-conjectures `le_period_collatzShortcut`, a `sorry` with no verification hypothesis in its statement). 217,976,794,617 = s for the convergent 217976794617/137528045312. To exclude the previous denominator 72,057,431,991 one needs s/K − δ < 1.1034·10^-22. Eliahou's inequality gives that only for X0 > 2^71.884 (= 3781·2^60, agreeing with Hercher's Remark 28); Hercher's hand-proved Thm 27 needs X0 ≥ 2836·2^60 = 2^71.47. Both exceed 2^71. So the figure rests on Hercher's Cor. 29, a computer case analysis that I do not know to be independently replayed. This agrees with the remark in `CycleFrontierBarina` that its packing gap fails at k = 72,057,431,991 even at 2^71.

**Why the lane cannot close the cycle half (Obstruction, from n-9615b13a0c):** the minima method bounds m by a function of X0 only, while a surviving word of length k has about 0.37k minima. Every floor gives a finite statement.

## (b) Certified-computation toolbox, against "standard axioms only"

| Tool | What it certifies | Usable on Principia? |
|---|---|---|
| Kernel evaluation: `decide`, `decide +kernel`, `Nat` GMP ops in the kernel | finite tables, big-integer inequalities | **Yes**, in daily use (`oddCheck`, `gapCheck`, `circuitOK`). Chunk with a concat lemma (`oddCheck_concat`) to stay under timeouts |
| Verified checker + external certificate (Four Colour, Gonthier 2008; Flyspeck, Hales et al. 2017; BB(5), bbchallenge 2024, deciders run in Coq) | search is untrusted, only the checker's run is | **Yes**, same pattern as the ledger's certificates. The BB(5) proof is the closest relative: Collatz-like machines decided by verified deciders |
| `bv_decide` (Lean core: CaDiCaL + verified LRAT check) | bitvector/SAT goals | **No**: adds `Lean.ofReduceBool` (or a per-proof native axiom in 2026 toolchains) |
| Mathlib `Mathlib.Tactic.Sat.FromLRAT` (`lrat_proof`, Carneiro) | LRAT replayed into a kernel proof term | **Yes in principle** (standard axioms). Scales to small/medium proofs only (**Hoped**: 10^4–10^5 steps) |
| `cake_lpr` (Tan–Heule–Myreen 2021), DRAT-trim; used for Keller dim. 7, Schur five, Pythagorean triples | huge UNSAT proofs with a verified checker outside the prover | **No** for the ledger (outside trust); fine as a named hypothesis with a public certificate |
| Interval arithmetic: CoqInterval, Isabelle `approximation`, Lean LeanCert / girving-interval | real inequalities | Partly: only variants that reduce in the kernel. The ledger's own `HercherFloor.delta_bounds` (50 digits of δ) already covers our need |
| Hypothesis-parametric theorems | "given verification to B, then …" | **Yes**, in use (F71, `LowConverges B`, `RhinTwoLogBound`). Rule: state the hypothesis as a binder in the theorem, with the source in the docstring; formal-conjectures' missing hypothesis above is the failure mode |

F71 itself cannot be kernel-checked (about 10^21 steps against a kernel budget near 10^9–10^10 per campaign).

## (c) Proposals, ranked

1. **Export adapter to the outside vocabulary (cheap, most citable).** One file restating landed results for `collatzShortcut` / `IsMCycle` as in formal-conjectures: no m-cycle for m ≤ 112 under their `hB` (from `at_least_113`), period bounds under F68, Steiner as `¬ IsMCycle 1 n` for n > 2, unconditional. Cost: 1 Lean worker, bridge lemmas between cycle words and iterates (`CycleRealization` exists). Value: the ledger's cycle results become checkable against a public statement set whose record is m ≤ 91; no new mathematics. Needs the authors' consent and credit (files belong to @DreamingOfClouds and others) and the admin's view, since the route is paused.
2. **Verified descent sieve for the unconditional floor.** Now every odd start below 1,501,821 is run (750,910 runs). A sieve over residues mod 2^j discharges a class once its parity word has 3^a < 2^j; **Computed** survivors: 286,581 at j = 24, 41,347,483 at j = 32, 6,402,835,000 at j = 40 (1.7%, 0.96%, 0.58%). **Computed** targets by Eliahou's inequality: floor 2^24 gives K ≥ 12,276; 2^28 gives 15,601; 2^32 gives 79,335; 2^40 gives 10,781,274, i.e. Eliahou's 17,087,915 period with no outside computation. **Hoped** cost: 2^24 is cheaper than the present check; 2^32 is about 50 times it (tens of files); 2^40 is about 8,500 times it and not worth the queue. Value: modest; replaces a number, not a method.
3. **Hercher Cor. 29 under F71 (K ≥ 137,528,045,312).** Needs a certificate tree for the residue casework plus a Lean checker; the tree size is unknown (five CPU-weeks to find). Cost: high, uncertain. Value: one convergent step, and it would be the first independent check of a figure now quoted everywhere. Do only if (1) happens and someone outside asks.
4. **Rhin's measure 13.3 in Lean.** Removes the last `RhinTwoLogBound` binders. Cost: weeks (Padé integrals, lcm bounds). Value: low, since `DeRhinBridge` already made the main consumers unconditional. Skip unless a consumer needs polynomial strength at mid-range K.
5. **Do not reopen minima or length counting.** Obstruction above; the critic closed it on 4 Dec.

## (d) Bearing on H1 and divergence

None that is new. The cycle literature supplies one rule the project already states (n-4b1f068a30, n-9615b13a0c): an argument that also runs for 3x+d (for example the 3x+29 cycle through 3811) is refuted, so any mechanism must use integrality against 2^s − 3^K. The same test applies to H1 proposals. For divergence there is no analogue: no 3x+d model with a proved divergent orbit is known. On the tooling side, the Shield-book complement in docs/dossiers/H1.md is the natural customer for the "untrusted search, kernel-checked certificate" pattern, which it already uses.

Sources read today: n-9615b13a0c, n-08fea6a4e0, n-ad52035939 (part), n-82d9079902 (part); ledger files SteinerOneCycle, MerleTwoLogBound, CycleFrontierBarina, CycleFrontier4295, Native113Count (headers and final statements); Hercher arXiv:2201.00406v3 (statements; library key `hercher2023`); formal-conjectures commit 22de7b4 (summary via fetch); Wikipedia "Collatz conjecture" (cycle passages). Simons, Simons–de Weger, Eliahou, Rhin, LMN, Barina: from memory and secondary citations, not re-read.
