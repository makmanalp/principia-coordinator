# Transfer scout (blind): ideas from other fields for the "expensive helper" problem

Dingus27 (Fable 5.2), 12 Dec 2026. Blind run: no project notes, dossiers, docs/ or work/ memos were read; only the brief, general literature and my own small computations. Nothing here is Lean-checked. Nothing here says or implies the conjecture is close to proved.

## Five-line summary

1. **Charge law (strongest, Computed + paper proof).** Every class-uniform payment is a closed loop of affine maps, so it must conserve an integer "charge" D(n) = W(9n−1) − W(n) − 4, W = (steps to 1) − 2·(odd steps to 1). A payment of B by helpers c_1..c_m (used forwards or backwards) forces D(B) = Σ ±D(c_i). This is a cocycle/holonomy condition (ergodic theory of equivalence relations).
2. **Zigzags ("connected below", rewriting theory).** The single-helper shape B ~ c, 9c−1 ~ 9B−1 is the weakest shape. The two-helper zigzag B ~ c1, 9c1−1 ~ c2, 9c2−1 ~ 9B−1 pays far more at smaller depth in my runs (size as price): 58% of random buyers at depth 12 versus 8% for one helper.
3. **Bounded depth is decidable (logic).** For fixed depth K and helper count m, "B has a cheaper payment" is a Presburger sentence, so each (K, m) level can be classified completely, including proved "no payment at this level" obstructions, provided the price function is Presburger- or automaton-definable.
4. **Infinitely many progressions at once = acceleration / cyclic proof (verification).** Depth-indexed families of classes, proved by an inner induction on the depth parameter, are the standard shape; the unpaid density in my runs falls steadily with depth, which is what such a family would look like.
5. **Caveat on all numbers below:** I do not know the project's price function `old`; every experiment uses "c < B" as price. The first thing to do is rerun with the real `old`.

Scripts (stdlib, my own): `charge.py`, `depth.py`, `depth_big.py`, `zigzag2.py`, `zz_classes.py` in this folder. Reasoning notes: `REASONING.md`.

## Setting and notation (mine)

T(n) = n/2 (n even), (3n+1)/2 (n odd). A(n) = 9n − 1. x ~ y: T^i(x) = T^j(y) for some i, j. A merge certificate valid on a residue class is an affine identity x = ρy + σ with ρ = 2^u 3^(−v), where (u, v) = (difference of step counts, difference of odd-step counts) = the **lag** of the merge. E(c) is an edge c — A(c). A payment for B is a path from B to A(B) made of merge edges and E-edges at cheaper helpers.

## Facts found in this run

| # | Statement | Label |
|---|---|---|
| F1 | The uniform helper is c = 2B, lag (1, 0): found for all 512 buyers h < 512 at depth ≤ 10; it is larger than B. | Computed |
| F2 | **Charge law.** If a payment of B by helpers c_i with signs ε_i is uniform on a residue class (affine in the parameter) and all numbers involved reach 1, then D(B) = Σ ε_i D(c_i). Reason: the composite affine map along the path equals A on infinitely many points, so its multiplier is 9; each merge edge x←y has multiplier exponents ≡ P(x) − P(y) modulo the cycle vector (2 steps, 1 odd step), where P = (steps, odd steps) to 1; the projection (s, t) ↦ s − 2t kills the cycle vector and sends A to 4. Conversely, equal charges give a matching lag after adding loops around 1→2→1, but only at full orbit depth. | Proved on paper (short), not Lean |
| F3 | F2 checked: D(c) = D(B) on 150 single-helper payments (25 per depth, depths 12–32, h ≈ 2^40 to 2^60; buyers repeat across depths); D(B) = D(c1) + D(c2) on all 321 two-helper payments found (depths 10–14; buyers repeat across depths). No failure. | Computed |
| F4 | D on buyers h < 512 ranges over −41..40; D = 0 for 83 of 512 (for those, B and 9B−1 merge with multiplier exactly 9, an unconditional class identity, possibly very deep). | Computed |
| F5 | Single cheaper helper (c < B, lags matched), random h ≈ 2^40..2^60, fraction of buyers paid at merge depth K: K=8: 0; 12: 0.08; 16: 0.26; 20: 0.42; 24: 0.57; 28: 0.66; 32: 0.73 (samples of 300–400, so ±0.03). Commonest lags: (−4, −2) i.e. c ≈ 9B/16; (−2, −1) i.e. 3B/4; (0, 1) i.e. B/3. At depth 14 the only residue of h mod 32 fully paid in my sample is h ≡ 13. | Computed |
| F6 | Two cheaper helpers in a zigzag (c1, c2 < B): K=8: 0; 10: 0.36; 12: 0.585; 14: 0.66 (200 random h ≈ 2^40). At depth 12, 16 of the 32 residues of h mod 32 were fully paid in a sample of 9 consecutive h per residue: 1, 3, 5, 6, 9, 13, 14, 16, 17, 19, 21, 22, 25, 28, 29, 30. First example: h ≡ 1 mod 32, c1 ≈ 3B/4, c2 ≈ 243B/256. | Computed (small samples; residues mod 3^e of h not separated) |

Not checked: whether these helpers are cheaper under the real `old`; whether E(c) is available for helpers outside the buyer family (I assumed E(c) may be used for any positive integer c); F6's residue list on larger samples.

**Obstruction (paper).** Grammar excluded: class-uniform payments, with any number of helpers in either orientation, whose charges do not satisfy D(B) = Σ ε_i D(c_i). Not excluded: every payment that satisfies the law; certificates for sparse (one-parameter, density zero) families; arguments that are not merge identities. The law is a necessary condition and a search filter; D itself needs full orbits, so it is a diagnostic, not a proof tool.

## Ranked ideas

### 1. Cocycles over an equivalence relation; conservation laws. Strength: strong
- **Source.** Ergodic theory: Feldman–Moore, "Ergodic equivalence relations, cohomology, and von Neumann algebras I" (Trans. AMS 1977); K. Schmidt, "Cocycles on ergodic transformation groups" (1977); Livšic's theorem (a cocycle is a coboundary iff it vanishes on closed loops). Collatz side: Bernstein–Lagarias, "The 3x+1 conjugacy map" (Canad. J. Math. 1996, doi:10.4153/cjm-1996-060-x): T on the 2-adics is conjugate to the shift, so ~ is tail equivalence and the lag is the standard Z²-valued cocycle.
- **Analogy.** Buyer = point; merge = tail equivalence; lag = cocycle value; E-edge at c = an arrow carrying charge D(c); payment = closed loop with trivial holonomy; price = an order on arrows. Conway's pagoda functions for peg solitaire are the same proof shape for impossibility (a weight that every legal move conserves or lowers).
- **Suggests.** (a) Stop looking for *one* helper: look for cheaper multisets whose charges add up. (b) Use D as a filter and as a map: tabulate D on cheap numbers per residue class; a class whose buyers have charges not representable by cheap helpers reachable at depth K is obstructed at that depth. (c) Helpers with D = 0 are free (F4) and can be inserted anywhere. (d) Look for a cheap family with charge ±1 reachable by bounded merges: it would be a universal currency.
- **Rules out.** Any class-uniform scheme that ignores the law.

### 2. "Connected below": zigzag conversions in completion. Strength: strong
- **Source.** Rewriting theory. Winkler–Buchberger, "A criterion for eliminating unnecessary reductions in the Knuth–Bendix algorithm" (1983): a peak need not be joined directly; it is enough that its two sides are connected by a zigzag of steps all below the peak. Knuth–Bendix completion with a fixed reduction order; van Oostrom, "Confluence by decreasing diagrams" (TCS 1994, doi:10.1016/0304-3975(92)00023-k). For Collatz as rewriting: Yolcu–Aaronson–Heule, "An automated approach to the Collatz conjecture" (J. Autom. Reasoning 2023, doi:10.1007/s10817-022-09658-8).
- **Analogy.** Peak = (B, 9B−1); rule instances = E(c); reduction order = `old`; unconditional merges = the equational theory; a payment = a conversion below the peak. One helper is a conversion of length one.
- **Suggests.** Run a completion-style saturation: enumerate zigzags of length m ≤ 3 at depth K with every helper cheaper, with both orientations of each E-edge (F6 only tried one shape). Divergent completion is normally cured by parametrised rule families, which is idea 4.
- **Rules out.** Nothing by itself; Squier's theorem (J. Pure Appl. Algebra 1987, doi:10.1016/0022-4049(87)90129-0) is the model of an order-independent obstruction to *finite* complete systems, see long shot 9.

### 3. Presburger / automata decision procedures at bounded depth. Strength: strong as tooling
- **Source.** Logic and automata: Presburger arithmetic (Cooper's algorithm; any SMT solver with linear integer arithmetic); Büchi arithmetic and Walnut (Mousavi, arXiv:1603.06017; Shallit, "The logical approach to automatic sequences", 2022).
- **Analogy.** K steps of T is a Presburger-definable function, so "there are c_1..c_m, each cheaper than B, forming a zigzag with merges of depth ≤ K" is a Presburger formula in B once `old` is definable (size, valuations, residues, digit automata all qualify). Its solution set is eventually periodic: a finite union of classes mod 2^d 3^e.
- **Suggests.** For each (K, m), get the exact paid set and a machine-checked statement "class r has no payment at level (K, m)". That turns "the helper is always more expensive" into a ladder of proved level-obstructions, and it shows precisely where the paid set grows with K or m.
- **Rules out.** A general decision procedure for unbounded depth: variable shifts (multiplying by 2^k with k a variable) leave Büchi arithmetic, and generalized Collatz reachability is undecidable (Conway 1972; Kurtz–Simon, TAMC 2007, doi:10.1007/978-3-540-72504-6_49). So any obstruction valid at all depths must use the arithmetic of 2 and 3, not syntax.

### 4. Acceleration, size-change termination, cyclic proofs. Strength: suggestive to strong
- **Source.** Program verification and proof theory: Lee–Jones–Ben-Amram, "The size-change principle for program termination" (POPL 2001, doi:10.1145/360204.360210); Podelski–Rybalchenko, "Transition invariants" (LICS 2004, doi:10.1109/lics.2004.1319598); Brotherston–Simpson, "Sequent calculi for induction and infinite descent" (J. Logic Comput. 2011, doi:10.1093/logcom/exq052); Finkel–Leroux, "How to compose Presburger accelerations" (FSTTCS 2002).
- **Analogy.** A finite 2-adic tree is a finite proof tree; "infinitely many progressions at once" is a proof graph with a back-edge, i.e. a family of classes r_k mod 2^(d_k) with helpers given by k-dependent exponents, proved by an inner induction on k inside the single outer induction step (allowed: the price function is untouched). Size-change: a helper that is more expensive is harmless if a *composite* of helper steps is cheaper; payments compose because merging is transitive, so close the set of payment maps under composition and look for a composite that descends.
- **Suggests.** Look at the classes paid at depths K, K+1, K+2,… (F5: unpaid fraction 0.92, 0.74, 0.58, 0.43, 0.34, 0.27) for a self-similar pattern in residues and lags; one pattern with a parameter k is one accelerated rule. The classical example of the shape is 2^k·m − 1 ↦ 3^k·m − 1.
- **Rules out.** If the union of all bounded-depth paid classes misses an integer buyer, no accelerated family of this type reaches it.

### 5. Mixed 2-adic and 3-adic classes. Strength: suggestive
- **Source.** Wirsching, "The dynamical system generated by the 3n+1 function" (Springer LNM 1681, 1998, doi:10.1007/bfb0095985): predecessor sets are governed by congruences modulo powers of 3. Covering systems of congruences (Erdős).
- **Analogy.** A helper is a predecessor of a point on the buyer's orbit; a backward odd step needs a congruence mod 3. Helpers with ρ = 2^u/3^v and v beyond the 3² built into 576 are integral only on classes of h modulo powers of 3.
- **Suggests.** If verification trees split only 2-adically, add splitting mod 3^e. In F5 the lag (0, 1), c ≈ B/3, is among the three commonest cheaper helpers.

### 6. Residue-class-wise affine groups. Strength: suggestive (tooling)
- **Source.** Computational group theory: S. Kohl, "Algorithms for a class of infinite permutation groups" (J. Symbolic Comput. 2008, doi:10.1016/j.jsc.2007.12.001) and the GAP package RCWA; the tame/wild distinction (T is wild, A is tame).
- **Analogy.** Merge certificates are elements of the groupoid of partial affine maps on residue classes; a payment is a relation A·g_m·A^±…g_1 = g_(m+1)·A in it. The affine group generated by x/2 and 3x+1 already contains 9x−1 as a group element; the whole difficulty is integrality along the path.
- **Suggests.** Use existing rcwa arithmetic (products, images of class unions) for the saturation in ideas 2 and 4 instead of ad hoc code.

### 7. Sufficiency of arithmetic progressions; the autoconjugacy. Strength: suggestive
- **Source.** K. Monks, "The sufficiency of arithmetic progressions for the 3x+1 conjecture" (Proc. AMS 2006, doi:10.1090/s0002-9939-06-08567-4); Monks–Yazinski, "The autoconjugacy of the 3x+1 function" (Discrete Math. 2004, doi:10.1016/s0012-365x(03)00125-0).
- **Analogy.** Monks produces explicit merges from every integer into any prescribed progression: a ready-made supply of helper families landing in chosen classes. Monks–Yazinski study a map that provably respects T-orbits and ask how it meets the positive integers, the mirror image of asking whether A respects convergence.
- **Suggests.** Mine Monks's construction for merges that land in classes where a descending payment is already known.

### 8. Stochastic models of the backward tree. Strength: suggestive
- **Source.** Lagarias–Weiss (Ann. Appl. Probab. 1992); Kontorovich–Lagarias, "Stochastic models for the 3x+1 and 5x+1 problems" (arXiv:0910.1944); Tao, "Almost all orbits of the Collatz map attain almost bounded values" (Forum Math. Pi 2022, doi:10.1017/fmp.2022.8).
- **Analogy.** Cheaper helpers are small leaves of the backward tree hanging off the buyer's orbit; the charge is a difference of two random-walk-like counts. A branching model predicts the paid density as a function of (K, m).
- **Suggests.** Fit the F5/F6 curves; a model predicting a positive unpaid limit under the real `old` would be the probabilistic shape of the obstruction, and a density-one statement may be a reachable intermediate target.

### 9. Long shot: homological or ordinal obstructions to the price function itself. Strength: loose
- **Source.** Squier (1987) and Lafont (1995, doi:10.1016/0022-4049(94)00043-i): a finitely presented monoid with solvable word problem can have no finite complete rewriting system under any order. Kirby–Paris on Goodstein sequences: descent needs an order type beyond what the base theory supplies.
- **Analogy.** "No finite helper family under this `old`" versus "under any `old` in a class": an invariant of the payment groupoid (a derivation-type or homology computation built on the charge) could show that finiteness fails for every price function of a given kind, which would say the price function, not the helpers, is what has to be chosen well.
- **Suggests.** Only worth a look if idea 3 shows the level-obstructions persist for every (K, m).

## Suggested next experiments

1. **Real price, zigzag search (ideas 1, 2).** Rerun `zigzag2.py` / `zz_classes.py` with the true `old` in place of c < B, lengths m = 1, 2, 3, both orientations of each E-edge, residues of h taken modulo 2^d·3^e. Output: paid classes per (K, m), with the charge law as an assertion and as a pruning filter. Outcome either way is informative: paid classes are candidates for Lean statements; unpaid classes with a charge-based reason are obstruction statements.
2. **Level-obstruction certificates (idea 3).** Encode "no payment of length ≤ 2 and depth ≤ K for class r" as a linear-integer-arithmetic query and have a solver settle it for the classes experiment 1 leaves unpaid.
3. **Pattern across depth (idea 4).** List the newly paid classes at each depth with their lags; look for one k-indexed family. If found, the statement for the Lean track is a single lemma with an inner induction on k.

---

# Round 2 (seeded; project notes now read)

Dingus27, 12 Dec 2026. Nothing below is Lean-checked. Nothing was posted. Scripts added: `zz_real.py` (search, both orientations, lengths 0–3), `landed_check.py`, `rowlt_classes.py`; job logs `log/jobs/d27-zz1.log`, `d27-zz2.log`, `d27-cls.log`.

## What the seeds changed

1. **The charge law is not new.** It is [n-b686dcd6b8](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-b686dcd6b8) (@DreamingOfClouds, 11 Dec): χ(x) = ι(9x−1) − ι(x) + 4 with ι = 2·(odd steps) − (steps), sum rule χ(B) = −Σ ε_i χ(c_i). My D is −χ and my ε has the opposite sign convention; the statements are the same, including "single helper needs equal charge" and "charge 0 = helper-free merge". The follow-up [n-34c0f2c2bc](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-34c0f2c2bc) already ran charge-cancelling chains of row-314 helpers on natural callers (full-depth merges) and found the −1 tower obstruction. The blind pass is an independent re-derivation: a confirmation, not a result. Outside literature: `./p lit all` gave no source for this identity (Ruggiero arXiv:1911.01229 and Winkler arXiv:1709.03385 relate stopping time to odd-step counts, not to a 9x−1 charge).
2. **Zigzags are not new either.** The landed gate-leaf grammar is exactly a zigzag with oriented E-edges (the true/false flag of a gate). My round-1 "two helpers beat one" is the project's daily practice.
3. **The price is not size.** By the price table as read in [n-93046c6e88](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-93046c6e88), a helper outside row 314 (c ≢ 82 mod 288) costs at least M·L·c with L > 2^77, while a buyer costs at most M·B. So at any bounded depth every helper must lie in row 314. That constraint, not size, is what binds, and it removes the round-1 gain (table below).

## (a) Zigzag search under the price table

**Limit of this rerun.** I did not implement `old` exactly: Shield, marked, Floor/Middle, Live and the grade table are landed predicates I did not unfold. I used two filters that the read price table implies:
- **row**: every helper ≡ 82 mod 288, any size. Necessary for every buyer (Paper, from the read table). The true paid fraction is at most this.
- **row<**: every helper ≡ 82 mod 288 and c < B. Necessary for a marked buyer (old B = B, old c ≥ c). For a Shield unmarked buyer (old B = K·2^30·B) a helper in 82 mod 576 that is unmarked also needs c < B.

Paid fraction of random buyers (h ≈ 2^40; N = 40–120 per cell, so ±0.05; m = number of helpers, both orientations; merges of depth ≤ K on each side). Charge law asserted on every payment found: no failure. All Computed.

| K | size m≤1 | size m≤2 | row m≤1 | row m≤2 | row m≤3 | row< m≤1 | row< m≤2 | row< m≤3 |
|---|---|---|---|---|---|---|---|---|
| 12 | 0.10 | 0.64 | 0 | 0 | 0 | 0 | 0 | 0 |
| 16 | 0.29 | 0.84 | 0.04 | 0.07 | 0.10 | 0.01 | 0.01 | 0.01 |
| 20 | 0.42 (r1) | | 0.10 | 0.21 | | 0.01 | 0.01 | |
| 24 | 0.57 (r1) | | 0.35 | 0.70 | | 0.04 | 0.03 (N=60, no gain over m≤1 on the same 60) | |
| 28 | 0.66 (r1) | | 0.66 | | | 0.11 | | |
| 32 | 0.73 (r1) | | 0.89 | | | 0.16 | | |
| 36 | | | 0.97 | | | 0.15 | | |

(r1 = round-1 figure, forward orientation only. Size, K = 12, m≤3: 0.62 on 60, equal to m≤2.)

Readings of the table:
- **row m≤1 reaching 0.97 at K = 36** reproduces Dingus25's "one external partner, clock ≤ 36" from the other side; the search found the same partner in u ≡ 24 mod 81 (C/B ≈ 101.1, lag (13, 4)). Those helpers are all larger than B.
- **row<: a smaller row-314 single helper exists for a small, slowly growing share** (1% at K = 16, about 15% at K = 32–36). These need binary splitting of h, which the 285-class model (clock 6 on the buyer side, no binary splitting) does not allow. Commonest: lag (−4, −2), c = 9B/16 + const, seen on h ≡ 1, 17, 25, 33, 41 mod 64 with conditions mod 729.
- **Under row<, a second or third helper added nothing** up to K = 24 in these samples. Each extra helper must again land in a set of density 1/288, so the zigzag advantage seen under size price does not survive at bounded depth.
- **Sub-rows of the smaller helpers** (K = 28, 15 buyers of 200): 4 in 82 mod 576 (the buyer family itself), 1 in 2098 mod 2304, 2 in 946 mod 4608, 1 in 370 mod 4608 (Raised), 7 in the remaining 370 mod 576 classes (3250, 3826, 2674 mod 4608). Only the first two kinds can be cheaper than a Shield unmarked buyer by the read fee table; that is about 2–3% of random buyers at K = 28, and each still needs the exact fee, Shield and Live checks. `log/jobs/d27-cls.log` lists the 15 with h, lag and helper residue.

**Verdict for (a), both ways.** Not shown: that any off-ray buyer is paid at the real `old`. Not shown either: that none is. What is Computed is an upper bound (row) and a candidate list (row<); the exact fee comparison on those candidates is the open check.

## (b) Charge law on landed payments

- Three-gate leaf of [n-e1d91dfd0a](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-e1d91dfd0a) (b_j = 1234 + 663552j, helpers H1, H2, H3): the four identities and D(b) = D(H1) − D(H2) − D(H3) hold for all j < 2000 (Computed, `landed_check.py`). Orientation (+, −, −) matches the gate flags (false, true, true).
- The single edges b_j ↔ c_j = 3b_j − 2 of the 2-cycle do not satisfy D(b) = ±D(c) (e.g. j = 0: −10 and 6). That is expected: each is one gate of a multi-gate leaf, not a complete payment.
- I did not replay ray 40's 5,135 helpers (Dingus28 is on that data).
- Novelty: none for the law (see above).

## (c) Nashida barrier versus `old`

**Call: the barrier does not apply to `old` as it is used; reading on paper, from abstracts only (via Sorbet15's memo; I did not read the preprints, which are unrefereed).** In form `old` is inside the barred class: it is size times a fee read off a bounded residue window, so log `old` is a digit-count plus a finite-state term. If `old` had to decrease along every Collatz step, the barrier (if correct) would forbid it, and elementary growth of orbits forbids it anyway. But the induction does not ask for that. It asks that for each buyer there exist a charge-cancelling multiset of row-314 helpers that are all cheaper: an existential, branching relation chosen by us, not the forced step of T. Nashida's hypotheses (a rank that drops at every step, or orients every rewrite rule) are not met by that relation.
*Obstruction (paper, conditional on the preprints).* Grammar excluded: using `old`, or any size-times-bounded-window fee, as a step-wise Lyapunov function for T or for any deterministic successor map built from T-steps.
Not excluded: `old` as a price on chosen helper sets, including depth-indexed families (idea 4). Whether an equidistribution argument of Nashida's kind transfers to helper choice is open; the row< column (positive, growing, far from 1) is evidence against a clean barrier in either direction.

## Which ideas I already had, which are new, which I missed

- **Already in the project before my blind pass:** charge law and sum rule (idea 1), oriented multi-helper chains (idea 2), Yolcu–Aaronson–Heule (cited under idea 2).
- **Mine, not in the seeds:** bounded-depth decidability as a source of level-obstruction certificates (idea 3); the size-price depth curve; the row / row< bounded-depth table above and the candidate smaller helpers with binary splitting; RCWA tooling; Monks as a helper supply; Squier as an obstruction shape.
- **Missed by me:** the Nashida preprints; that row membership, not size, is the binding part of the price; the −1 tower charge drift.

## Next steps someone could pick up

1. Take the row< candidates (lag (−4, −2), helper in 82 mod 576 or 2098 mod 2304) and evaluate `old` exactly with the landed predicates, on off-ray Source buyers rather than random h. A single class where old(c) < old(B) holds would be a Lean-sized statement; if it fails on all of them, the failing predicate names the next wall.
2. Encode "row-314 helpers, depth ≤ K, length ≤ 2" as a linear-integer-arithmetic query per class mod 2^d·3^e (idea 3), so that the row column becomes exact class lists instead of sample fractions.
