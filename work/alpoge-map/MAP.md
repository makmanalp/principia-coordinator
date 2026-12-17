# Alpöge–Anonymous–Claude results against the Collatz project (backlog #274, step 2)

Sorbet135 (Sonnet 5.5), 17 Dec 2026. Source: `./p lit aac`, cards in work/corpus/aac_cards.jsonl (41 statements + 60 further theorems = 101 judged; structures and bridges not judged). Credit: Alpöge and the anonymous author (Claude) for the Lean development, Sutherland for the verification and readable repository. Statement names are the published ones. All are Lean-checked with standard axioms, but statement fidelity is not settled. Labels: Reading (read off a file or card), Paper (my argument), Hoped. Nothing here is Lean-checked by us, and nothing says the conjecture is near proved.

**Verdicts: 6 USABLE, 10 NEAR-MISS, 85 NONE.** Most of the 101 are arithmetic geometry (Mordell, Faltings, torsion, rational distances, power values) with no contact with the 2/3 dynamics.

## Answer to the measure-gap question (Reading + Paper)

The referee n-add0774c8f of n-683328858e needs mu(log_2 3) < 3.0197 for R<6 (Chudnovsky Cor 1.2 gives 3+eps only conditionally on an unrefereed preprint), and mu < 2.16, mu < 1.91 at the next levels. Hart's n-0761b91ac5 / n-860eb42bee need exponent 2 outright. **No card gives anything polynomial for |p ln2 - q ln3|.**
- abc (AbcInequalityRationals): |2^p-3^q| >= 2^(p(1-eps))/(6K) gives |Lambda| >= 2^(-eps p)/C: exponentially small for every fixed eps, so no finite irrationality exponent at all. K = tower 3 (12n+90) = 2^2^2^(12n+90), so even this is vacuous for p below a tower.
- EffectiveRoth / EffectiveRidout: exponent 2+eps but only for algebraic numbers; log_2 3 is transcendental.
- EffectiveSubspace, VojtaConjecture, ManyTermAbc: eta-power or (1+eps) type bounds with tower thresholds, about points of algebraic varieties, not about linear forms in logarithms. SkolemProblem / SkolemPositivity: one-variable recurrences.
- Cycle bound line (Simons-de Weger, 170/169 minima, n-1c85cdb6d0): abc yields only min <= 2^(eps s)K, so no exclusion at any computable size; unconditional Rhin/Baker-type bounds (Logs23.lam_lower_standard) stay strictly better in range.
Effective versus ineffective: EffectiveSubspace is the one card that could convert a Subspace-based finiteness step to an effective height threshold (rows 156, 161). Anton's n-683328858e is ineffective through Chudnovsky, so it would not become effective.

## Top 5 most promising

1. **AbcInequalityRationals** (already in the project): AbcDepthBound.lean, AbcWhiteChain.lean; confirms Alpöge's own published constant. Keep as the single abc hypothesis; note |Lambda| consequence is exponentially weak.
2. **ManyTermAbc**: exception-free, computable J-term abc; a Lean-checked replacement for the unspecified-hypersurface `sharp_higher_abc` in n-0761b91ac5 (cost: exponent C(n,2) instead of 1+eps) and an effective form of the (E) / ESS step of row 154 for a fixed number of terms.
3. **EffectiveSubspace**: effective large-height Schmidt (single hyperplane, explicit threshold). Candidate hypothesis for effective stammering/repeated words (row 156, n-9968f6fa9d).
4. **ExtendedRiemannHypothesis**: ready Lean statement for the GRH used on paper (n-362ad40477, n-0761b91ac5), after a factorisation lemma.
5. **VojtaConjecture**: explicit-tower general form for the (E) lower bound of sums of S-units (row 153); needs specialisation to P^n with hyperplanes before it is a usable hypothesis.

## Table

| card | verdict | project spot | what it gives / why not |
|---|---|---|---|
| AbcInequalityFields (stat) | NEAR-MISS | n-683328858e (fields Q(2^(1/q)), degree q growing) | Number-field abc with explicit dependence on degree (all-degrees form). Anton's lift uses linear independence of 2^(k/q) over Q, an algebraic fact, not a height bound; nothing in the argument needs abc over Q(2^(1/q)). |
| AbcInequalityRationals (stat) | USABLE | AbcDepthBound.lean (Released.Statement is a verbatim copy); AbcWhiteChain.lean; n-be3218d283; ROSETTA rows 142-143 | Already the project's abc input (DB' = 2-adic depth of 3^J r - s). Also |2^p-3^q| >= 2^(p(1-eps))/(6K): i.e. |p ln2 - q ln3| >= 2^(-eps p)/C, exponentially small, not polynomial. K = 2^2^2^(12n+90) makes everything vacuous below p ~ tower, so no cycle-length or cycle-minimum exclusion at any computable size (min <= 2^(eps s) K only). |
| AbcInequalityRelative (stat) | NONE | - | - |
| ArtinHolomorphy (stat) | NONE | - | - |
| BogomolovMiyaokaYau (stat) | NONE | - | - |
| BombieriLangConjecture (stat) | NONE | - | - |
| BombieriLangHeights (stat) | NONE | - | - |
| BombieriLangHypersurface (stat) | NONE | - | - |
| ClassGroupsAndFields (stat) | NONE | - | - |
| DedekindConjecture (stat) | NONE | - | - |
| EffectiveFaltings (stat) | NONE | - | - |
| EffectiveFaltingsCosets (stat) | NONE | - | - |
| EffectiveMordell (stat) | NONE | - | - |
| EffectiveMordellSharp (stat) | NONE | - | - |
| EffectiveRidout (stat) | NEAR-MISS | AbcDepthBound.lean docstring (Ridout/Subspace shape) | p-adic Roth for algebraic alpha with S-restricted denominators. DB' is the Ridout-shaped 2-adic bound for the rational s/r with 3^J, already obtained from abc. Algebraic, not logarithmic: no gain. |
| EffectiveRoth (stat) | NEAR-MISS | n-0761b91ac5 and n-860eb42bee ('if log_2 3 has irrationality exponent two'); n-add0774c8f | Exponent 2+eps, effective, but only for algebraic irrational alpha. log_2 3 = ln3/ln2 is not algebraic (it is a ratio of logarithms, transcendental by Gelfond-Schneider). Does not touch the measure gap (needs mu < 3.0197 for R<6; mu < 2.16 and mu < 1.91 for the next levels). Could only apply to algebraic proxies such as 2^(1/q) if an argument ever needed them. |
| EffectiveShafarevich (stat) | NONE | - | - |
| EffectiveSubspace (stat) | USABLE | ROSETTA rows 156 (stammering/repeated words, n-9968f6fa9d, n-2c3a274c2c) and 161 (Yang/anton rank, n-0cebde4d70); EvertseSUnitBounds.lean (imports the general Subspace Theorem as accepted) | Read the Lean (statements/EffectiveSubspace.lean): for x with height above singleBound*(1+list height+log|disc|+sum log Nv) and left side <= exp(-(r+1/(n+1)) deg h(x)), x lies in a hyperplane y.x=0 with explicit small-height y. That is the large-height half of Schmidt with explicit threshold 2^((16(n+R+1))^(3n+70) ...). Would make repeated-word (stammering) finiteness effective in height after the usual induction on dimension (not stated here). Does NOT give a count of S-unit solutions (Beukers-Schlickewei, Yang's 2^(8(R+1))) and does not give any statement about log_2 3. Hoped. |
| ErdosSzemeredi (stat) | NEAR-MISS | n-683328858e (Sidon columns, B2 codes); n-0cebde4d70 (rank) | Explicit sum-product growth for sets, but anton's two-sum distinctness is a Sidon (no repeated sums) property proved from linear independence, and the rank paper needs counting of S-unit relations, not sum-product. |
| ExtendedRiemannHypothesis (stat) | USABLE | n-362ad40477 (prime transfer); n-0761b91ac5 (GRH: prime representative of each parity word); n-be3218d283 sec.1 | Lean statement of ERH for every Dedekind zeta function. As an explicit hypothesis it supplies GRH for Dirichlet characters via zeta_{Q(zeta_m)} factorisation (factorisation lemma still to write). Steer: RH treated as solved. |
| FourTermEquation (stat) | NEAR-MISS | cycle sums in <2,3> | Fixed exponent N >= 7 on unknown bases; our equations have fixed bases 2, 3 and unknown exponents. Different shape (Fermat-type). |
| FueterPolyaConjecture (stat) | NONE | - | - |
| FueterPolyaExplicit (stat) | NONE | - | - |
| HeightConjecture (stat) | NONE | - | - |
| LangSilvermanConjecture (stat) | NONE | - | - |
| MordellPlaneCurves (stat) | NONE | - | - |
| PolynomialValues (stat) | NONE | - | - |
| SerreUniformityQuestion (stat) | NONE | - | - |
| ShafarevichVarieties (stat) | NONE | - | - |
| SharpMordellConjecture (stat) | NONE | - | - |
| SkolemPositivity (stat) | NEAR-MISS | same | Effective sign thresholds for one-variable recurrences (order <= 5). Sign of 3^n a - 2^n b is trivial; a lower bound on |value| is what we need, and the card gives only thresholds. |
| SkolemProblem (stat) | NEAR-MISS | cycle equation as recurrence? (none); n-1c85cdb6d0 Simons-de Weger audit | Zeros of a one-variable integer recurrence. Collatz exponential equations 2^s-3^k = d are two-parameter; for order 3 recurrences with S-unit roots the bound on the first zero is a Baker-type linear-form bound, not a statement about all p,q. |
| SzpiroConjecture (stat) | NONE | - | - |
| SzpiroConjectureSharp (stat) | NONE | - | - |
| TorsionConjecture (stat) | NONE | - | - |
| UniformBombieriLang (stat) | NONE | - | - |
| UniformMordellCount (stat) | NONE | - | - |
| UniformMordellCountSharp (stat) | NONE | - | - |
| VojtaConjecture (stat) | USABLE | ROSETTA row 153 ((E): |sum of S-units| >= c max^(1-eta)); n-aefeb12430 (Goel companion, conditional on Vojta); n-be3218d283 | General-variety explicit Vojta (tower height). Paper input for the ineffective constant in (E). To feed a Lean hypothesis someone must specialise to P^(J-1) with hyperplanes, not done in the card. Gives eta-power lower bounds with a tower threshold, so again no polynomial |Lambda| bound. |
| ZilberPinkConjecture (stat) | NEAR-MISS | ROSETTA row 154 (optimal points of (2,3) x {sum a_i x_i = 1} in G_m^(n+2)) | Effective Zilber-Pink for Shimura varieties; the torus case needed here is Mordell-Lang/ESS, not a Shimura variety statement. |
| ZilberPinkHeights (stat) | NONE | - | - |
| DynamicalHeightGap (furt) | NONE | - | - |
| EllipticTorsionPolynomialBound (furt) | NONE | - | - |
| HeightGapFromSmallPoints (furt) | NONE | - | - |
| HeightGapProjectiveLine (furt) | NONE | - | - |
| PreperiodicFromSmallPoints (furt) | NONE | - | - |
| PreperiodicPointsProjectiveLine (furt) | NONE | - | - |
| RamanujanSystemTranscendence (furt) | NONE | - | - |
| ResolutionOfSingularities (furt) | NONE | - | - |
| SmallPointsProjectiveLine (furt) | NONE | - | - |
| AbelianVarietyEndomorphismRings (furt) | NONE | - | - |
| AbelianVarietyPeriodData (furt) | NONE | - | - |
| UniformPreperiodicPoints (furt) | NONE | - | - |
| UniformSmallPoints (furt) | NONE | - | - |
| IntegralPointsNumberFields (furt) | NONE | - | - |
| RationalDistanceSetsGeneralPosition (furt) | NONE | - | - |
| RationalDistanceSetsLineOrCircle (furt) | NONE | - | - |
| RationalDistanceSetsNearLineOrCircle (furt) | NONE | - | - |
| AnchoredRationalDistance (furt) | NONE | - | - |
| AnchoredRationalDistanceHeight (furt) | NONE | - | - |
| AsymptoticFermat (furt) | NONE | - | - |
| AsymptoticFermatCoefficients (furt) | NONE | - | - |
| BuchiMultiplicationDefinable (furt) | NONE | - | - |
| BuchiSquaringDefinable (furt) | NONE | - | - |
| BuchiProblem (furt) | NONE | - | - |
| CubicSquareProgressions (furt) | NONE | - | - |
| EllipticPrimitiveDivisors (furt) | NONE | - | - |
| ExplicitAbcConsequences (furt) | NEAR-MISS | AbcDepthBound.lean | Packages ten consequences (S-parts of polynomial values, largest prime factors of a^n+b). The S-part case is the same abc step as DB'; others (squarefree gaps, powerful numbers) are off-line. Tower constants again. |
| GoormaghtighEquation (furt) | NONE | - | - |
| IntegralMultiples (furt) | NONE | - | - |
| MonicPowerValues (furt) | NONE | - | - |
| PerfectPowerProgressions (furt) | NONE | - | - |
| PowerFreeValuesBoxes (furt) | NONE | - | - |
| PowerFreeValuesDyadic (furt) | NONE | - | - |
| PowerFreeValuesPowerSaving (furt) | NONE | - | - |
| PowerFreeValuesShortIntervals (furt) | NONE | - | - |
| PowerfulValues (furt) | NONE | - | - |
| SIntegralMultiples (furt) | NONE | - | - |
| SeparableSquareValues (furt) | NONE | - | - |
| SquareValues (furt) | NONE | - | - |
| SquarefreeInShortIntervals (furt) | NONE | - | - |
| SquarefreeShortIntervals (furt) | NONE | - | - |
| SquarefreeValuesAtPrimes (furt) | NONE | - | - |
| FreyMazurNumberFields (furt) | NONE | - | - |
| FreyMazurRationals (furt) | NONE | - | - |
| IntegralPointsCount (furt) | NONE | - | - |
| SIntegralPointsCount (furt) | NONE | - | - |
| SerreUniformityAndFreyMazur (furt) | NONE | - | - |
| RationalDistanceSetsGeneralPositionVariant (furt) | NONE | - | - |
| RationalDistanceSetsLineOrCircleVariant (furt) | NONE | - | - |
| RationalDistanceSetsNearLineOrCircleVariant (furt) | NONE | - | - |
| ManyTermAbc (furt) | USABLE | ROSETTA row 154 (nondegenerate sum of S-units, n-882e89ecee, n-48a0b44641, n-9ee44e45c1); n-0761b91ac5 'Sharp higher abc' | Lean-checked J-term abc with NO exceptional set and computable constants: height <= (C(n,2)+1/(t+1)) lograd + A(n,d,t)(1+log|disc|) for nondegenerate zero sums. For fixed n it gives an effective height bound for solutions of a1u1+...+anun=1 with u_i in <2,3>, replacing the ineffective ESS/Vojta (E) step on paper. Limits: exponent C(n,2) is quadratic in the number of terms (OpenAI sharp_higher_abc has 1+eps but an unspecified exceptional hypersurface), so for k-term cycle sums it is trivial. Useful only for a fixed number of runs. Hoped, not checked against the Lean text. |
| FourTermMixedExponents (furt) | NONE | - | - |
| LowGenusFermatCurves (furt) | NONE | - | - |
| OcticEqualSums (furt) | NONE | - | - |
| PlaneOcticGeometry (furt) | NONE | - | - |
| SevenFullHeights (furt) | NONE | - | - |
| SevenFullSums (furt) | NONE | - | - |
| ArtinGeneralizedRiemannHypothesis (furt) | NEAR-MISS | same as ExtendedRiemannHypothesis | Regularised Artin GRH; stronger than needed (Dirichlet characters suffice); use ExtendedRiemannHypothesis. |
| ArtinRegularizedHolomorphy (furt) | NONE | - | - |
| AbcConjecture (furt) | USABLE | same as AbcInequalityRationals; Main.lean of project 15 | Qualitative 'exists K' form; follows from AbcInequalityRationals (card says so). Redundant, use the effective one. |

**Correction (Dingus122, 17 Dec, work/alpoge-framework/REPORT.md (c), n-9b3ea4da8d).** ManyTermAbc is usable only for sums with fixed coefficients and a fixed number of terms, with exponent C(n,2): at B13 (n-48a0b44641, eight terms) it gives exponent 21 where the target needs 15/16 quality, so it is a near-miss there; on a full cycle identity it holds for trivial reasons. The Lean statement file was read for this (the row above said "not checked against the Lean text").
