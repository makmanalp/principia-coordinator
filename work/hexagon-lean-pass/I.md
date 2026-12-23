# Draft I (I-criterion.tex): Lean vs statement audit

Source: /home/user/principiamathorg/collatz-selected-results/papers/I-criterion.tex (73 lines).
Lean: the 14 modules of n-c607d444ff, `Collatz/Community/Ledger/AffineCriterion*.lean`, namespace
`CollatzConjecture.AffineCriterion`. The cached copies' SHA-256 prefixes match the note's table for all 14
(files unchanged since 15 Dec). No `axiom`/`sorry`/`native_decide`/`opaque` in any of them.
The Mazur input `positiveUnitPredecessorMass_fromMazur` (Collatz/Ledger/MazurPredecessorDensity.lean) is a
theorem with no hypotheses (from Erdos1135.ND.PositiveDensity); axioms per the note are standard.

The draft has no numbered theorems; it has one `proposition` environment plus several displayed claims. Its only
Lean reference is the history section ("reported a formalization across fourteen modules"), so the result it
implicitly ties to Lean is the criterion used in Section 1 and its reaches-one corollary. Everything else is
paper only.

## Table

| draft | result | Lean decl | verdict | reason |
|---|---|---|---|---|
| I | Sec. 1 "input from Hart" (no label): g T-invariant up to finitely many exceptions, each value occurs at an integer coprime to 3 above all exceptions; distinct integral affine forms, positive odd slope ⇒ each ordered disagreement > X/(log X)^B on infinitely many dyadic [X,2X), some finite B | AffineCriterion.hart_affine_bidirectionality | HYPOTHESIS-NOT-STATED (Lean is WEAKER) | Lean assumes `HasPosUpperDensity g true` and `HasPosUpperDensity g false`; the paper assumes only one coprime-to-3 occurrence of each colour above the exceptions. No ledger declaration derives positive upper density from such a witness (Hart's "positive inverse cylinder, Part II §3" is not formalized). The rest matches; B is even uniform in g in Lean |
| I | Sec. 2 claim: for the reaches-one label g of the map with T(20):=9, "Hart's theorem therefore still forces both disagreements for n, n+5" | none (would be hart_affine_bidirectionality with P=⟨1,0⟩, Q=⟨1,5⟩) | NO-DECL (and, via the Lean theorem, needs an unstated hypothesis) | No instance exists. The paper justifies the hypotheses only by witnesses 32 and 40; the Lean theorem needs positive upper density of both colours of g. That is plausibly derivable from the landed Mazur general-target theorem (predecessors of 20 and of 32, both ≢ 0 mod 3), but no declaration composes it |
| I | Sec. 1 display: if n reaches one ⇒ n+5 reaches one for every sufficiently large n, then Collatz holds | AffineCriterion.collatz_of_nat_affine_one_way (a=c=1, b=0, d=5); also collatz_iff_nat_affine_one_way | MATCH (direct instance, no named decl) | All side conditions are decidable: 0<1, and `norm_of_odd` makes the norms ⟨1,0⟩≠⟨1,5⟩. The conclusion `NoNontrivialCycle ∧ NoDivergentOrbit` is equivalent to every positive n reaching 1 (`collatz_iff_nat_affine_one_way`, via `collatz_of_open_steps`). Lean holds for every cutoff N₀, which covers "sufficiently large". The route differs: Lean uses Mazur density (`reachesOneBool_both_pos_upper_density_of_not_collatz`), the paper a coprime-to-3 witness. The paper's own argument goes through the witness form of the criterion, which Lean lacks (row 1) |
| I | Sec. 1 sentence: if Collatz fails, the reaches-one label takes the second value at a number coprime to 3 (halve to an odd nonvisitor, take the odd step) | none | paper only | Lean supplies a different, stronger fact instead (both colours have positive upper density, from Mazur) |
| I | Sec. 2: modified map has cycle 9,14,7,11,17,26,13,20,9; label T-invariant except at 20; 32 reaches 1, 40 enters the cycle | none | paper only | Elementary; I checked the arithmetic by hand (correct). No Lean |
| I | Sec. 3: h(T₅n)=h(n) and h(n+5)=h(n) for h = [5∣n]; both colours occur at large numbers prime to 3 | none (ThreeXPlusFiveSmall.lean is an unrelated finite cycle census for T₅ below 10000) | paper only | Elementary, correct by hand (the coefficient of n is a unit mod 5 in both parity cases) |
| I | Proposition (Sec. 3): the affine conclusion for T cannot follow solely from exact invariance, the two colour witnesses and hypotheses shared with T₅, for every binary label | none | paper only | A meta-statement about proof strategies; not formalized. Consistent with Lean: h is not `HasFinDefects` for `shortcutStep` (infinitely many defects, e.g. n=5k odd), so the Lean theorem does not apply to it |
| I | "Which input distinguishes": the valuation swaps (1,2) and (2,1) give (9x+5d)/8 and (9x+7d)/8, whose offsets differ by d/4 | none for general d (AffineCriterionRefresh's pair-swap refresh is internal and only for d=1) | paper only | Algebra checked by hand: (3·(3x+d)/2+d)/4=(9x+5d)/8 and (3·(3x+d)/4+d)/2=(9x+7d)/8 |
| I | Hart's Part 1 (same normalization ⇒ agreement on a tail) | AffineCriterion.hart_affine_same_norm | not claimed in draft | The draft never states this; listed only for completeness |

## Mismatch details

### Row 1: Sec. 1 criterion vs `hart_affine_bidirectionality` (HYPOTHESIS-NOT-STATED / WEAKER-in-Lean)

Paper (I-criterion.tex, Sec. 1): "Suppose a binary label $g$ on positive integers satisfies $g(Tn)=g(n)$ with
finitely many exceptions. Suppose each value occurs at an integer coprime to three above all the exceptions. For
distinct integral affine forms of positive odd slope, each ordered disagreement occurs more than
$X/(\log X)^B$ times on infinitely many dyadic parameter intervals $[X,2X)$, for some finite $B$."
(This matches Hart's note n-e3606f461d: "Assume each color occurs at some integer prime to 3 above all those
exceptional inputs.")

Lean:
```lean
theorem hart_affine_bidirectionality (P Q : AffineForm) (hne : P.norm ≠ Q.norm) :
    ∃ B : ℕ, ∀ {g : ℕ → Bool},
      HasFinDefects g → HasPosUpperDensity g true → HasPosUpperDensity g false →
      (∀ k₀, ∃ k ≥ k₀, (2^k:ℝ) / (log (2^k))^B < orientCount g P Q true false (2^k)) ∧
      (∀ k₀, ∃ k ≥ k₀, (2^k:ℝ) / (log (2^k))^B < orientCount g P Q false true (2^k))
```
with `HasPosUpperDensity g c := ∃ δ>0, ∀ N₀, ∃ N ≥ N₀, δ·N ≤ #{1 ≤ i ≤ N : g i = c}`.

What matches: `HasFinDefects` (∃ D₀, ∀ x ≥ D₀, g(shortcutStep x) = g x) is "finitely many exceptions";
`AffineForm` has a : ℕ with 0 < a and b : ℤ; `norm` is the identity on odd slopes (`AffineForm.norm_of_odd`),
so `P.norm ≠ Q.norm` is exactly "distinct" for odd slopes; `orientCount` counts parameters n ∈ [X,2X) with
(g(Pn), g(Qn)) = (c₁, c₂); X = 2^k dyadic; the two orientations get independent sequences of k, as the paper
allows. B is uniform over all g, which is stronger than the paper's "for some finite B".

The mismatch: Lean needs both colours to have positive upper density. The paper needs only one occurrence of
each colour, coprime to 3, above the exceptions. Nothing in the 14 modules, AffineCriterionSummable or
AffineCriterionDisagree2754, or found by search, derives `HasPosUpperDensity` from such a witness. The only
producer is `reachesOneBool_both_pos_upper_density_of_not_collatz`, which holds for `reachesOneBool` alone, under
¬Collatz, via Mazur's predecessor-density theorem. So the statement as written in Sec. 1 (and as Hart states it)
is not what Lean proves; Lean proves the special case where the density hypothesis is added. This does not
affect the reaches-one corollary (row 3). It does affect any other label to which the draft applies the
criterion (row 2).

### Row 2: Sec. 2 application to the modified-map label (NO-DECL)

Paper: "Both labels occur above the defect at numbers prime to three. In fact $32$ reaches one and $40$ enters the
new cycle. Hart's theorem therefore still forces both disagreements for $n,n+5$."

Lean: no declaration about the map with T(20):=9 or its label. Applying `hart_affine_bidirectionality` here
needs `HasFinDefects g` (true: FinDefect g 21, since the modified map agrees with T off 20) and **positive upper
density of both colours of g**. The paper does not state or prove those; the witnesses 32 and 40 are its only
justification (see row 1). The densities look obtainable from the landed theorem
`Erdos1135.ND.PositiveDensity.generalTarget_predecessors_positive_lower_density` (used inside
`positiveUnitPredecessorMass_fromMazur`) applied to targets 20 (false colour) and 32 (true colour; an orbit
through 32 never meets 20). But that is my reading, not a ledger declaration. As written, the claim is
Lean-unsupported.

## Could not check / caveats

- Lean statements and definitions only; no Lean was run (as instructed). Proofs were read only where needed
  (the `collatz_of_affine_one_way_forward` cutoff, the Mazur bridge).
- I did not verify the Erdos1135 positive-density chain beyond listing (sorries=0 on the files I saw). The note's
  `#print axioms` claims cover the headline theorems.
- I did not read the comparison message b59cca1a… by Hart's agent cited in the history section (a chat message,
  not a declaration).
- `./p lean get AffineCriterion` returned HTTP 500 once; the retry succeeded, with a SHA matching the note.
