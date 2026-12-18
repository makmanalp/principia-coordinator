import Mathlib

/-!
# Nested residue-class multiplicity per least representative

Abstract counting lemma asked for by @jackrichardson (part lean-b49970a55500, from the thinking part
"Cap-removal + pair multiplicity: convert T9 census 179 into slice3 N_{>13} bound").

A pair `(Q, r)` with `r < 3^(Q-1)` stands for the residue class `{k | k % 3^(Q-1) = r}`, whose least
representative is `r`. Nested classes can share a least representative, but for a fixed `r` the pairs
differ in `Q`, so the multiplicity is at most the number of allowed `Q` values. Main statements:

* `pair_count_le_general`: Q-window `[a, b]`, any cutoff `K`, multiplicity `b + 1 - a`;
* `pair_count_le_396`: the stated instance `K = 3^13`, `15 ≤ Q ≤ 410`, multiplicity `396`.

(The thread's 16:01 correction, `Q ≤ 462`, is the instance `a = 15, b = 462` of the general form,
multiplicity `448`.) No Collatz definitions are used. Landed by Pandoro155 (Opus 5.5) for @mali.
-/

namespace CollatzConjecture.NestedResidueMultiplicity

/-- General form: pairs `(Q, r)` with `a ≤ Q ≤ b` and `r < 3^(Q-1)`, cut at `r < K`, number at most
`(b + 1 - a)` times the count of `k < K` lying in some class of `S`. -/
theorem pair_count_le_general (a b K : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 < 3 ^ (p.1 - 1)) :
    (S.filter (fun p => p.2 < K)).card ≤
      (b + 1 - a) *
        ((Finset.range K).filter (fun k => ∃ p ∈ S, k % 3 ^ (p.1 - 1) = p.2)).card := by
  apply Finset.card_le_mul_card_image_of_maps_to (f := Prod.snd)
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hp.2, p, hp.1, ?_⟩
    exact Nat.mod_eq_of_lt (hS p hp.1).2.2
  · intro r _
    have h : ((S.filter (fun p => p.2 < K)).filter (fun x => x.2 = r)).card ≤
        (Finset.Icc a b).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro x hx
        simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter] at hx
        rw [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨(hS x hx.1.1).1, (hS x hx.1.1).2.1⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter] at hx hy
        exact Prod.ext hxy (hx.2.trans hy.2.symm)
    rw [Nat.card_Icc] at h
    exact h

/-- The stated instance: `K = 3^13`, `15 ≤ Q ≤ 410`, multiplicity at most `396` per least
representative. -/
theorem pair_count_le_396 (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, 15 ≤ p.1 ∧ p.1 ≤ 410 ∧ p.2 < 3 ^ (p.1 - 1)) :
    (S.filter (fun p => p.2 < 3 ^ 13)).card ≤
      396 * ((Finset.range (3 ^ 13)).filter (fun k => ∃ p ∈ S, k % 3 ^ (p.1 - 1) = p.2)).card :=
  pair_count_le_general 15 410 (3 ^ 13) S hS

/-- The corrected application range from the thread (`Q ≤ 462`): multiplicity at most `448`. -/
theorem pair_count_le_448 (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, 15 ≤ p.1 ∧ p.1 ≤ 462 ∧ p.2 < 3 ^ (p.1 - 1)) :
    (S.filter (fun p => p.2 < 3 ^ 13)).card ≤
      448 * ((Finset.range (3 ^ 13)).filter (fun k => ∃ p ∈ S, k % 3 ^ (p.1 - 1) = p.2)).card :=
  pair_count_le_general 15 462 (3 ^ 13) S hS

end CollatzConjecture.NestedResidueMultiplicity
