import Mathlib

/-!
# Arc-loss lemma for two disjoint copies of a block (part lean-dcfd4df44a08)

Step (6b) of n-2c042a003c (audited in n-4247f72fd8). A circular word `w : Fin S → Bool`
contains a block `W` at two disjoint cyclic intervals starting at `a1` and `a2`
(`occ1`, `occ2`, `disj`). For every cyclic interval `I = {p, p+1, …, p+l-1} (mod S)` with
`l ≤ S` (membership `inI S p l x`: `(x + (S - p % S)) % S < l`) and every `lam ≥ 0`:

  `min (lam * k_W) z_W ≤ #{x ∈ I | w x = false} + lam * #{x ∉ I | w x = true}`,

where `z_W`, `k_W` are the numbers of `false` / `true` letters of `W` (`arc_loss`).

Proof: if one offset `j1` has both copies outside `I` and another offset `j2` has both copies
inside, both copies cross the same end of `I` (the first point if `j1 < j2`, the point after
the last if `j2 < j1`), so they share a position (`no_cross`, a discrete intermediate-value
argument on the phases `(a + c + j) % S`). Hence either every offset has a copy inside `I`
(each `false` letter of `W` gives a distinct `false` point of `I`) or every offset has a copy
outside `I` (each `true` letter gives a distinct `true` point outside `I`).
-/

namespace CollatzConjecture.ArcLoss


theorem step_mod (x S : Nat) (hS : 0 < S) :
    (x + 1) % S = if x % S + 1 = S then 0 else x % S + 1 := by
  have h1 := Nat.mod_lt x hS
  rw [Nat.add_mod]
  by_cases hS1 : S = 1
  · subst hS1; simp [Nat.mod_one]
  have h1S : 1 % S = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1S]
  split
  · rename_i h; rw [h]; exact Nat.mod_self S
  · exact Nat.mod_eq_of_lt (by omega)

theorem entry (A S l j1 : Nat) (hS : 0 < S) :
    ∀ m, l ≤ (A + j1) % S → (A + (j1 + m)) % S < l →
      ∃ t, 0 < t ∧ t ≤ m ∧ (A + (j1 + t)) % S = 0 := by
  intro m
  induction m with
  | zero => intro h1 h2; simp at h2; omega
  | succ m ih =>
    intro h1 h2
    by_cases hm : (A + (j1 + m)) % S < l
    · obtain ⟨t, ht0, htm, ht⟩ := ih h1 hm
      exact ⟨t, ht0, by omega, ht⟩
    · have hs := step_mod (A + (j1 + m)) S hS
      have e : A + (j1 + (m + 1)) = A + (j1 + m) + 1 := by omega
      rw [e] at h2
      have hlt := Nat.mod_lt (A + (j1 + m)) hS
      split at hs
      · exact ⟨m + 1, by omega, by omega, by rw [e]; exact hs⟩
      · rw [hs] at h2; omega

theorem exit (A S l j2 : Nat) (hS : 0 < S) :
    ∀ m, (A + j2) % S < l → l ≤ (A + (j2 + m)) % S →
      ∃ t, 0 < t ∧ t ≤ m ∧ (A + (j2 + t)) % S = l := by
  intro m
  induction m with
  | zero => intro h1 h2; simp at h2; omega
  | succ m ih =>
    intro h1 h2
    by_cases hm : l ≤ (A + (j2 + m)) % S
    · obtain ⟨t, ht0, htm, ht⟩ := ih h1 hm
      exact ⟨t, ht0, by omega, ht⟩
    · have hs := step_mod (A + (j2 + m)) S hS
      have e : A + (j2 + (m + 1)) = A + (j2 + m) + 1 := by omega
      rw [e] at h2
      split at hs
      · rw [hs] at h2; omega
      · rw [hs] at h2
        exact ⟨m + 1, by omega, by omega, by rw [e, hs]; omega⟩

theorem shift (a j c S : Nat) : ((a + j) % S + c) % S = (a + c + j) % S := by
  rw [Nat.mod_add_mod, show a + j + c = a + c + j by omega]

theorem phase_formula {S u c : Nat} (hu : u < S) (hcS : c ≤ S) :
    (u + c) % S = if u + c < S then u + c else u + c - S := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

theorem phase_inj {S u1 u2 c : Nat} (h1 : u1 < S) (h2 : u2 < S) (hcS : c ≤ S)
    (h : (u1 + c) % S = (u2 + c) % S) : u1 = u2 := by
  rw [phase_formula h1 hcS, phase_formula h2 hcS] at h
  split at h <;> split at h <;> omega

/-- The two copies cannot have one offset with both copies outside the arc and another
offset with both copies inside it. -/
theorem no_cross {S L a1 a2 c l j1 j2 : Nat} (hS : 0 < S) (hcS : c ≤ S)
    (hj1 : j1 < L) (hj2 : j2 < L)
    (disj : ∀ i < L, ∀ i' < L, (a1 + i) % S ≠ (a2 + i') % S)
    (o1 : l ≤ ((a1 + j1) % S + c) % S) (o2 : l ≤ ((a2 + j1) % S + c) % S)
    (i1 : ((a1 + j2) % S + c) % S < l) (i2 : ((a2 + j2) % S + c) % S < l) : False := by
  rw [shift] at o1 o2 i1 i2
  rcases Nat.lt_trichotomy j1 j2 with h | h | h
  · have ej : j1 + (j2 - j1) = j2 := by omega
    obtain ⟨t1, _, ht1, e1⟩ := entry (a1 + c) S l j1 hS (j2 - j1) o1 (by rw [ej]; exact i1)
    obtain ⟨t2, _, ht2, e2⟩ := entry (a2 + c) S l j1 hS (j2 - j1) o2 (by rw [ej]; exact i2)
    rw [← shift] at e1 e2
    exact disj (j1 + t1) (by omega) (j1 + t2) (by omega)
      (phase_inj (Nat.mod_lt _ hS) (Nat.mod_lt _ hS) hcS (by rw [e1, e2]))
  · subst h; omega
  · have ej : j2 + (j1 - j2) = j1 := by omega
    obtain ⟨t1, _, ht1, e1⟩ := exit (a1 + c) S l j2 hS (j1 - j2) i1 (by rw [ej]; exact o1)
    obtain ⟨t2, _, ht2, e2⟩ := exit (a2 + c) S l j2 hS (j1 - j2) i2 (by rw [ej]; exact o2)
    rw [← shift] at e1 e2
    exact disj (j2 + t1) (by omega) (j2 + t2) (by omega)
      (phase_inj (Nat.mod_lt _ hS) (Nat.mod_lt _ hS) hcS (by rw [e1, e2]))


/-- Membership in the cyclic interval of length `l` starting at `p`. -/
abbrev inI (S p l x : ℕ) : Prop := (x + (S - p % S)) % S < l

theorem exists_shift {S : ℕ} (hS : 0 < S) (u v : ℕ) : ∃ i < S, (u + i) % S = v % S := by
  have hu := Nat.mod_lt u hS
  have hv := Nat.mod_lt v hS
  by_cases h : u % S ≤ v % S
  · refine ⟨v % S - u % S, by omega, ?_⟩
    rw [← Nat.mod_add_mod, show u % S + (v % S - u % S) = v % S by omega, Nat.mod_mod]
  · refine ⟨v % S + S - u % S, by omega, ?_⟩
    rw [← Nat.mod_add_mod, show u % S + (v % S + S - u % S) = v % S + S by omega,
      Nat.add_mod_right, Nat.mod_mod]

theorem copy_inj {S L : ℕ} (hLS : L ≤ S) (a : ℕ) {i i' : ℕ} (hi : i < L) (hi' : i' < L)
    (h : (a + i) % S = (a + i') % S) : i = i' := by
  have h2 : Nat.ModEq S (a + i) (a + i') := h
  have h3 := Nat.ModEq.add_left_cancel' a h2
  unfold Nat.ModEq at h3
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3

/-- **Arc-loss lemma** (n-2c042a003c (6b)). -/
theorem arc_loss {S : ℕ} (hS : 0 < S) (w : Fin S → Bool) {lam : ℝ} (hlam : 0 ≤ lam)
    (W : List Bool) (a1 a2 : ℕ)
    (occ1 : ∀ j (h : j < W.length), w ⟨(a1 + j) % S, Nat.mod_lt _ hS⟩ = W.get ⟨j, h⟩)
    (occ2 : ∀ j (h : j < W.length), w ⟨(a2 + j) % S, Nat.mod_lt _ hS⟩ = W.get ⟨j, h⟩)
    (disj : ∀ i < W.length, ∀ i' < W.length, (a1 + i) % S ≠ (a2 + i') % S)
    (p l : ℕ) (hl : l ≤ S) :
    min (lam * ((Finset.univ.filter fun j : Fin W.length => W.get j = true).card : ℝ))
        ((Finset.univ.filter fun j : Fin W.length => W.get j = false).card : ℝ) ≤
      ((Finset.univ.filter fun x : Fin S => inI S p l x ∧ w x = false).card : ℝ) +
        lam * ((Finset.univ.filter fun x : Fin S => ¬ inI S p l x ∧ w x = true).card : ℝ) := by
  have hpS := Nat.mod_lt p hS
  have hcS : S - p % S ≤ S := Nat.sub_le _ _
  -- the block is no longer than the circle
  have hLS : W.length ≤ S := by
    by_contra hcon
    obtain ⟨i, hi, hiq⟩ := exists_shift hS a1 a2
    exact disj i (by omega) 0 (by omega) (by rw [Nat.add_zero]; exact hiq)
  -- the dichotomy
  have key : (∀ j < W.length, inI S p l ((a1 + j) % S) ∨ inI S p l ((a2 + j) % S)) ∨
      (∀ j < W.length, ¬ inI S p l ((a1 + j) % S) ∨ ¬ inI S p l ((a2 + j) % S)) := by
    by_contra hcon
    simp only [not_or, not_forall, not_not, exists_prop] at hcon
    obtain ⟨⟨j1, hj1, o1, o2⟩, ⟨j2, hj2, i1, i2⟩⟩ := hcon
    exact no_cross hS hcS hj1 hj2 disj (Nat.le_of_not_lt o1) (Nat.le_of_not_lt o2) i1 i2
  have hO : (0 : ℝ) ≤ lam * ((Finset.univ.filter fun x : Fin S =>
      ¬ inI S p l x ∧ w x = true).card : ℝ) := mul_nonneg hlam (Nat.cast_nonneg _)
  have hT : (0 : ℝ) ≤ ((Finset.univ.filter fun x : Fin S =>
      inI S p l x ∧ w x = false).card : ℝ) := Nat.cast_nonneg _
  rcases key with hA | hB
  · -- every offset has a copy inside: inject the `false` letters into `I`
    let g : Fin W.length → Fin S := fun j =>
      if inI S p l ((a1 + j) % S) then ⟨(a1 + j) % S, Nat.mod_lt _ hS⟩
      else ⟨(a2 + j) % S, Nat.mod_lt _ hS⟩
    have hcard : (Finset.univ.filter fun j : Fin W.length => W.get j = false).card ≤
        (Finset.univ.filter fun x : Fin S => inI S p l x ∧ w x = false).card := by
      apply Finset.card_le_card_of_injOn g
      · intro j hj
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj ⊢
        by_cases hx : inI S p l ((a1 + j) % S)
        · have hg : g j = ⟨(a1 + j) % S, Nat.mod_lt _ hS⟩ := if_pos hx
          rw [hg]
          exact ⟨hx, by rw [occ1 j j.2]; exact hj⟩
        · have hg : g j = ⟨(a2 + j) % S, Nat.mod_lt _ hS⟩ := if_neg hx
          rw [hg]
          exact ⟨(hA j j.2).resolve_left hx, by rw [occ2 j j.2]; exact hj⟩
      · intro j _ j' _ hjj
        simp only [g] at hjj
        split_ifs at hjj
        all_goals first
          | exact Fin.ext (copy_inj hLS a1 j.2 j'.2 (Fin.mk.inj_iff.mp hjj))
          | exact Fin.ext (copy_inj hLS a2 j.2 j'.2 (Fin.mk.inj_iff.mp hjj))
          | exact absurd (Fin.mk.inj_iff.mp hjj) (disj j j.2 j' j'.2)
          | exact absurd (Fin.mk.inj_iff.mp hjj).symm (disj j' j'.2 j j.2)
    have hc : ((Finset.univ.filter fun j : Fin W.length => W.get j = false).card : ℝ) ≤
        ((Finset.univ.filter fun x : Fin S => inI S p l x ∧ w x = false).card : ℝ) := by
      exact_mod_cast hcard
    exact (min_le_right _ _).trans (hc.trans (le_add_of_nonneg_right hO))
  · -- every offset has a copy outside: inject the `true` letters into the complement
    let g : Fin W.length → Fin S := fun j =>
      if ¬ inI S p l ((a1 + j) % S) then ⟨(a1 + j) % S, Nat.mod_lt _ hS⟩
      else ⟨(a2 + j) % S, Nat.mod_lt _ hS⟩
    have hcard : (Finset.univ.filter fun j : Fin W.length => W.get j = true).card ≤
        (Finset.univ.filter fun x : Fin S => ¬ inI S p l x ∧ w x = true).card := by
      apply Finset.card_le_card_of_injOn g
      · intro j hj
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj ⊢
        by_cases hx : ¬ inI S p l ((a1 + j) % S)
        · have hg : g j = ⟨(a1 + j) % S, Nat.mod_lt _ hS⟩ := if_pos hx
          rw [hg]
          exact ⟨hx, by rw [occ1 j j.2]; exact hj⟩
        · have hg : g j = ⟨(a2 + j) % S, Nat.mod_lt _ hS⟩ := if_neg hx
          rw [hg]
          exact ⟨(hB j j.2).resolve_left hx, by rw [occ2 j j.2]; exact hj⟩
      · intro j _ j' _ hjj
        simp only [g] at hjj
        split_ifs at hjj
        all_goals first
          | exact Fin.ext (copy_inj hLS a1 j.2 j'.2 (Fin.mk.inj_iff.mp hjj))
          | exact Fin.ext (copy_inj hLS a2 j.2 j'.2 (Fin.mk.inj_iff.mp hjj))
          | exact absurd (Fin.mk.inj_iff.mp hjj) (disj j j.2 j' j'.2)
          | exact absurd (Fin.mk.inj_iff.mp hjj).symm (disj j' j'.2 j j.2)
    have hc : ((Finset.univ.filter fun j : Fin W.length => W.get j = true).card : ℝ) ≤
        ((Finset.univ.filter fun x : Fin S => ¬ inI S p l x ∧ w x = true).card : ℝ) := by
      exact_mod_cast hcard
    have hc' := mul_le_mul_of_nonneg_left hc hlam
    exact (min_le_left _ _).trans (hc'.trans (le_add_of_nonneg_left hT))

#print axioms no_cross
#print axioms arc_loss

end CollatzConjecture.ArcLoss
