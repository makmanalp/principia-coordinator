import Collatz.Community.Ledger.SuffixSafeWallet

/-! A forward-closed ordinary core preserves the exact suffix-safe distance.
Ordinary excursions outside the core can be deleted. The retained walks keep
their literal darts, lengths, price bounds, and suffix safety. -/

namespace CollatzConjecture.SuffixSafeWallet.FiniteCore

/-- Entry at the first vertex of a forward ordinary orbit that belongs to the core. -/
inductive Entry (C : Nat → Prop) : Nat → Nat → Prop
  | here {x} : C x → Entry C x x
  | step {x y} : ¬ C x → Entry C (shortcutStep x) y → Entry C x y

private theorem Entry.eq_of_mem {C : Nat → Prop} {x y : Nat}
    (entry : Entry C x y) (hx : C x) : x = y := by
  cases entry with
  | here => rfl
  | step outside _ => exact (outside hx).elim

private theorem Entry.after_step {C : Nat → Prop} {x y : Nat}
    (entry : Entry C x y) (hx : ¬ C x) : Entry C (shortcutStep x) y := by
  cases entry with
  | here inside => exact (hx inside).elim
  | step _ tail => exact tail

/-- All vertices of a literal walk belong to the specified core. -/
def inside (C : Nat → Prop) : Walk x y → Prop
  | .nil x => C x
  | .cons (x := x) _ tail => C x ∧ inside C tail

private theorem project_dart {C : Nat → Prop} {L x y root : Nat}
    (closed : ∀ k, C k → C (shortcutStep k))
    (gates : ∀ B, 0 < B → TriplingMersenneSupport.S B → B < L → C B ∧ C (9*B-1))
    (d : Dart x y) (cheap : d.col.price < L) (entry : Entry C y root) :
    Entry C x root ∨ (C x ∧ C y ∧ y = root) := by
  cases d with
  | forward c =>
      cases c with
      | ordinary n hn =>
          by_cases hnC : C n
          · have ht := closed n hnC
            exact Or.inr ⟨hnC, ht, entry.eq_of_mem ht⟩
          · exact Or.inl (.step hnC entry)
      | gate B hb sparse =>
          have h := gates B hb sparse cheap
          exact Or.inr ⟨h.1, h.2, entry.eq_of_mem h.2⟩
  | backward c =>
      cases c with
      | ordinary n hn =>
          by_cases hnC : C n
          · exact Or.inr ⟨closed n hnC, hnC, entry.eq_of_mem hnC⟩
          · exact Or.inl (entry.after_step hnC)
      | gate B hb sparse =>
          have h := gates B hb sparse cheap
          exact Or.inr ⟨h.2, h.1, entry.eq_of_mem h.1⟩

/-- Delete only literal darts and preserve every price limit as well as safety. -/
theorem trim {C : Nat → Prop} {L x y : Nat}
    (closed : ∀ k, C k → C (shortcutStep k))
    (gates : ∀ B, 0 < B → TriplingMersenneSupport.S B → B < L → C B ∧ C (9*B-1))
    (goalInside : C y) (p : Walk x y) (safe : p.safe) (priced : p.allBelow L) :
    ∃ root, Entry C x root ∧ ∃ q : Walk root y,
      inside C q ∧ q.safe ∧ q.length ≤ p.length ∧
      ∀ cap, p.allBelow cap → q.allBelow cap := by
  induction p with
  | nil x =>
      exact ⟨x, .here goalInside, .nil x, goalInside, trivial, le_rfl, fun _ h => h⟩
  | @cons x y z d tail ih =>
      obtain ⟨root, entry, q, hq, qs, qlen, qcap⟩ := ih goalInside safe.2.2 priced.2
      rcases project_dart closed gates d priced.1 entry with skip | ⟨hx, hy, same⟩
      · exact ⟨root, skip, q, hq, qs, qlen.trans (Nat.le_succ _), fun cap h => qcap cap h.2⟩
      · subst root
        refine ⟨x, .here hx, .cons d q, ⟨hx, hq⟩, ?_, Nat.succ_le_succ qlen, ?_⟩
        · exact ⟨safe.1, qcap (cutoff x) safe.2.1, qs⟩
        · intro cap h
          exact ⟨h.1, qcap cap h.2⟩

/-- There is a minimum-length suffix-safe walk entirely in any such core. -/
theorem minimizing_walk_in_core (R : Reachability) {C : Nat → Prop} {n : Nat}
    (positive : 0 < n) (start : C n) (target : C 1)
    (closed : ∀ k, C k → C (shortcutStep k))
    (gates : ∀ B, 0 < B → TriplingMersenneSupport.S B → B < cutoff n → C B ∧ C (9*B-1)) :
    ∃ q : Walk n 1, inside C q ∧ q.safe ∧ q.length = distance R n := by
  obtain ⟨p, ps, plen⟩ := minimizing_walk R positive
  obtain ⟨root, entry, q, hq, qs, qlen, _⟩ := trim closed gates target p ps (p.allBelow_of_safe ps)
  have same := entry.eq_of_mem start
  subst root
  exact ⟨q, hq, qs, le_antisymm (qlen.trans_eq plen) (distance_le R positive q qs)⟩

/-- Largest literal gate price on a suffix, with zero for an empty suffix. -/
def peak : Walk x y → Nat
  | .nil _ => 0
  | .cons d tail => max d.col.price (peak tail)

theorem allBelow_iff_peak (p : Walk x y) {L : Nat} (positive : 0 < L) :
    p.allBelow L ↔ peak p < L := by
  induction p with
  | nil x => exact ⟨fun _ => positive, fun _ => trivial⟩
  | cons d tail ih =>
      change (d.col.price < L ∧ tail.allBelow L) ↔ max d.col.price (peak tail) < L
      rw [ih, max_lt_iff]

/-- Reverse search needs only the endpoint and the largest price on its suffix. -/
theorem safe_prepend_iff {x y z : Nat} (d : Dart x y) (tail : Walk y z) :
    (Walk.cons d tail).safe ↔ tail.safe ∧ max d.col.price (peak tail) < cutoff x := by
  have pos : 0 < cutoff x := Nat.mul_pos (by decide) d.start_pos
  change (d.col.price < cutoff x ∧ tail.allBelow (cutoff x) ∧ tail.safe) ↔
    tail.safe ∧ max d.col.price (peak tail) < cutoff x
  rw [allBelow_iff_peak tail pos, max_lt_iff]
  tauto


/-- A shorter suffix with a no-larger peak dominates all one-dart extensions. -/
theorem prepend_dominance {x y z : Nat} (d : Dart x y) (p q : Walk y z)
    (safe : (Walk.cons d p).safe) (qSafe : q.safe)
    (price : peak q ≤ peak p) (len : q.length ≤ p.length) :
    (Walk.cons d q).safe ∧ peak (Walk.cons d q) ≤ peak (Walk.cons d p) ∧
      (Walk.cons d q).length ≤ (Walk.cons d p).length := by
  have price' : max d.col.price (peak q) ≤ max d.col.price (peak p) :=
    max_le_max_left _ price
  exact ⟨(safe_prepend_iff d q).mpr
      ⟨qSafe, price'.trans_lt ((safe_prepend_iff d p).mp safe).2⟩,
    price', Nat.succ_le_succ len⟩

#print axioms trim
#print axioms minimizing_walk_in_core
#print axioms safe_prepend_iff
#print axioms prepend_dominance

end CollatzConjecture.SuffixSafeWallet.FiniteCore
