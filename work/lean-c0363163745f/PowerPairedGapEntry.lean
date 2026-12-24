import Collatz.Ledger.PowerPairedGapSite

/-!
# Entry lemma for a retained S46 site

For `u : U s` and a label `P` with the three paid fields of
`PowerTwinPrice.Closed` (`Inv`, both `Below` prefixes), containing `1` and the
seed `s.a` but not the rejected arm `s.y`, some odd `t ≤ min s.x s.z` separates
`9*t` from `27*t`. Paper proof: Dingus203, n-bac870a679 §2 (Lean: Pandoro440).
-/
namespace CollatzConjecture.PowerPairedGaps
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open PowerTradedRank (rank)
open PowerTwinPrice (Reach Closed)

variable {s : Data}

/-- The diagonal reach at `min s.x s.z` (the `diagonal` field of a corner). -/
theorem U.diagonal (u : U s) :
    Reach s.d s.b s.a (min s.x s.z) (min s.x s.z) s.y := by
  have L := u.site.legs
  rcases lt_trichotomy s.x s.z with h|h|h
  · obtain ⟨p,q⟩ := u.site.cheaper_up h
    have e : min s.x s.z = s.x := min_eq_left h.le
    rw [e]
    have p' := p.mono (Nat.sub_le s.x 1) (Nat.sub_le s.x 1)
    have q' := q.mono (Nat.sub_le s.x 1) (Nat.sub_le s.x 1)
    exact (Reach.up L.up_odd le_rfl p').trans q'
  · subst h
    rw [min_self]
    have p' := L.up_in.mono (Nat.sub_le s.x 1) (Nat.sub_le s.x 1)
    have q' := L.up_out.mono (Nat.sub_le s.x 1) (Nat.sub_le s.x 1)
    exact (Reach.up L.up_odd le_rfl p').trans q'
  · obtain ⟨p,q⟩ := u.site.cheaper_down h
    have e : min s.x s.z = s.z := min_eq_right h.le
    rw [e]
    have p' := p.mono (Nat.sub_le s.z 1) (Nat.sub_le s.z 1)
    have q' := q.mono (Nat.sub_le s.z 1) (Nat.sub_le s.z 1)
    exact (Reach.down L.down_odd le_rfl p').trans q'

theorem U.entry (u : U s) {P : ℕ → Prop} (i : Inv P) (l : Below rank P s.d)
    (r : Below PowerDoorOrder.rank P s.b) (o : P 1) (h : P s.a) (n : ¬P s.y) :
    ∃ t, t%2=1 ∧ t ≤ min s.x s.z ∧
      ((P (9*t) ∧ ¬P (27*t)) ∨ (P (27*t) ∧ ¬P (9*t))) := by
  by_contra c
  apply n
  have g : Closed s.d s.b (min s.x s.z) (min s.x s.z) P :=
    ⟨o, i, l, r,
      fun t ho hk p9 => by
        by_contra q
        exact c ⟨t, ho, hk, .inl ⟨p9, q⟩⟩,
      fun t ho hk p27 => by
        by_contra q
        exact c ⟨t, ho, hk, .inr ⟨p27, q⟩⟩⟩
  exact u.diagonal.sound g h

end CollatzConjecture.PowerPairedGaps
