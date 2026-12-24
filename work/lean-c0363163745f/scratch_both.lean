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

/-- The class of the rejected arm (in the relation "every paying label agrees")
has a member `n` with `s.m ≤ n ≤ 27*min s.x s.z ≤ 120*s.m`. Paper proof: Dingus203,
n-bac870a679 §2 (corollary); the last step is `Balance.early`. -/
theorem U.entry_class (u : U s) :
    ∃ n, 0<n ∧ s.m ≤ n ∧ n ≤ 27*min s.x s.z ∧ n ≤ 120*s.m ∧
      ∀ P : ℕ → Prop, Inv P → Below rank P s.d →
        Below PowerDoorOrder.rank P s.b → (P n ↔ P s.y) := by
  let E : ℕ → Prop := fun k => ∀ P : ℕ → Prop, Inv P → Below rank P s.d →
    Below PowerDoorOrder.rank P s.b → (P k ↔ P s.y)
  let P₀ : ℕ → Prop := fun k => ¬E k
  have i₀ : Inv P₀ := fun k => not_congr
    ⟨fun e P i l r => (i k).symm.trans (e P i l r),
     fun e P i l r => (i k).trans (e P i l r)⟩
  have l₀ : Below rank P₀ s.d := fun c p a lt => not_congr
    ⟨fun e P i l r => (l c p a lt).symm.trans (e P i l r),
     fun e P i l r => (l c p a lt).trans (e P i l r)⟩
  have r₀ : Below PowerDoorOrder.rank P₀ s.b := fun c p a lt => not_congr
    ⟨fun e P i l r => (r c p a lt).symm.trans (e P i l r),
     fun e P i l r => (r c p a lt).trans (e P i l r)⟩
  have fr := u.frame
  have ny : ¬s.P s.y := u.bad (Or.inr (Or.inl rfl))
  have o₀ : P₀ 1 := fun e =>
    ny ((e s.P fr.inv fr.one fr.two).mp (fr.first.earlier 1 Nat.one_pos u.hi))
  have h₀ : P₀ s.a := fun e =>
    ny ((e s.P fr.inv fr.one fr.two).mp PowerPairedLists.Prove.base)
  have n₀ : ¬P₀ s.y := fun c => c (fun _ _ _ _ => Iff.rfl)
  have lo : ∀ n, 0<n → E n → s.m ≤ n := fun n p e => by
    by_contra lt
    exact ny ((e s.P fr.inv fr.one fr.two).mp (fr.first.earlier n p (by omega)))
  have early := u.balance.early
  obtain ⟨t,ho,hk,hc⟩ := u.entry i₀ l₀ r₀ o₀ h₀ n₀
  have tp : 0<t := by omega
  rcases hc with ⟨_,q⟩|⟨_,q⟩
  · have e : E (27*t) := not_not.mp q
    exact ⟨27*t, by omega, lo _ (by omega) e, by omega, by omega, e⟩
  · have e : E (9*t) := not_not.mp q
    exact ⟨9*t, by omega, lo _ (by omega) e, by omega, by omega, e⟩

end CollatzConjecture.PowerPairedGaps
