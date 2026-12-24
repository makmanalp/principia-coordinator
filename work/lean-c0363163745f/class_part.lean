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
