/-! ## The relative theorem -/

/-- Local form: `QS P B` at a (2;1,4) parent `B = 10 + 144 k` from `QS P c` at the seven-class parents
`c < 24583 B` and at the (2;1,4) parents `c < B`. -/
theorem local_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (prof : ∀ c, 0 < c → inS c = true → c < 24583*(10+144*k) → QS P c)
    (own : ∀ c, 0 < c → c % 144 = 10 → c < 10+144*k → QS P c) : QS P (10+144*k) :=
  checkS_sound hp rootS 0 1 k acceptedS (by decide) (Nat.mod_one k) ⟨prof, own⟩

/-- Row (2;1,4) from the seven rows (2;1,3) (2;2,4) (2;3,5) (3;0,3) (3;1,3) (3;1,4) (3;2,5). -/
theorem relative {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ c, 0 < c → (c%144 = 46 ∨ c%288 = 244 ∨ c%576 = 568 ∨ c%144 = 91 ∨ c%288 = 118 ∨
      c%288 = 82 ∨ c%576 = 460) → (P c ↔ P (9*c-1))) :
    ∀ k, P (10+144*k) ↔ P (9*(10+144*k)-1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    apply local_step hp k
    · intro c pc hc _
      apply h c pc
      simp only [inS, Bool.or_eq_true, beq_iff_eq] at hc
      omega
    · intro c _ hc hlt
      obtain ⟨j, rfl⟩ : ∃ j, c = 10 + 144*j := ⟨c/144, by omega⟩
      exact ih j (by omega)

#print axioms relative

end CollatzConjecture.TriplingProfile214Seven
