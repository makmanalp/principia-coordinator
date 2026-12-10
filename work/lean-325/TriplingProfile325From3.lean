import Mathlib
import Collatz.Community.Ledger.TriplingProfile325From3A
import Collatz.Community.Ledger.TriplingProfile325From3B

/-! # Profile (3;2,5) from the three rows (2;2,4), (3;0,3), (3;1,4)

`relative`: for every `T`-invariant `P`, if `QS P c` holds at every positive `c` in the classes
`244 mod 288` (2;2,4), `91 mod 144` (3;0,3), `82 mod 288` (3;1,4), then `QS P (460 + 576 k)` for every `k`.
No other row is used. The checker is in `TriplingProfile325From3Core`, the certificate (667 leaves, Lean replay of the relative cover
`325_from_224.303.314.tsv`, cover 14 of findings n-8fa8b0033b) in `TriplingProfile325From3A` and `TriplingProfile325From3B`. -/

namespace CollatzConjecture.TriplingProfile325From3
open TriplingAffineRoute TriplingTowerForkRoute

/-- The residue tree over `k`. -/
def rootS : SevenTree := (.two (.two (.two c0 (.two c1 c2)) (.two (.two c3 (.three c4 c5 (.three c6 c7 c8))) (.two c9 c10))) (.two (.two (.two (.three c11 c12 (.two c13 c14)) (.three c15 c16 c17)) (.two c18 (.three c19 c20 c21))) (.two (.two c22 c23) (.two c24 (.three c25 (.three c26 c27 (.three c28 (.two (.two (.two c29 c30) c31) c32) c33)) c34)))))

theorem acceptedS : checkS rootS 0 1 = true := (twoS (a := 0) (s := 1) (twoS (a := 0) (s := 2) (twoS (a := 0) (s := 4) ok0 (twoS (a := 4) (s := 8) ok1 ok2)) (twoS (a := 2) (s := 4) (twoS (a := 2) (s := 8) ok3 (threeS (a := 10) (s := 16) ok4 ok5 (threeS (a := 42) (s := 48) ok6 ok7 ok8))) (twoS (a := 6) (s := 8) ok9 ok10))) (twoS (a := 1) (s := 2) (twoS (a := 1) (s := 4) (twoS (a := 1) (s := 8) (threeS (a := 1) (s := 16) ok11 ok12 (twoS (a := 33) (s := 48) ok13 ok14)) (threeS (a := 9) (s := 16) ok15 ok16 ok17)) (twoS (a := 5) (s := 8) ok18 (threeS (a := 13) (s := 16) ok19 ok20 ok21))) (twoS (a := 3) (s := 4) (twoS (a := 3) (s := 8) ok22 ok23) (twoS (a := 7) (s := 8) ok24 (threeS (a := 15) (s := 16) ok25 (threeS (a := 31) (s := 48) ok26 ok27 (threeS (a := 127) (s := 144) ok28 (twoS (a := 271) (s := 432) (twoS (a := 271) (s := 864) (twoS (a := 271) (s := 1728) ok29 ok30) ok31) ok32) ok33)) ok34)))))

/-! ## The relative theorem -/

/-- Local form: `QS P B` at a (3;2,5) parent `B = 460 + 576 k` from `QS P c` at the three-row parents
`c < 3641 B` and at the (3;2,5) parents `c < B`. -/
theorem local_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (prof : ∀ c, 0 < c → inS c = true → c < 3641*(460+576*k) → QS P c)
    (own : ∀ c, 0 < c → c % 576 = 460 → c < 460+576*k → QS P c) : QS P (460+576*k) :=
  checkS_sound hp rootS 0 1 k acceptedS (by decide) (Nat.mod_one k) ⟨prof, own⟩

/-- Row (3;2,5) from the three rows (2;2,4) (3;0,3) (3;1,4). -/
theorem relative {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ c, 0 < c → (c%288 = 244 ∨ c%144 = 91 ∨ c%288 = 82) →
      (P c ↔ P (9*c-1))) :
    ∀ k, P (460+576*k) ↔ P (9*(460+576*k)-1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    apply local_step hp k
    · intro c pc hc _
      apply h c pc
      simp only [inS, Bool.or_eq_true, beq_iff_eq] at hc
      omega
    · intro c _ hc hlt
      obtain ⟨j, rfl⟩ : ∃ j, c = 460 + 576*j := ⟨c/576, by omega⟩
      exact ih j (by omega)

#print axioms relative

end CollatzConjecture.TriplingProfile325From3
