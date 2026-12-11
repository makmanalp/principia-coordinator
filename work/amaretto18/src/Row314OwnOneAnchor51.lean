import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Row314OwnThreeCore

/-! Row 314 own height one, anchor class 2^51 ∣ 3h+2 (note n-bd43bdc1e8, part lean-5ad249f205f2).
For h = 750599937895082 + 2^51 z, B = 82+288h and the companion-five helper
c = 14155776 B + 289723186 = 3060093480899528831062834 + 9180280442698590295425024 z:
T^37 B = T^56 c and T^56 (9B-1) = T^75 (9c-1), c ≡ 1 mod 9, c ≡ 2098 mod 2304,
c ≡ 6607666 mod 2^20·3^3 (an ExtraCheap gate, hence LowDonors/Floor), c live and not Raised,
c < 2^30 B. Hence `Row314CommonRank.Paid W h` at every weight with W c < W B. -/

namespace CollatzConjecture.Row314OwnOneAnchor51

open ThreeRow224Price (Live)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

abbrev hh (z : ℕ) : ℕ := 750599937895082+2251799813685248*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z
abbrev cc (z : ℕ) : ℕ := 14155776*BB z+289723186

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left,right,head,rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

private abbrev fa : TriplingLowerAffineForm := ⟨216172782113783698,648518346341351424⟩
private abbrev fc : TriplingLowerAffineForm := ⟨3060093480899528831062834,9180280442698590295425024⟩

private theorem eB (z : ℕ) : BB z = fa.value z := by
  dsimp [BB, hh, fa, TriplingLowerAffineForm.value]; omega
private theorem ec (z : ℕ) : cc z = fc.value z := by
  dsimp [cc, BB, hh, fc, TriplingLowerAffineForm.value]; omega

theorem low_arm (z : ℕ) : shortcutStep^[37] (BB z) = shortcutStep^[56] (cc z) := by
  rw [eB, ec]; exact joinEq (i:=37) (j:=56) (by decide +kernel) z

theorem high_arm (z : ℕ) : shortcutStep^[56] (9*BB z-1) = shortcutStep^[75] (9*cc z-1) := by
  rw [eB, ec, ← upper_value (a:=fa) (by decide) z, ← upper_value (a:=fc) (by decide) z]
  exact joinEq (i:=56) (j:=75) (by decide +kernel) z

theorem helper_facts (z : ℕ) :
    cc z % 9 = 1 ∧ cc z % 2304 = 2098 ∧ cc z % 28311552 = 6607666 ∧ 0 < cc z ∧
      cc z < 2^30 * BB z ∧ (3*hh z+2) % 2251799813685248 = 0 ∧ hh z % 2 = 0 := by
  simp only [cc, BB, hh]; refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem not_raised (z : ℕ) : ¬Row314OwnThreeFourFive.Raised (cc z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cc, BB, hh]; omega

theorem helper_live (z : ℕ) : Live (cc z) := by
  have e : cc z = 82+288*(10625324586456697330079+31875973759370105192448*z) := by
    simp only [cc, BB, hh]; omega
  rw [e]
  refine ⟨Or.inr (Or.inr ⟨_,rfl,?_⟩),Or.inr (by omega)⟩
  rintro (e|e|⟨g,w,eq,_⟩)
  · omega
  · omega
  · obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow 4 (by omega : 11≤g+11))
    rw [hv, Nat.mul_assoc] at eq; omega

/-- The anchor class is paid (helper clause) at every weight that orders c below B. -/
theorem paid {W : ℕ → ℕ} (z : ℕ) (order : W (cc z) < W (BB z)) :
    Row314CommonRank.Paid W (hh z) := by
  obtain ⟨m9,_,_,pos,_⟩ := helper_facts z
  exact Or.inr (Or.inr (Or.inl ⟨cc z, pos, m9, order,
    ⟨37,56,low_arm z⟩, ⟨56,75,high_arm z⟩⟩))

#print axioms low_arm
#print axioms high_arm
#print axioms helper_facts
#print axioms not_raised
#print axioms helper_live
#print axioms paid
end CollatzConjecture.Row314OwnOneAnchor51
