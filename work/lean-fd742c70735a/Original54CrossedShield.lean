import Collatz.Community.Ledger.Original54Crossed
import Collatz.Community.Ledger.Row314SmallerTransfers

/-! Rank-independent facts for two companion-five crossed-54 cells (v = 25, 33 of
`Original54Crossed.cell`), used to pay them at the common row-314 rank (note on part
think-067ad0c3c8ba). For every q the own-one helper `D v q` is live, ≡ 1 mod 9, lies in one
companion-six Foot congruence of a book other than b81_28 (so it is a `LegacyH1` seed of
`Row314RebookedFootprints.Shield`), and is below the caller with the cell's margin. -/

namespace CollatzConjecture.Original54CrossedShield

open Original54Crossed
open ThreeRow224Price (Live)

private theorem live_row (k : ℕ) (hv : ¬2^6∣46+162*k) (cv : ¬2^7∣56+216*k)
    (seed : ¬4^11∣3*(82+288*k)-278) : Live (82+288*k) := by
  refine ⟨Or.inr (Or.inr ⟨k,rfl,?_⟩),Or.inr (by omega)⟩
  rintro (e|e|⟨g,w,eq,_⟩)
  · exact hv e
  · exact cv e
  · apply seed
    obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow 4 (by omega : 11≤g+11))
    exact ⟨v*w,by rw [hv,Nat.mul_assoc] at eq; omega⟩

theorem D25 (q : ℕ) : D 25 q = 82+288*(49860528674+440301256704*q) := by
  show 14359832258194+126806761930752*q = _; omega
theorem B25 (q : ℕ) : B 25 q = 143436361358386+1266637395197952*q := rfl
theorem D33 (q : ℕ) : D 33 q = 82+288*(159364921626+330225942528*q) := by
  show 45897097428370+95105071448064*q = _; omega
theorem B33 (q : ℕ) : B 33 q = 152817770515762+316659348799488*q := rfl

/-- Cell 25: helper live, in the b81_37 Foot congruence 304786 mod 663552, margin 9. -/
theorem cell25 (q : ℕ) :
    Live (D 25 q) ∧ D 25 q % 663552 = 304786 ∧ D 25 q % 9 = 1 ∧ 0 < D 25 q ∧
      9 * D 25 q < B 25 q ∧ B 25 q % 2304 = 2098 := by
  rw [D25, B25]
  exact ⟨live_row _ (by omega) (by omega) (by omega), by omega, by omega, by omega, by omega, by omega⟩

/-- Cell 33: helper live, in the b729_491 Foot congruence 18107794 mod 26873856, margin 3. -/
theorem cell33 (q : ℕ) :
    Live (D 33 q) ∧ D 33 q % 26873856 = 18107794 ∧ D 33 q % 9 = 1 ∧ 0 < D 33 q ∧
      3 * D 33 q < B 33 q ∧ B 33 q % 2304 = 2098 := by
  rw [D33, B33]
  exact ⟨live_row _ (by omega) (by omega) (by omega), by omega, by omega, by omega, by omega, by omega⟩

#print axioms cell25
#print axioms cell33
end CollatzConjecture.Original54CrossedShield
