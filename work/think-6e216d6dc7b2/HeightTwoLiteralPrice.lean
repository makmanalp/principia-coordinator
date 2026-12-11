import Collatz.Community.Ledger.TernaryDonorPurchase
import Collatz.Community.Ledger.HeightThreeNormalForm

namespace CollatzConjecture.HeightTwoLiteralPrice
open TriplingNineStackedThree EvenCoverActualParent
set_option maxHeartbeats 1300000

def parent (q : ℕ) := 946+1152*q

theorem exact_height (q : ℕ) : parent q%288=82 ∧
    4 ∣ 46+162*(parent q/288) ∧ ¬8 ∣ 46+162*(parent q/288) := by
  unfold parent;omega

theorem all_parents {b : ℕ} (row : b%288=82) :
    (4 ∣ 46+162*(b/288) ∧ ¬8 ∣ 46+162*(b/288)) ↔ ∃ q,b=parent q := by
  constructor
  · intro h;use b/1152;unfold parent;omega
  rintro ⟨q,rfl⟩;exact (exact_height q).2

theorem price (q : ℕ) : W (parent q)=16384000*parent q := by
  let b:=parent q
  obtain ⟨row,four,eight⟩:=exact_height q
  have bot : Bottom b := Or.inr (Or.inr row)
  have no224 : b%288≠244 := by change b%288=82 at row;omega
  have no303 : b%144≠91 := by change b%288=82 at row;omega
  have ext : ThreeExtendedSkipRank.W b=16384*b := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨bad,_,_⟩|⟨bad,_⟩|⟨_,large⟩)
      · exact off bot
      · exact no224 bad
      · exact no303 bad
      exact eight ((by decide +kernel : (8:ℕ)∣2^22).trans large)),
      ite_eq_left ⟨row,four,eight⟩,ThreeOriginalPrices.rank_bottom b bot]
  change ThreeLow224RankWindow.W 1 b=16384000*b
  unfold ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩;exact no224 bad)]
  split <;> rw [ext] <;> ring

theorem donor {c : ℕ} (hit : (c%144=91 ∧ c%128≠43) ∨ c%576=244) : W c=81000*c := by
  rcases hit with ⟨r,p⟩|r
  · exact TernaryDonorPurchase.price r p
  have eq : c=HeightThreeNormalForm.source (c/576) := by unfold HeightThreeNormalForm.source;omega
  simpa only [←eq] using HeightThreeNormalForm.price (c/576)

#print axioms all_parents
#print axioms price
#print axioms donor
end CollatzConjecture.HeightTwoLiteralPrice
