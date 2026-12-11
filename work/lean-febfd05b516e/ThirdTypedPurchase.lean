import Collatz.Community.Ledger.DeepTypedPurchase
import Collatz.Community.Ledger.ThirdTypedWords
namespace CollatzConjecture.ThirdTypedPurchase
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open DeepTypedWords (cheap units fifth)
open ThirdTypedWords (gain)
open EightGateMixedRow (source)
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
open private tariff from Collatz.Community.Ledger.DeepTypedPurchase
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

theorem fee {q n : ℕ} (ok : cheap (source q) (gain q) n) :
    gain q*W n<W (source q) := by
  obtain ⟨_,_,known,cost⟩:=ok
  have cap:=cap_rank 1 n (by decide)
  change W n≤2097152000*rank n at cap
  rw [tariff known] at cap
  have bound:=Nat.mul_lt_mul_of_pos_left cost (by decide : 0<2097152000)
  rw [EightGateOuterPurchase.price]
  calc
    gain q*W n ≤ gain q*(2097152000*(units (n%576)*n)) := Nat.mul_le_mul_left _ cap
    _ = 2097152000*(gain q*units (n%576)*n) := by ring
    _ < 2097152000*(fifth*source q) := bound
    _ = ExactEvenGatePrice.rate*source q := by rw [←Nat.mul_assoc];rfl

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {q B : ℕ}
    (fit : W (source q)≤ gain q*W B) (outer : TriplingAgreementBelowWith W P B) :
    P (source q) ↔ P (9*source q-1) := by
  apply ThirdTypedWords.cover inv q
  intro n cheap
  exact outer n cheap.1 cheap.2.1 (Nat.lt_of_mul_lt_mul_left ((fee cheap).trans_le fit))

def frontier (B : ℕ) := (DeepTypedPurchase.frontier B).filter fun d =>
  ¬(d%3456=298 ∧ W d≤ gain (d/3456)*W B)

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    (∀ B, Bottom B → TriplingAgreementBelowWith W P B → ∀ d∈frontier B,P d ↔ P (9*d-1)) := by
  constructor
  · intro all B bot outer d mem
    exact (DeepTypedPurchase.criterion inv).mp all B bot outer d (mem_filter.mp mem).1
  intro all
  apply (DeepTypedPurchase.criterion inv).mpr
  intro B bot outer d mem
  by_cases fits : d%3456=298 ∧ W d≤ gain (d/3456)*W B
  · let q:=d/3456
    have form : d=source q := by dsimp [source,q];omega
    have ok : W (source q)≤ gain q*W B := form ▸ fits.2
    rw [form];exact pay inv ok outer
  exact all B bot outer d (mem_filter.mpr ⟨mem,fits⟩)

theorem count {B : ℕ} (large : WholeParentPowerBlocks.cutoff≤196609*ScaledOuterTrajectories.top B) :
    (frontier B).card^20≤ WholeParentPowerBlocks.constant*(196609*ScaledOuterTrajectories.top B)^19 :=
  (Nat.pow_le_pow_left (card_filter_le ..) 20).trans (DeepTypedPurchase.count large)

#print axioms fee
#print axioms pay
#print axioms criterion
end CollatzConjecture.ThirdTypedPurchase
