import Collatz.Community.Ledger.ExactGateMeetWord314

/-!
# Row 314: the centre cylinder `h ≡ -1 (mod 9*2^33)` is paid at the unchanged rank

Formalizes Theorem A (section 3) of `@mali`'s findings note `n-9faa38475b` (Fable 5.2 worker
Dingus12), at the rank `W = EvenCoverActualParent.W`, using the meet-word engine of
`ExactGateMeetWord314` (`Form`, `Move`, `execWord`, `meet`).

For `z ≥ 1` put `C = 81*2^38*z - 206 = 82 + 288*(9*2^33*z - 1)`,
`A2 = 81*2^34*z - 44`, `A1 = 9*2^37*z - 44`, `G = 9*2^39*z - 53`. The orbit identities
`T^[14] C = T^[10] A2`, `T^[20] (9A2-1) = T^[23] (9A1-1)`, `T^[10] A1 = T^[12] G`,
`T^[36] (9G-1) = T^[35] (9C-1)` are the single word `word0` (forward runs, then the inverse
steps `E`/`O`, then the site moves `U` at `A2`, `N` at `A1`, `U` at `G`), and `word9 = [F 35]`.
The caller price is `W C = 16384000*C` (`h % 4 = 3`); the three helpers are Bottom sites
(rows 224, 224, 303) of price `81000*x`, certified by `siteK`, each below `W C`.
The engine needs `3 ≤ c` in every site form, so `z = 3*w + s + 1` is split by `s < 3`.

## Main results
* `priceC`: `W b = 16384000*b` on row 314 with `(b/288) % 4 = 3`.
* `pay0`, `pay1`, `pay2`: the cylinder `2^38*3^5*w + C_s` satisfies `P B ↔ P (9B-1)`.
* `pay_h`: for every `h` with `9*2^33 ∣ h+1`, `P (82+288h) ↔ P (9*(82+288h)-1)` from `inv`
  and `TriplingAgreementBelowWith W P (82+288h)`.
* `criterion_without_centre`: `ExactGateMeetWord314.RemainingWithout55` with the centre
  cylinder also removed from the row-314 clause.
-/

namespace CollatzConjecture.Row314CentreCylinder

open Function TriplingNineStackedThree
open EvenCoverActualParent (W)
open ExactGateMeetWord314 (Form Move execWord meet)
open private moderate314 from Collatz.Community.Ledger.ThreeExtendedSkipRank

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

/-- Exact price of a row-314 parent with `h % 4 = 3` (the `16384` branch). -/
theorem priceC {b : ℕ} (blk : b % 288 = 82) (phase : (b / 288) % 4 = 3) :
    W b = 16384000 * b := by
  obtain ⟨h, rfl⟩ : ∃ h, b = 82 + 288 * h := ⟨b / 288, by omega⟩
  have q : (82 + 288 * h) / 288 = h := by omega
  rw [q] at phase
  have old : ThreeExtendedSkipRank.W (82 + 288 * h) = 16384 * (82 + 288 * h) :=
    moderate314 h phase
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad, _⟩; omega),
    ite_eq_right (by rintro (⟨bad, _⟩ | ⟨_, _, bad⟩) <;> omega), old]
  ring

def word0 : List Move := [.F 14, .O, .O, .O, .E, .E, .E, .E, .O, .E, .E, .U, .F 20, .O, .E, .O, .E, .E, .O, .O, .E, .E, .O, .E, .E, .E, .O, .O, .E, .O, .E, .O, .E, .E, .O, .O, .N, .F 10, .E, .E, .E, .E, .O, .E, .E, .E, .O, .E, .O, .O, .U, .F 36]

def word9 : List Move := [.F 35]

/-- Generic payment of one sub-cylinder `2^38*3^5*w + c` from the two word runs. -/
theorem payGen {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {c : ℕ} {g : Form}
    (hc : c % 1152 = 946)
    (run0 : execWord (16384000 * (2 ^ 38 * 3 ^ 5)) (16384000 * c) word0 ⟨38, 5, c⟩ = some g)
    (run9 : execWord (16384000 * (2 ^ 38 * 3 ^ 5)) (16384000 * c) word9 ⟨38, 7, 9 * c - 1⟩ =
      some g)
    (w : ℕ) (below : TriplingAgreementBelowWith W P (2 ^ 38 * 3 ^ 5 * w + c)) :
    P (2 ^ 38 * 3 ^ 5 * w + c) ↔ P (9 * (2 ^ 38 * 3 ^ 5 * w + c) - 1) := by
  have split : (2:ℕ) ^ 38 * 3 ^ 5 * w = 1152 * (2 ^ 31 * 27 * w) := by ring
  have row : (2 ^ 38 * 3 ^ 5 * w + c) % 288 = 82 ∧
      ((2 ^ 38 * 3 ^ 5 * w + c) / 288) % 4 = 3 := by
    rw [split]
    generalize 2 ^ 31 * 27 * w = t
    omega
  have hW := priceC row.1 row.2
  refine meet inv hW below run0 run9 rfl ?_
  show 2 ^ 38 * 3 ^ 7 * w + (9 * c - 1) = 9 * (2 ^ 38 * 3 ^ 5 * w + c) - 1
  rw [show (2:ℕ) ^ 38 * 3 ^ 7 * w = 9 * (2 ^ 38 * 3 ^ 5 * w) by ring]
  generalize 2 ^ 38 * 3 ^ 5 * w = M
  omega

def c0 : ℕ := 22265110462258
def c1 : ℕ := 44530220924722
def c2 : ℕ := 66795331387186

private theorem run0_0 : execWord (16384000 * (2 ^ 38 * 3 ^ 5)) (16384000 * c0) word0
    ⟨38, 5, c0⟩ = some ⟨3, 26, 6778308875483⟩ := by decide +kernel
private theorem run9_0 : execWord (16384000 * (2 ^ 38 * 3 ^ 5)) (16384000 * c0) word9
    ⟨38, 7, 9 * c0 - 1⟩ = some ⟨3, 26, 6778308875483⟩ := by decide +kernel
private theorem run0_1 : execWord (16384000 * (2 ^ 38 * 3 ^ 5)) (16384000 * c1) word0
    ⟨38, 5, c1⟩ = some ⟨3, 26, 13556617751027⟩ := by decide +kernel
private theorem run9_1 : execWord (16384000 * (2 ^ 38 * 3 ^ 5)) (16384000 * c1) word9
    ⟨38, 7, 9 * c1 - 1⟩ = some ⟨3, 26, 13556617751027⟩ := by decide +kernel
private theorem run0_2 : execWord (16384000 * (2 ^ 38 * 3 ^ 5)) (16384000 * c2) word0
    ⟨38, 5, c2⟩ = some ⟨3, 26, 20334926626571⟩ := by decide +kernel
private theorem run9_2 : execWord (16384000 * (2 ^ 38 * 3 ^ 5)) (16384000 * c2) word9
    ⟨38, 7, 9 * c2 - 1⟩ = some ⟨3, 26, 20334926626571⟩ := by decide +kernel

theorem pay0 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (w : ℕ)
    (below : TriplingAgreementBelowWith W P (2 ^ 38 * 3 ^ 5 * w + c0)) :
    P (2 ^ 38 * 3 ^ 5 * w + c0) ↔ P (9 * (2 ^ 38 * 3 ^ 5 * w + c0) - 1) :=
  payGen inv (by unfold c0; decide) run0_0 run9_0 w below

theorem pay1 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (w : ℕ)
    (below : TriplingAgreementBelowWith W P (2 ^ 38 * 3 ^ 5 * w + c1)) :
    P (2 ^ 38 * 3 ^ 5 * w + c1) ↔ P (9 * (2 ^ 38 * 3 ^ 5 * w + c1) - 1) :=
  payGen inv (by unfold c1; decide) run0_1 run9_1 w below

theorem pay2 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (w : ℕ)
    (below : TriplingAgreementBelowWith W P (2 ^ 38 * 3 ^ 5 * w + c2)) :
    P (2 ^ 38 * 3 ^ 5 * w + c2) ↔ P (9 * (2 ^ 38 * 3 ^ 5 * w + c2) - 1) :=
  payGen inv (by unfold c2; decide) run0_2 run9_2 w below

private theorem split_h {h z : ℕ} (hz : h + 1 = 77309411328 * z) :
    ∃ w, (82 + 288 * h = 66795331387392 * w + c0) ∨
      (82 + 288 * h = 66795331387392 * w + c1) ∨ (82 + 288 * h = 66795331387392 * w + c2) := by
  unfold c0 c1 c2
  refine ⟨(z - 1) / 3, ?_⟩
  have zpos : 1 ≤ z := by
    rcases z with _ | z
    · omega
    · omega
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < 3 ∧ z = 3 * q + s + 1 := ⟨(z - 1) / 3, (z - 1) % 3, by omega, by omega⟩
  have hq : (3 * q + s + 1 - 1) / 3 = q := by omega
  rw [hq]
  interval_cases s
  · left; omega
  · right; left; omega
  · right; right; omega

/-- The centre cylinder `h ≡ -1 (mod 9*2^33)` of row 314 is paid at the unchanged rank `W`:
three smaller Bottom helpers join `B = 82+288h` to `9B-1`. -/
theorem pay_h {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {h : ℕ}
    (hd : 9 * 2 ^ 33 ∣ h + 1) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  obtain ⟨z, hz⟩ := hd
  rw [show (9:ℕ) * 2 ^ 33 = 77309411328 by norm_num] at hz
  have e : (2:ℕ) ^ 38 * 3 ^ 5 = 66795331387392 := by norm_num
  obtain ⟨w, h0 | h1 | h2⟩ := split_h hz
  · rw [h0, ← e] at below ⊢; exact pay0 inv w below
  · rw [h1, ← e] at below ⊢; exact pay1 inv w below
  · rw [h2, ← e] at below ⊢; exact pay2 inv w below

/-- `ExactGateMeetWord314.RemainingWithout55` with the centre cylinder `9*2^33 ∣ h+1` also
removed from the row-314 clause. -/
def RemainingWithoutCentre (P : ℕ → Prop) : Prop :=
  (∀ k, ¬ 2 ^ 19 ∣ 56 + 72 * k → ¬ ExactEvenGateCriterion.accepts (244 + 288 * k) →
    TriplingAgreementBelowWith W P (244 + 288 * k) →
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
  (∀ i, ¬ 2 ^ 23 ∣ 272 + 432 * i → ¬ ExactEvenGateCriterion.accepts (91 + 144 * i) →
    TriplingAgreementBelowWith W P (91 + 144 * i) →
    (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
  (∀ h, ¬ ((2 ^ 22 ∣ 46 + 162 * h) ∨ (2 ^ 61 ∣ 56 + 216 * h) ∨
      (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19)) →
    ¬ ExactEvenGateCriterion.accepts (82 + 288 * h) →
    ¬ 2 ^ 55 ∣ (82 + 288 * h + ExactGateLowCylindersOrbit.D314) →
    ¬ 9 * 2 ^ 33 ∣ h + 1 →
    TriplingAgreementBelowWith W P (82 + 288 * h) →
    (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))

/-- Global residue agreement at `W` reduces to `RemainingWithoutCentre`. -/
theorem criterion_without_centre {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔ RemainingWithoutCentre P := by
  rw [ExactGateMeetWord314.criterion_without_55 inv]
  constructor
  · rintro ⟨h224, h303, h314⟩
    exact ⟨h224, h303, fun h h1 h2 h3 _ => h314 h h1 h2 h3⟩
  · rintro ⟨h224, h303, h314⟩
    refine ⟨h224, h303, fun h h1 h2 h3 below => ?_⟩
    by_cases hc : 9 * 2 ^ 33 ∣ h + 1
    · exact pay_h inv hc below
    · exact h314 h h1 h2 h3 hc below

#print axioms priceC
#print axioms payGen
#print axioms pay_h
#print axioms criterion_without_centre

end CollatzConjecture.Row314CentreCylinder
