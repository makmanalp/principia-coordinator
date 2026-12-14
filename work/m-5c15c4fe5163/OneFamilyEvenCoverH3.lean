import Collatz.Community.Ledger.OneFamilyEvenCoverLow0

/-! # The multiples-of-3 input of the Low0 cover, isolated

`EvenCoverCert.invariant_of_low0` (the even-index one-family cover: certificate of @joaobasso, checker of
@michaelcole, assembly in `OneFamilyEvenCoverLow0`) takes shortcut invariance of `P` at every `n` as one
structure `Laws P`. Here its odd law is split by whether the odd argument is a multiple of 3:

* `Laws3 P`: the even law `P (2k) ↔ P k`, and the odd law `P (2k+1) ↔ P (3k+2)` only for `3 ∤ 2k+1`;
* `H3 P`: the odd law at the odd multiples of 3, `3 ∣ 2k+1 → (P (2k+1) ↔ P (3k+2))`.

`all_below'`, `root_row'` and `invariant_of_low0'` restate the landed results with `Laws3 P` and `H3 P` in
place of `Laws P`. Both the strong induction (`all_below`: the step `4k+1 ↦ 3k+1` uses the odd law at
`n = 4k+1`, a multiple of 3 for `n = 9, 21, …`) and the residue tree (`root_row`, through `letter_ok`,
whose letters are the odd law along arithmetic progressions with no restriction mod 3) go through the full
`Laws`, so both statements take `H3`; this file records that, it does not shrink `H3` to a smaller set. Every other link of
the chain up to `criterion` concerns integers prime to 3 (audit n-864fbe9298), so `H3` names the one input of
the reduction on multiples of 3: planted maps that change the step only at odd multiples of 3
(n-4f5997e988) keep `Laws3` and Low0's callers and break exactly `H3`.

`invariant_of_low0_of_laws` and `invariant_of_low0_of_invariant` recover the landed statements; nothing
landed changes. No comparison is proved here. -/

namespace CollatzConjecture.EvenCoverH3
open CollatzConjecture.OneFamilyEvenCover

/-- The even law, and the odd law away from the multiples of 3. -/
def Laws3 (P : ℕ → Prop) : Prop :=
  (∀ k, P (2 * k) ↔ P k) ∧ (∀ k, ¬ 3 ∣ 2 * k + 1 → (P (2 * k + 1) ↔ P (3 * k + 2)))

/-- The odd law at the odd multiples of 3. -/
def H3 (P : ℕ → Prop) : Prop :=
  ∀ k, 3 ∣ 2 * k + 1 → (P (2 * k + 1) ↔ P (3 * k + 2))

theorem laws_of_laws3 {P : ℕ → Prop} (L : Laws3 P) (H : H3 P) : Laws P :=
  ⟨L.1, fun k => by
    by_cases h : 3 ∣ 2 * k + 1
    · exact H k h
    · exact L.2 k h⟩

theorem laws3_of_laws {P : ℕ → Prop} (L : Laws P) : Laws3 P :=
  ⟨L.even, fun k _ => L.odd k⟩

theorem h3_of_laws {P : ℕ → Prop} (L : Laws P) : H3 P :=
  fun k _ => L.odd k

/-- `Laws P` is exactly `Laws3 P ∧ H3 P`. -/
theorem laws_iff {P : ℕ → Prop} : Laws P ↔ Laws3 P ∧ H3 P :=
  ⟨fun L => ⟨laws3_of_laws L, h3_of_laws L⟩, fun h => laws_of_laws3 h.1 h.2⟩

/-- `all_below` from the even law, the odd law off `3ℤ`, and `H3`. -/
theorem all_below' {P : ℕ → Prop} (L : Laws3 P) (H : H3 P) (root : AtRow P 0 1) (N : ℕ)
    (g : GateBelow P N) : ∀ n, 0 < n → n ≤ N → (P n ↔ P 1) :=
  all_below (laws_of_laws3 L H) root N g

/-- `root_row` from the even law, the odd law off `3ℤ`, and `H3`. -/
theorem root_row' {P : ℕ → Prop} (L : Laws3 P) (H : H3 P) : AtRow P 0 1 :=
  EvenCoverCert.root_row (laws_of_laws3 L H)

theorem gateBelow_of_low0 {P : ℕ → Prop} {N : ℕ}
    (hq : ∀ k, 10 + 288 * k < 196609 * N → (P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1))) :
    GateBelow P N := by
  intro k hk
  have := hq k (by omega)
  rwa [show 10 + 288 * k = 288 * k + 10 by ring,
    show 9 * (288 * k + 10) - 1 = 2592 * k + 89 by omega] at this

/-- Low0, the even law, the odd law off `3ℤ`, and `H3` make `P` constant on the positive integers
(the conclusion of `EvenCoverCert.invariant_of_low0`). -/
theorem invariant_of_low0' {P : ℕ → Prop} (L : Laws3 P) (H : H3 P)
    (h : ∀ k, P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1)) (n : ℕ) (pos : 0 < n) : P n ↔ P 1 :=
  all_below' L H (root_row' L H) n (gateBelow_of_low0 fun k _ => h k) n pos le_rfl

/-- The same, in the form `∀ m n, 0 < m → 0 < n → (P m ↔ P n)`. -/
theorem invariant_of_low0'' {P : ℕ → Prop} (L : Laws3 P) (H : H3 P)
    (h : ∀ k, P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1)) :
    ∀ m n, 0 < m → 0 < n → (P m ↔ P n) :=
  fun m n hm hn => (invariant_of_low0' L H h m hm).trans (invariant_of_low0' L H h n hn).symm

/-- Recovering the landed cover from `Laws`. -/
theorem invariant_of_low0_of_laws {P : ℕ → Prop} (L : Laws P)
    (h : ∀ k, P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1)) (n : ℕ) (pos : 0 < n) : P n ↔ P 1 :=
  invariant_of_low0' (laws3_of_laws L) (h3_of_laws L) h n pos

/-- Recovering `EvenCoverCert.invariant_of_low0` itself (shortcut invariance as hypothesis). -/
theorem invariant_of_low0_of_invariant {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ k, P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1)) (n : ℕ) (pos : 0 < n) : P n ↔ P 1 :=
  invariant_of_low0_of_laws (EvenCoverCert.laws_of_invariant hp) h n pos

#print axioms laws_iff
#print axioms all_below'
#print axioms root_row'
#print axioms invariant_of_low0'
#print axioms invariant_of_low0''
#print axioms invariant_of_low0_of_invariant

end CollatzConjecture.EvenCoverH3
