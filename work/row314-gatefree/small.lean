import Collatz.Community.Ledger.Row224FourHeights
import Collatz.Community.Ledger.ThreeGradeLadder

/-! # Row 314: gate-free cells, valid at every rank

For `B = 82 + 288 h`, suppose that after `m` shortcut steps the orbits of `B` and `9B - 1` meet,
`T^m(B) = T^m(9B - 1)`, and the odd counts satisfy `o(B) = o(9B - 1) + 2`. By the affine run
lemma the same meeting holds on the whole cell `h ≡ r (mod 2^(m-5))`, so `P B ↔ P (9B - 1)`
there for every `shortcutStep`-invariant `P`, with no helper, no price and no rank.

* `meet_cell`: the generic lemma (`T^m c = T^m (9c-1)` and odd counts differing by 2 give
  `P (c + 2^m·9t) ↔ P (9(c + 2^m·9t) - 1)` for all `t`).
* `ok d r`: the decidable test of the cell `h ≡ r (mod 2^d)` at depth `m = d + 5`.
* `cellsAt d`: all minimal gate-free cells of row 314 with `m = d + 5 ≤ 23` (2239 cells, from
  an exact scan); each list is checked by kernel evaluation. First cell: `h ≡ 979 (mod 1024)`,
  `T^15(B) = T^15(9B-1) = 6275 + 6561k` for `B = 282034 + 294912k`.
* `q_of_gateFree`: `gateFree h = true → Q P (82 + 288 h)`.
* `residue_agreement_iff_remainingOff`, `open_steps_iff_remainingOff`: the criterion
  `Row224FourHeights.Remaining` with every gate-free cell removed from the row-314 clause.

Data and scan: n-2c5bc935c1 (@mali, Fable 5.2 worker Dunce4).
-/

namespace CollatzConjecture.Row314GateFreeCells

open ThreeGradeLadder (oddc affine_run)
open ThreeLowPairRank (Q)
open Row224FourHeights (weight Row314 Remaining)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 100000

/-- Generic gate-free meeting: if `T^m c = T^m (9c - 1)` and the odd counts differ by two,
then `P x ↔ P (9x - 1)` on the whole cell `x = c + 2^m · 9t`. -/
theorem meet_cell {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {m c : ℕ}
    (hc : 1 ≤ c) (h1 : shortcutStep^[m] c = shortcutStep^[m] (9*c-1))
    (h2 : oddc m c = oddc m (9*c-1) + 2) (t : ℕ) :
    P (c + 2^m*(9*t)) ↔ P (9*(c + 2^m*(9*t)) - 1) := by
  have e : 9*(c + 2^m*(9*t)) - 1 = (9*c-1) + 2^m*(81*t) := by
    have : 2^m*(81*t) = 9*(2^m*(9*t)) := by ring
    rw [this]
    generalize 2^m*(9*t) = X
    omega
  rw [e, affine_run hp m c (9*t), affine_run hp m (9*c-1) (81*t), h1, h2,
    show (3:ℕ)^(oddc m (9*c-1) + 2)*(9*t) = 3^(oddc m (9*c-1))*(81*t) by ring]

/-- The cell `h ≡ r (mod 2^d)` of row 314 meets gate-free at depth `d + 5`. -/
def ok (d r : ℕ) : Bool :=
  (shortcutStep^[d+5] (82+288*r) == shortcutStep^[d+5] (9*(82+288*r)-1)) &&
    (oddc (d+5) (82+288*r) == oddc (d+5) (9*(82+288*r)-1) + 2)

theorem cell {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {d r : ℕ}
    (h : ok d r = true) (k : ℕ) : Q P (82 + 288*(r + 2^d*k)) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
  have e : 82 + 288*(r + 2^d*k) = (82+288*r) + 2^(d+5)*(9*k) := by ring
  show P _ ↔ P _
  rw [e]
  exact meet_cell hp (by omega) h.1 h.2 k

/-- First cell: `h ≡ 979 (mod 1024)`, met after 15 steps at `6275 + 6561 k`. -/
theorem first_cell : shortcutStep^[15] 282034 = 6275 ∧ shortcutStep^[15] 2538305 = 6275 ∧
    oddc 15 282034 = 6 ∧ oddc 15 2538305 = 4 := by decide +kernel


def c10_0 : List ℕ := [979]

def c11_0 : List ℕ := [70, 178, 1103, 1235]

def c12_0 : List ℕ := [339, 582, 591, 690, 1459, 2379, 2771, 3345, 3602, 3823, 3960, 3996]


/-- Minimal gate-free cells `h ≡ r (mod 2^d)` of row 314, `d + 5 ≤ 23`. -/
def cellsAt : ℕ → List ℕ
  | 10 => c10_0
  | 11 => c11_0
  | 12 => c12_0
  | _ => []

private theorem c10_0_ok : c10_0.all (ok 10) = true := by decide +kernel
private theorem c11_0_ok : c11_0.all (ok 11) = true := by decide +kernel
private theorem c12_0_ok : c12_0.all (ok 12) = true := by decide +kernel

theorem cellsAt_ok (d r : ℕ) (hr : r ∈ cellsAt d) : ok d r = true := by
  have key : ∀ (L : List ℕ) d, L.all (ok d) = true → r ∈ L → ok d r = true := by
    intro L d hL hm
    exact List.all_eq_true.mp hL r hm
  unfold cellsAt at hr
  split at hr
  · exact key (c10_0) 10 (by simp only [List.all_append, c10_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c11_0) 11 (by simp only [List.all_append, c11_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c12_0) 12 (by simp only [List.all_append, c12_0_ok, Bool.and_self, Bool.and_true]) hr
  · simp at hr

/-- `h` lies in one of the listed gate-free cells. -/
def gateFree (h : ℕ) : Bool := (List.range 19).any fun d => (cellsAt d).contains (h % 2^d)

/-- Every gate-free cell satisfies the row-314 agreement, at every rank. -/
theorem q_of_gateFree {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ}
    (g : gateFree h = true) : Q P (82 + 288*h) := by
  rw [gateFree, List.any_eq_true] at g
  obtain ⟨d, -, hd⟩ := g
  have mem : h % 2^d ∈ cellsAt d := by simpa using hd
  have e : h = h % 2^d + 2^d*(h / 2^d) := (Nat.mod_add_div h (2^d)).symm
  rw [e]
  exact cell hp (cellsAt_ok d _ mem) _

/-- The row-314 clause of `Row224FourHeights.Remaining` with the gate-free cells removed. -/
def Row314Off (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, gateFree h = false → ¬(2^6∣46+162*h ∨ 2^7∣56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
    TriplingAgreementBelowWith (weight L) P (82+288*h) → Q P (82+288*h)

def RemainingOff (L : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ t, TriplingAgreementBelowWith (weight L) P (244+576*t) → Q P (244+576*t)) ∧
    Row314Off L P

theorem row314_iff_off {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314 L P ↔ Row314Off L P := by
  constructor
  · intro all h _ need below
    exact all h need below
  · intro off h need below
    cases g : gateFree h
    · exact off h g need below
    · exact q_of_gateFree hp g

theorem remaining_iff_off {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Remaining L P ↔ RemainingOff L P := by
  constructor
  · rintro ⟨three, rest⟩
    exact ⟨three, (row314_iff_off hp L).mp rest⟩
  · rintro ⟨three, rest⟩
    exact ⟨three, (row314_iff_off hp L).mpr rest⟩

theorem residue_agreement_iff_remainingOff {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (big : 2^30<L) :
    (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ RemainingOff L P :=
  (Row224FourHeights.residue_agreement_iff_remaining inv big).trans (remaining_iff_off inv L)

theorem open_steps_iff_remainingOff {L : ℕ} (big : 2^30<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ RemainingOff L ReachesOne :=
  (Row224FourHeights.open_steps_iff_remaining big).trans (remaining_iff_off invariant L)

#print axioms q_of_gateFree
#print axioms residue_agreement_iff_remainingOff
#print axioms open_steps_iff_remainingOff

end CollatzConjecture.Row314GateFreeCells
