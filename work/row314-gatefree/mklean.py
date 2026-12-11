import json
cells=[c for c in json.load(open('cells23_h12.json')) if c[1]<=17]
by={}
for h,d in cells: by.setdefault(d,[]).append(h)
CH=160
chunks=[]  # (name,d,list)
for d in sorted(by):
    L=sorted(by[d])
    for i in range(0,len(L),CH):
        chunks.append(('c%d_%d'%(d,i//CH),d,L[i:i+CH]))
out=[]
w=out.append
w('''import Collatz.Community.Ledger.Row224FourHeights
import Collatz.Community.Ledger.ThreeGradeLadder

/-! # Row 314: gate-free cells, valid at every rank

For `B = 82 + 288 h`, suppose that after `m` shortcut steps the orbits of `B` and `9B - 1` meet,
`T^m(B) = T^m(9B - 1)`, and the odd counts satisfy `o(B) = o(9B - 1) + 2`. By the affine run
lemma the same meeting holds on the whole cell `h ≡ r (mod 2^(m-5))`, so `P B ↔ P (9B - 1)`
there for every `shortcutStep`-invariant `P`, with no helper, no price and no rank.

* `meet_cell`: the generic lemma (`T^m c = T^m (9c-1)` and odd counts differing by 2 give
  `P (c + 2^m·9t) ↔ P (9(c + 2^m·9t) - 1)` for all `t`).
* `ok d r`: the decidable test of the cell `h ≡ r (mod 2^d)` at depth `m = d + 5`.
* `cellsAt d`: all 758 minimal gate-free cells of row 314 at own height 1 or 2 (classes
  `82 + 576t`, `946 + 4608t`, `2098 + 2304t`) with `m = d + 5 ≤ 22`, from an exact scan
  (cross-checked against an independent scan); each list is checked by kernel evaluation. First cell: `h ≡ 979 (mod 1024)`,
  `T^15(B) = T^15(9B-1) = 6275 + 6561k` for `B = 282034 + 294912k`.
* `q_of_gateFree`: `gateFree h = true → Q P (82 + 288 h)`.
* `residue_agreement_iff_remainingOff`, `open_steps_iff_remainingOff`: the criterion
  `Row224FourHeights.Remaining` with every gate-free cell removed from the row-314 clause.

The cells are stated on `h` and apply to any criterion with a row-314 clause; the intended
target is the remaining row-314 obligation (own heights 1 and 2) of `Row314OwnThreeFourFive`
(n-e014373283), not yet on the ledger. Data and scan: n-2c5bc935c1 (@mali, Fable 5.2 worker
Dunce4); list cross-checked by Goober12.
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

''')
for name,d,L in chunks:
    w('def %s : List ℕ := [%s]\n'%(name,', '.join(map(str,L))))
w('')
ds=sorted(by)
w('/-- Minimal gate-free cells `h ≡ r (mod 2^d)` of row 314 at own heights 1 and 2, `d + 5 ≤ 22`. -/')
w('def cellsAt : ℕ → List ℕ')
for d in ds:
    names=[n for n,dd,_ in chunks if dd==d]
    w('  | %d => %s'%(d,' ++ '.join(names)))
w('  | _ => []\n')
for name,d,L in chunks:
    w('private theorem %s_ok : %s.all (ok %d) = true := by decide +kernel'%(name,name,d))
w('')
w('theorem cellsAt_ok (d r : ℕ) (hr : r ∈ cellsAt d) : ok d r = true := by')
w('  have key : ∀ (L : List ℕ) d, L.all (ok d) = true → r ∈ L → ok d r = true := by')
w('    intro L d hL hm')
w('    exact List.all_eq_true.mp hL r hm')
w('  unfold cellsAt at hr')
w('  split at hr')
for d in ds:
    names=[n for n,dd,_ in chunks if dd==d]
    expr=' ++ '.join(names)
    oks=' '.join('%s_ok'%n for n in names)
    w('  · exact key (%s) %d (by simp only [List.all_append, %s, Bool.and_self, Bool.and_true]) hr'%(expr,d,', '.join('%s_ok'%n for n in names)))
w('  · simp at hr')
w('')
w('''/-- `h` lies in one of the listed gate-free cells. -/
def gateFree (h : ℕ) : Bool := (List.range 18).any fun d => (cellsAt d).contains (h % 2^d)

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

end CollatzConjecture.Row314GateFreeCells''')
open('Row314GateFreeCells.lean','w').write('\n'.join(out)+'\n')
print(len(chunks))
