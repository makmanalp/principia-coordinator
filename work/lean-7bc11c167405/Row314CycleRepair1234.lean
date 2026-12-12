import Collatz.Community.Ledger.Row314MoreOwnRowBooks
import Collatz.Community.Ledger.Row314Row224RankCycleObstruction

/-!
# Cycle repair on the progression `1234 + 663552 * j`

`Row314Row224RankCycleObstruction` shows that the leaf of `Row314MoreOwnRowBooks.EEven` paying the
row-314 callers `cycleB j = 1234 + 663552 * j` may buy the row-224 height-three helper
`cycleC j = 3 * cycleB j - 2`, while node 16 of `ThreeRow224Closed` buys `cycleB j` back, so no
well-founded order makes both books strict.

This file gives a different leaf for exactly these callers: three gates whose helpers all lie in
row 224 at exact height four (`1108 mod 1152`), namely
`H1 = (8192 b - 524)/9`, `H2 = 98304 b + 724`, `H3 = (131072 b + 4732)/3` for `b = cycleB j`
(identities `T^13(b) = T^26(H1)`, `T^26(9H1-1) = T^28(9H2-1)`, `T^28(H2) = T^30(9H3-1)`,
`T^30(H3) = T^13(9b-1)`, checked by `decide +kernel` inside `Leaf.Valid`).
The one-class menu does not contain `cycleC j`, and the helpers are never `cycleB` or `cycleC`
values, so on this progression the 2-cycle edge `cycleB → cycleC` is not used.  A rank that is
strict on the new edges and on node 16's edge exists (`exists_strict_rank`); it says nothing
about the rest of either book.

Data and replay: note `n-e1d91dfd0a` (@mali, Dingus19), part `m-c0a35d3e9e07`.
-/

namespace CollatzConjecture.Row314CycleRepair1234
open TriplingNineStackedThree
open MenuGateCertificates
open ThreeHeightSixGateCertificates (Gate Form value)
open Row314Row224RankCycleObstruction (cycleB cycleC formB formC)

set_option maxRecDepth 80000
set_option maxHeartbeats 12000000

/-- The one-class menu: row 224 at exact height four (`c % 1152 = 1108`). -/
def menu : List Cls := [⟨1152,1108,1152,1109⟩]

/-- The helper forms (in the variable `j` of `cycleB j`). -/
def h1 : Form := ⟨1123156,603979776⟩
def h2 : Form := ⟨121307860,65229815808⟩
def h3 : Form := ⟨53915860,28991029248⟩

/-- The three-gate leaf for the callers `82 + 1152 * (1 + 576 * j) = 1234 + 663552 * j`. -/
def leaf : Leaf := ⟨82,1152,1,576,13,[⟨h1,26,false⟩,⟨h2,28,true⟩,⟨h3,30,true⟩]⟩

theorem leaf_helpers : leaf.gates.map Gate.form = [h1, h2, h3] := rfl

theorem leaf_source : leaf.source = formB := by decide

/-- The leaf is valid for the one-class menu (height four only). -/
theorem valid : leaf.Valid menu := by decide +kernel

/-- The leaf is also valid for the full menu of `Row314MoreOwnRowBooks.EEven`. -/
theorem valid_EEven : leaf.Valid Row314MoreOwnRowBooks.EEven.menu := by decide +kernel

/-- Every caller `1234 + 663552 * j` that can buy row 224 at height four is paid. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (buy : Buy P menu (1234+663552*j)) :
    P (1234+663552*j) ↔ P (9*(1234+663552*j)-1) := by
  have e : leaf.base+leaf.step*(leaf.seed+leaf.period*j) = 1234+663552*j := by
    show 82+1152*(1+576*j) = 1234+663552*j
    ring
  have h := Leaf.pays inv valid j (by rw [e]; exact buy)
  rwa [e] at h

private theorem off_aux (x : ℕ) (hx : x % 1152 = 1108) (j : ℕ) :
    x ≠ 3700+1990656*j ∧ x ≠ 1234+663552*j := by
  omega

private theorem h_mod (j : ℕ) : ∀ f ∈ [h1, h2, h3], value f j % 1152 = 1108 := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · show (1123156+603979776*j) % 1152 = 1108
    omega
  · show (121307860+65229815808*j) % 1152 = 1108
    omega
  · show (53915860+28991029248*j) % 1152 = 1108
    omega

/-- The helpers of the leaf are never callers of the 2-cycle. -/
theorem helpers_off_cycle (j j' : ℕ) :
    ∀ f ∈ leaf.gates.map Gate.form, value f j ≠ cycleC j' ∧ value f j ≠ cycleB j' := by
  intro f hf
  rw [leaf_helpers] at hf
  have := off_aux (value f j) (h_mod j f hf) j'
  exact this

/-- The old helper `cycleC j` is not in the new menu: the edge `cycleB j → cycleC j` is gone. -/
theorem cycleC_not_other (j : ℕ) : ¬ Other menu (cycleC j) := by
  rintro ⟨x, hx, hm, _⟩
  simp only [menu, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  have : cycleC j % 1152 = 244 := by
    show (3700+1990656*j) % 1152 = 244
    omega
  have hm' : cycleC j % 1152 = 1108 := hm
  omega

/-- A natural-valued rank strict on the three new edges (helper below caller) and on node 16's
edge `cycleB j` below `cycleC j`, for every `j`.  Compare
`Row314Row224RankCycleObstruction.no_nat_rank_common_strict`: the obstruction comes from the
old first gate `cycleB j → cycleC j`, which this leaf does not use. -/
theorem exists_strict_rank : ∃ W : ℕ → ℕ, ∀ j,
    (∀ f ∈ leaf.gates.map Gate.form, W (value f j) < W (cycleB j)) ∧
    W (cycleB j) < W (cycleC j) := by
  refine ⟨fun n => if n % 1152 = 1108 then 0 else if n % 288 = 82 then 1 else 2, ?_⟩
  intro j
  have hB1 : cycleB j % 1152 = 82 := by
    show (1234+663552*j) % 1152 = 82
    omega
  have hB2 : cycleB j % 288 = 82 := by
    show (1234+663552*j) % 288 = 82
    omega
  have hC1 : cycleC j % 1152 = 244 := by
    show (3700+1990656*j) % 1152 = 244
    omega
  have hC2 : cycleC j % 288 = 244 := by
    show (3700+1990656*j) % 288 = 244
    omega
  refine ⟨?_, ?_⟩
  · intro f hf
    rw [leaf_helpers] at hf
    have hf' := h_mod j f hf
    show (if value f j % 1152 = 1108 then 0 else if value f j % 288 = 82 then 1 else 2) <
      (if cycleB j % 1152 = 1108 then 0 else if cycleB j % 288 = 82 then 1 else 2)
    rw [if_pos hf', if_neg (show ¬ cycleB j % 1152 = 1108 by rw [hB1]; decide), if_pos hB2]
    all_goals decide
  · simp only [hB1, hB2, hC1, hC2] <;> decide

#print axioms valid
#print axioms valid_EEven
#print axioms pay
#print axioms helpers_off_cycle
#print axioms cycleC_not_other
#print axioms exists_strict_rank
end CollatzConjecture.Row314CycleRepair1234
