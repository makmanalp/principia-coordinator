import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Row314OwnThreeCore

/-! Row 314 own height one, anchor `h = -2/3`: helper chains (notes n-e895aa79a3,
n-15fcb8b60d; part think-f2fab69936bd).

**Generic lemma.** `Row314CommonRank.Paid` disjunct 3 has one helper and is a landed `def`, so it
cannot be extended. `Chain W b x helpers` is a chain through any list of helpers
(`Meets x (arm c₁ s₁)`, `Meets (arm c₁ !s₁) (arm c₂ s₂)`, …, `Meets (arm cₙ !sₙ) (9b-1)`, each
helper positive, `≡ 1 mod 9`, `W cᵢ < W b`). `chain_labels` gives `P b ↔ P (9b-1)` from
`TriplingAgreementBelowWith W P b`; `chain_pay` is the conclusion `Row314CommonRank.pay` gives,
`Q P (parent h)`; `frontier_iff` shows `Row314CommonRank.Frontier` (the obligation of
`one_row` / `open_steps_iff`) then only needs indices with neither `Paid` nor a chain.
For two helpers this is kelvinleung's `TwoHelperPath.buy`.

**Cells.** For each ball, the class `h ≡ hb mod 3^b`, `2^K ∣ 3h+2` is `h = hh z` (`class_iff`);
the helpers are explicit naturals affine in `z` (`helper_formula`: `3^s·c + p = 2^n·(B+110)`);
each link is a fixed-clock affine join (kernel-checked); `helper_facts` gives `0 < c`,
`c ≡ 1 mod 9`, `c ≡ 2098 mod 2304`, the gate congruence, `c < 2^30·B`; also `Live c`, not
`Raised`. `pay`: for any `W` with `W cᵢ < W B`, `Below W P B → Q P B`.
Balls 0, 1, 4: shells `K ≥ 40`; ball 5: `K ≥ 41`; balls 2 (three helpers), 3: `K ≥ 43`. -/

namespace CollatzConjecture.Row314AnchorTwoHelper

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314SmallerTransfers (Meets)
open Row314CommonRank (parent)
open private iterate_value from Collatz.Ledger.TriplingLowerPositiveAffine

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left,right,head,rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

/-- The arm `c` (`side = false`) or `9c-1` (`side = true`) of a helper. -/
def arm (c : ℕ) (side : Bool) : ℕ := if side then 9*c-1 else c

/-- A helper chain from `x` to the caller's upper arm `9b-1`: each helper `(c, side)` is
entered at `arm c side` and left at the other arm `arm c (!side)`. Each helper is positive,
`≡ 1 mod 9` and priced below the caller `b`. With one helper this is `Paid`'s disjunct 3
(`[(c, false)]`); with two it is `TwoHelperPath.Path`. -/
def Chain (W : ℕ → ℕ) (b : ℕ) : ℕ → List (ℕ × Bool) → Prop
  | x, [] => Meets x (9*b-1)
  | x, (c, side) :: rest =>
      0<c ∧ c%9=1 ∧ W c<W b ∧ Meets x (arm c side) ∧ Chain W b (arm c (!side)) rest

private theorem meet_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a b : ℕ} (m : Meets a b) : P a ↔ P b := by
  obtain ⟨i,j,e⟩ := m
  have label (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
  exact (label i a).trans (e ▸ (label j b).symm)

private theorem arm_labels {P : ℕ → Prop} {c : ℕ} (q : P c ↔ P (9*c-1)) (side : Bool) :
    P (arm c side) ↔ P (arm c (!side)) := by
  cases side
  · exact q
  · exact q.symm

/-- The generic chain lemma: agreement below `b` carries `P` along any helper chain. -/
theorem chain_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {b : ℕ} (below : TriplingAgreementBelowWith W P b) :
    ∀ (helpers : List (ℕ × Bool)) (x : ℕ), Chain W b x helpers → (P x ↔ P (9*b-1))
  | [], _, m => meet_labels inv m
  | (c, side) :: rest, _, ⟨cp, cr, lt, m, more⟩ =>
      (meet_labels inv m).trans ((arm_labels (below c cp cr lt) side).trans
        (chain_labels inv below rest _ more))

/-- Same conclusion as `Row314CommonRank.pay`, for a chain of any number of helpers. -/
theorem chain_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {h : ℕ} {helpers : List (ℕ × Bool)}
    (chain : Chain W (parent h) (parent h) helpers)
    (below : Row314CommonRank.Below W P (parent h)) : Q P (parent h) :=
  chain_labels inv below helpers _ chain

/-- The criterion's frontier (`Row314CommonRank.Frontier`, consumed by `one_row` and
`open_steps_iff`) only has to be checked at indices with neither a `Paid` fund nor a chain. -/
theorem frontier_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} :
    Row314CommonRank.Frontier W P ↔
      ∀ h, Row314CommonRank.Guard h → ¬Row314CommonRank.Paid W h →
        (¬∃ helpers, Chain W (parent h) (parent h) helpers) →
        Row314CommonRank.Below W P (parent h) → Q P (parent h) := by
  constructor
  · intro all h guard np _ below
    exact all h guard np below
  · intro rest h guard np below
    by_cases chain : ∃ helpers, Chain W (parent h) (parent h) helpers
    · obtain ⟨helpers, chain⟩ := chain
      exact chain_pay inv chain below
    · exact rest h guard np chain below

/-- A class `2^K ∣ 3h+2`, `h ≡ r mod 3^b` is one residue class `H mod 2^K·3^b`. -/
private theorem class_gen {a b M H r : ℕ} (hM : a*b = M) (cop : Nat.Coprime a b)
    (c3 : Nat.Coprime a 3) (lt : H < M) (hA : (3*H+2) % a = 0) (hB : H % b = r) (h : ℕ) :
    ((3*h+2) % a = 0 ∧ h % b = r) ↔ ∃ z, h = H + M*z := by
  subst hM
  constructor
  · rintro ⟨h1,h2⟩
    have e : 3*h ≡ 3*H [MOD a] := Nat.ModEq.add_right_cancel' 2 (h1.trans hA.symm)
    have m2 : h ≡ H [MOD a] := Nat.ModEq.cancel_left_of_coprime c3 e
    have m3 : h ≡ H [MOD b] := h2.trans hB.symm
    have m := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨m2, m3⟩
    unfold Nat.ModEq at m
    rw [Nat.mod_eq_of_lt lt] at m
    refine ⟨h/(a*b), ?_⟩
    have e := (Nat.div_add_mod h (a*b)).symm
    rw [m, add_comm] at e
    exact e
  · rintro ⟨z,rfl⟩
    constructor
    · rw [show 3*(H+a*b*z)+2 = (3*H+2) + a*(3*b*z) by ring, Nat.add_mul_mod_self_left]
      exact hA
    · rw [show H+a*b*z = H + b*(a*z) by ring, Nat.add_mul_mod_self_left]
      exact hB

/-- The row-314 index `82+288k` is live under the three seed conditions (as in
`Row314SmallerTransfers.donorLive`). -/
private theorem live_of (k : ℕ) (hv : ¬2^6∣46+162*k) (cv : ¬2^7∣56+216*k)
    (seed : ¬4^11∣3*(82+288*k)-278) : Live (82+288*k) := by
  refine ⟨Or.inr (Or.inr ⟨k,rfl,?_⟩),Or.inr (by omega)⟩
  rintro (e|e|⟨g,w,eq,_⟩)
  · exact hv e
  · exact cv e
  · apply seed
    obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow 4 (by omega : 11≤g+11))
    exact ⟨v*w,by rw [hv,Nat.mul_assoc] at eq; omega⟩


/-! ### Ball 0: `h ≡ 509778 mod 3^12` and `2^40 ∣ 3h+2`, a 2-helper chain
The class is `h = 347193519710579370 + 584325558976905216·z` (modulus `2^40·3^12`); `B = 82+288h`.
* `c1`: `3^0·c + 729406670 = 2^23·(B+110)`, gate `c1 ≡ 3547954 mod 4718592` (2^19·3^2, ExtraCheap).
* `c2`: `3^4·c + 51498265902 = 2^29·(B+110)`, gate `c2 ≡ 6607666 mod 28311552` (2^20·3^3, ExtraCheap).
* Chain: `T^43(B) = T^66(c1)`, `T^66(9c1-1) = T^72(c2)`, `T^74(9c2-1) = T^45(9B-1)`. -/
namespace Ball0

abbrev hh (z : ℕ) : ℕ := 347193519710579370+584325558976905216*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev c1 (z : ℕ) : ℕ := 838791457053789251772490546+1411683280887784006131646464*z
abbrev c2 (z : ℕ) : ℕ := 662748805573364347020038962+1115404073787878720894140416*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^40 = 0 ∧ h % 3^12 = 509778) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers in the form `c = c0 + 2^n 3^-s (B+110)`. -/
theorem helper_formula (z : ℕ) :
    3^0*c1 z + 729406670 = 2^23*(BB z+110) ∧
      3^4*c2 z + 51498265902 = 2^29*(BB z+110) := by
  rw [show (3:ℕ)^0 = 1 by norm_num, show (2:ℕ)^23 = 8388608 by norm_num, show (3:ℕ)^4 = 81 by norm_num, show (2:ℕ)^29 = 536870912 by norm_num]
  simp only [c1, c2, BB, hh]; refine ⟨?_,?_⟩ <;> omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < c1 z ∧ c1 z % 9 = 1 ∧ c1 z % 2304 = 2098 ∧ c1 z % 4718592 = 3547954 ∧ c1 z < 2^30 * BB z ∧
    0 < c2 z ∧ c2 z % 9 = 1 ∧ c2 z % 2304 = 2098 ∧ c2 z % 28311552 = 6607666 ∧ c2 z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [c1, c2, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨99991733676646858642,168285760985348702208⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨899925603089821727777,1514571848868138319872⟩
private abbrev f1 : TriplingLowerAffineForm := ⟨838791457053789251772490546,1411683280887784006131646464⟩
private abbrev f1u : TriplingLowerAffineForm := ⟨7549123113484103265952414913,12705149527990056055184818176⟩
private abbrev f2 : TriplingLowerAffineForm := ⟨662748805573364347020038962,1115404073787878720894140416⟩
private abbrev f2u : TriplingLowerAffineForm := ⟨5964739250160279123180350657,10038636664090908488047263744⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_1 (z : ℕ) : c1 z = f1.value z := by
  rfl
private theorem e_1u (z : ℕ) : 9*c1 z-1 = f1u.value z := by
  dsimp [c1, f1u, TriplingLowerAffineForm.value]; omega
private theorem e_2 (z : ℕ) : c2 z = f2.value z := by
  rfl
private theorem e_2u (z : ℕ) : 9*c2 z-1 = f2u.value z := by
  dsimp [c2, f2u, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[43] (BB z) = shortcutStep^[66] (c1 z) := by
  rw [e_B, e_1]; exact joinEq (i:=43) (j:=66) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[66] (9*c1 z-1) = shortcutStep^[72] (c2 z) := by
  rw [e_1u, e_2]; exact joinEq (i:=66) (j:=72) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[74] (9*c2 z-1) = shortcutStep^[45] (9*BB z-1) := by
  rw [e_2u, e_Bu]; exact joinEq (i:=74) (j:=45) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (c1 z) ∧ ¬Row314OwnThreeFourFive.Raised (c2 z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [c1, c2, BB, hh]; refine ⟨?_,?_⟩ <;> omega

theorem live1 (z : ℕ) : Live (c1 z) := by
  rw [show c1 z = 82+288*(2912470336992323790876703+4901678058638138910179328*z) by simp only [c1]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live2 (z : ℕ) : Live (c2 z) := by
  rw [show c2 z = 82+288*(2301211130463070649375135+3872930811763467780882432*z) by simp only [c2]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(c1 z, false), (c2 z, false)] := by
  obtain ⟨p1,r1,_,_,_,p2,r2,_,_,_⟩ := helper_facts z
  exact ⟨p1, r1, o1, ⟨_,_,meet1 z⟩, p2, r2, o2, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z o1 o2) below

end Ball0


/-! ### Ball 1: `h ≡ 1218366 mod 3^13` and `2^40 ∣ 3h+2`, a 2-helper chain
The class is `h = 1710619823990024874 + 1752976676930715648·z` (modulus `2^40·3^13`); `B = 82+288h`.
* `c1`: `3^0·c + 729406670 = 2^23·(B+110)`, gate `c1 ≡ 3547954 mod 4718592` (2^19·3^2, ExtraCheap).
* `c2`: `3^4·c + 51498265902 = 2^29·(B+110)`, gate `c2 ≡ 6607666 mod 28311552` (2^20·3^3, ExtraCheap).
* Chain: `T^43(B) = T^66(c1)`, `T^66(9c1-1) = T^72(c2)`, `T^74(9c2-1) = T^45(9B-1)`. -/
namespace Ball1

abbrev hh (z : ℕ) : ℕ := 1710619823990024874+1752976676930715648*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev c1 (z : ℕ) : ℕ := 4132719112458618599412998962+4235049842663352018394939392*z
abbrev c2 (z : ℕ) : ℕ := 3265358311078414695773033266+3346212221363636162682421248*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^40 = 0 ∧ h % 3^13 = 1218366) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers in the form `c = c0 + 2^n 3^-s (B+110)`. -/
theorem helper_formula (z : ℕ) :
    3^0*c1 z + 729406670 = 2^23*(BB z+110) ∧
      3^4*c2 z + 51498265902 = 2^29*(BB z+110) := by
  rw [show (3:ℕ)^0 = 1 by norm_num, show (2:ℕ)^23 = 8388608 by norm_num, show (3:ℕ)^4 = 81 by norm_num, show (2:ℕ)^29 = 536870912 by norm_num]
  simp only [c1, c2, BB, hh]; refine ⟨?_,?_⟩ <;> omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < c1 z ∧ c1 z % 9 = 1 ∧ c1 z % 2304 = 2098 ∧ c1 z % 4718592 = 3547954 ∧ c1 z < 2^30 * BB z ∧
    0 < c2 z ∧ c2 z % 9 = 1 ∧ c2 z % 2304 = 2098 ∧ c2 z % 28311552 = 6607666 ∧ c2 z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [c1, c2, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨492658509309127163794,504857282956046106624⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨4433926583782144474145,4543715546604414959616⟩
private abbrev f1 : TriplingLowerAffineForm := ⟨4132719112458618599412998962,4235049842663352018394939392⟩
private abbrev f1u : TriplingLowerAffineForm := ⟨37194472012127567394716990657,38115448583970168165554454528⟩
private abbrev f2 : TriplingLowerAffineForm := ⟨3265358311078414695773033266,3346212221363636162682421248⟩
private abbrev f2u : TriplingLowerAffineForm := ⟨29388224799705732261957299393,30115909992272725464141791232⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_1 (z : ℕ) : c1 z = f1.value z := by
  rfl
private theorem e_1u (z : ℕ) : 9*c1 z-1 = f1u.value z := by
  dsimp [c1, f1u, TriplingLowerAffineForm.value]; omega
private theorem e_2 (z : ℕ) : c2 z = f2.value z := by
  rfl
private theorem e_2u (z : ℕ) : 9*c2 z-1 = f2u.value z := by
  dsimp [c2, f2u, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[43] (BB z) = shortcutStep^[66] (c1 z) := by
  rw [e_B, e_1]; exact joinEq (i:=43) (j:=66) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[66] (9*c1 z-1) = shortcutStep^[72] (c2 z) := by
  rw [e_1u, e_2]; exact joinEq (i:=66) (j:=72) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[74] (9*c2 z-1) = shortcutStep^[45] (9*BB z-1) := by
  rw [e_2u, e_Bu]; exact joinEq (i:=74) (j:=45) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (c1 z) ∧ ¬Row314OwnThreeFourFive.Raised (c2 z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [c1, c2, BB, hh]; refine ⟨?_,?_⟩ <;> omega

theorem live1 (z : ℕ) : Live (c1 z) := by
  rw [show c1 z = 82+288*(14349719140481314581295135+14705034175914416730537984*z) by simp only [c1]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live2 (z : ℕ) : Live (c2 z) := by
  rw [show c2 z = 82+288*(11338049691244495471434143+11618792435290403342647296*z) by simp only [c2]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(c1 z, false), (c2 z, false)] := by
  obtain ⟨p1,r1,_,_,_,p2,r2,_,_,_⟩ := helper_facts z
  exact ⟨p1, r1, o1, ⟨_,_,meet1 z⟩, p2, r2, o2, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z o1 o2) below

end Ball1


/-! ### Ball 3: `h ≡ 3344935 mod 3^15` and `2^43 ∣ 3h+2`, a 2-helper chain
The class is `h = 56153592282737191594 + 126214320739011526656·z` (modulus `2^43·3^15`); `B = 82+288h`.
* `c1`: `3^2·c + 195163231038 = 2^31·(B+110)`, gate `c1 ≡ 36098866 mod 301989888` (2^25·3^2, ExtraCheap).
* `c2`: `3^3·c + 199681526202 = 2^31·(B+110)`, gate `c2 ≡ 3547954 mod 4718592` (2^19·3^2, ExtraCheap).
* Chain: `T^41(B) = T^72(9c1-1)`, `T^79(c1) = T^79(c2)`, `T^78(9c2-1) = T^47(9B-1)`. -/
namespace Ball3

abbrev hh (z : ℕ) : ℕ := 56153592282737191594+126214320739011526656*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev c1 (z : ℕ) : ℕ := 3858845478516387572169985938226+8673382077774544933672835874816*z
abbrev c2 (z : ℕ) : ℕ := 1286281826172129190723161301810+2891127359258181644557611958272*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^43 = 0 ∧ h % 3^15 = 3344935) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers in the form `c = c0 + 2^n 3^-s (B+110)`. -/
theorem helper_formula (z : ℕ) :
    3^2*c1 z + 195163231038 = 2^31*(BB z+110) ∧
      3^3*c2 z + 199681526202 = 2^31*(BB z+110) := by
  rw [show (3:ℕ)^2 = 9 by norm_num, show (2:ℕ)^31 = 2147483648 by norm_num, show (3:ℕ)^3 = 27 by norm_num]
  simp only [c1, c2, BB, hh]; refine ⟨?_,?_⟩ <;> omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < c1 z ∧ c1 z % 9 = 1 ∧ c1 z % 2304 = 2098 ∧ c1 z % 301989888 = 36098866 ∧ c1 z < 2^30 * BB z ∧
    0 < c2 z ∧ c2 z % 9 = 1 ∧ c2 z % 2304 = 2098 ∧ c2 z % 4718592 = 3547954 ∧ c2 z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [c1, c2, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨16172234577428311179154,36349724372835319676928⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨145550111196854800612385,327147519355517877092352⟩
private abbrev f1 : TriplingLowerAffineForm := ⟨3858845478516387572169985938226,8673382077774544933672835874816⟩
private abbrev f1u : TriplingLowerAffineForm := ⟨34729609306647488149529873444033,78060438699970904403055522873344⟩
private abbrev f2 : TriplingLowerAffineForm := ⟨1286281826172129190723161301810,2891127359258181644557611958272⟩
private abbrev f2u : TriplingLowerAffineForm := ⟨11576536435549162716508451716289,26020146233323634801018507624448⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_1 (z : ℕ) : c1 z = f1.value z := by
  rfl
private theorem e_1u (z : ℕ) : 9*c1 z-1 = f1u.value z := by
  dsimp [c1, f1u, TriplingLowerAffineForm.value]; omega
private theorem e_2 (z : ℕ) : c2 z = f2.value z := by
  rfl
private theorem e_2u (z : ℕ) : 9*c2 z-1 = f2u.value z := by
  dsimp [c2, f2u, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[41] (BB z) = shortcutStep^[72] (9*c1 z-1) := by
  rw [e_B, e_1u]; exact joinEq (i:=41) (j:=72) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[79] (c1 z) = shortcutStep^[79] (c2 z) := by
  rw [e_1, e_2]; exact joinEq (i:=79) (j:=79) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[78] (9*c2 z-1) = shortcutStep^[47] (9*BB z-1) := by
  rw [e_2u, e_Bu]; exact joinEq (i:=78) (j:=47) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (c1 z) ∧ ¬Row314OwnThreeFourFive.Raised (c2 z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [c1, c2, BB, hh]; refine ⟨?_,?_⟩ <;> omega

theorem live1 (z : ℕ) : Live (c1 z) := by
  rw [show c1 z = 82+288*(13398769022626345736701340063+30115909992272725464141791232*z) by simp only [c1]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live2 (z : ℕ) : Live (c2 z) := by
  rw [show c2 z = 82+288*(4466256340875448578899865631+10038636664090908488047263744*z) by simp only [c2]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(c1 z, true), (c2 z, false)] := by
  obtain ⟨p1,r1,_,_,_,p2,r2,_,_,_⟩ := helper_facts z
  exact ⟨p1, r1, o1, ⟨_,_,meet1 z⟩, p2, r2, o2, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z o1 o2) below

end Ball3


/-! ### Ball 4: `h ≡ 9649223 mod 3^15` and `2^40 ∣ 3h+2`, a 2-helper chain
The class is `h = 13568518478019340970 + 15776790092376440832·z` (modulus `2^40·3^15`); `B = 82+288h`.
* `c1`: `3^1·c + 12061087338 = 2^27·(B+110)`, gate `c1 ≡ 3547954 mod 4718592` (2^19·3^2, ExtraCheap).
* `c2`: `3^5·c + 6437288586 = 2^26·(B+110)`, gate `c2 ≡ 975999538 mod 1207959552` (2^27·3^2, JointInterior receipt).
* Chain: `T^41(B) = T^68(c1)`, `T^68(9c1-1) = T^67(c2)`, `T^71(9c2-1) = T^45(9B-1)`. -/
namespace Ball4

abbrev hh (z : ℕ) : ℕ := 13568518478019340970+15776790092376440832*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev c1 (z : ℕ) : ℕ := 174829029354794292969438323506+203282392447840896882957090816*z
abbrev c2 (z : ℕ) : ℕ := 1079191539227125265241772594+1254829583011363561005907968*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^40 = 0 ∧ h % 3^15 = 9649223) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers in the form `c = c0 + 2^n 3^-s (B+110)`. -/
theorem helper_formula (z : ℕ) :
    3^1*c1 z + 12061087338 = 2^27*(BB z+110) ∧
      3^5*c2 z + 6437288586 = 2^26*(BB z+110) := by
  rw [show (3:ℕ)^1 = 3 by norm_num, show (2:ℕ)^27 = 134217728 by norm_num, show (3:ℕ)^5 = 243 by norm_num, show (2:ℕ)^26 = 67108864 by norm_num]
  simp only [c1, c2, BB, hh]; refine ⟨?_,?_⟩ <;> omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < c1 z ∧ c1 z % 9 = 1 ∧ c1 z % 2304 = 2098 ∧ c1 z % 4718592 = 3547954 ∧ c1 z < 2^30 * BB z ∧
    0 < c2 z ∧ c2 z % 9 = 1 ∧ c2 z % 2304 = 2098 ∧ c2 z % 1207959552 = 975999538 ∧ c2 z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [c1, c2, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨3907733321669570199442,4543715546604414959616⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨35169599895026131794977,40893439919439734636544⟩
private abbrev f1 : TriplingLowerAffineForm := ⟨174829029354794292969438323506,203282392447840896882957090816⟩
private abbrev f1u : TriplingLowerAffineForm := ⟨1573461264193148636724944911553,1829541532030568071946613817344⟩
private abbrev f2 : TriplingLowerAffineForm := ⟨1079191539227125265241772594,1254829583011363561005907968⟩
private abbrev f2u : TriplingLowerAffineForm := ⟨9712723853044127387175953345,11293466247102272049053171712⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_1 (z : ℕ) : c1 z = f1.value z := by
  rfl
private theorem e_1u (z : ℕ) : 9*c1 z-1 = f1u.value z := by
  dsimp [c1, f1u, TriplingLowerAffineForm.value]; omega
private theorem e_2 (z : ℕ) : c2 z = f2.value z := by
  rfl
private theorem e_2u (z : ℕ) : 9*c2 z-1 = f2u.value z := by
  dsimp [c2, f2u, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[41] (BB z) = shortcutStep^[68] (c1 z) := by
  rw [e_B, e_1]; exact joinEq (i:=41) (j:=68) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[68] (9*c1 z-1) = shortcutStep^[67] (c2 z) := by
  rw [e_1u, e_2]; exact joinEq (i:=68) (j:=67) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[71] (9*c2 z-1) = shortcutStep^[45] (9*BB z-1) := by
  rw [e_2u, e_Bu]; exact joinEq (i:=71) (j:=45) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (c1 z) ∧ ¬Row314OwnThreeFourFive.Raised (c2 z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [c1, c2, BB, hh]; refine ⟨?_,?_⟩ <;> omega

theorem live1 (z : ℕ) : Live (c1 z) := by
  rw [show c1 z = 82+288*(607045240815257961699438623+705841640443892003065823232*z) by simp only [c1]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live2 (z : ℕ) : Live (c2 z) := by
  rw [show c2 z = 82+288*(3747192844538629393200599+4357047163233901253492736*z) by simp only [c2]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(c1 z, false), (c2 z, false)] := by
  obtain ⟨p1,r1,_,_,_,p2,r2,_,_,_⟩ := helper_facts z
  exact ⟨p1, r1, o1, ⟨_,_,meet1 z⟩, p2, r2, o2, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z o1 o2) below

end Ball4


/-! ### Ball 5: `h ≡ 31090187 mod 3^17` and `2^41 ∣ 3h+2`, a 2-helper chain
The class is `h = 22851529125076314794 + 283982221662775934976·z` (modulus `2^41·3^17`); `B = 82+288h`.
* `c1`: `3^3·c + 49892145594 = 2^29·(B+110)`, gate `c1 ≡ 25482034 mod 28311552` (2^20·3^3, ExtraCheap).
* `c2`: `3^1·c + 27181287018 = 2^28·(B+110)`, gate `c2 ≡ 6607666 mod 28311552` (2^20·3^3, ExtraCheap).
* Chain: `T^32(B) = T^61(c1)`, `T^75(9c1-1) = T^74(9c2-1)`, `T^62(c2) = T^34(9B-1)`. -/
namespace Ball5

abbrev hh (z : ℕ) : ℕ := 22851529125076314794+283982221662775934976*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev c1 (z : ℕ) : ℕ := 130862093674392354061211194162+1626259139582727175063656726528*z
abbrev c2 (z : ℕ) : ℕ := 588879421534765593274705302322+7318166128122272287786455269376*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^41 = 0 ∧ h % 3^17 = 31090187) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers in the form `c = c0 + 2^n 3^-s (B+110)`. -/
theorem helper_formula (z : ℕ) :
    3^3*c1 z + 49892145594 = 2^29*(BB z+110) ∧
      3^1*c2 z + 27181287018 = 2^28*(BB z+110) := by
  rw [show (3:ℕ)^3 = 27 by norm_num, show (2:ℕ)^29 = 536870912 by norm_num, show (3:ℕ)^1 = 3 by norm_num, show (2:ℕ)^28 = 268435456 by norm_num]
  simp only [c1, c2, BB, hh]; refine ⟨?_,?_⟩ <;> omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < c1 z ∧ c1 z % 9 = 1 ∧ c1 z % 2304 = 2098 ∧ c1 z % 28311552 = 25482034 ∧ c1 z < 2^30 * BB z ∧
    0 < c2 z ∧ c2 z % 9 = 1 ∧ c2 z % 2304 = 2098 ∧ c2 z % 28311552 = 6607666 ∧ c2 z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [c1, c2, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨6581240388021978660754,81786879838879469273088⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨59231163492197807946785,736081918549915223457792⟩
private abbrev f1 : TriplingLowerAffineForm := ⟨130862093674392354061211194162,1626259139582727175063656726528⟩
private abbrev f1u : TriplingLowerAffineForm := ⟨1177758843069531186550900747457,14636332256244544575572910538752⟩
private abbrev f2 : TriplingLowerAffineForm := ⟨588879421534765593274705302322,7318166128122272287786455269376⟩
private abbrev f2u : TriplingLowerAffineForm := ⟨5299914793812890339472347720897,65863495153100450590078097424384⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_1 (z : ℕ) : c1 z = f1.value z := by
  rfl
private theorem e_1u (z : ℕ) : 9*c1 z-1 = f1u.value z := by
  dsimp [c1, f1u, TriplingLowerAffineForm.value]; omega
private theorem e_2 (z : ℕ) : c2 z = f2.value z := by
  rfl
private theorem e_2u (z : ℕ) : 9*c2 z-1 = f2u.value z := by
  dsimp [c2, f2u, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[32] (BB z) = shortcutStep^[61] (c1 z) := by
  rw [e_B, e_1]; exact joinEq (i:=32) (j:=61) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[75] (9*c1 z-1) = shortcutStep^[74] (9*c2 z-1) := by
  rw [e_1u, e_2u]; exact joinEq (i:=75) (j:=74) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[62] (c2 z) = shortcutStep^[34] (9*BB z-1) := by
  rw [e_2, e_Bu]; exact joinEq (i:=62) (j:=34) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (c1 z) ∧ ¬Row314OwnThreeFourFive.Raised (c2 z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [c1, c2, BB, hh]; refine ⟨?_,?_⟩ <;> omega

theorem live1 (z : ℕ) : Live (c1 z) := by
  rw [show c1 z = 82+288*(454382269702751229379205535+5646733123551136024526585856*z) by simp only [c1]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live2 (z : ℕ) : Live (c2 z) := by
  rw [show c2 z = 82+288*(2044720213662380532203837855+25410299055980112110369636352*z) by simp only [c2]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(c1 z, false), (c2 z, true)] := by
  obtain ⟨p1,r1,_,_,_,p2,r2,_,_,_⟩ := helper_facts z
  exact ⟨p1, r1, o1, ⟨_,_,meet1 z⟩, p2, r2, o2, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z o1 o2) below

end Ball5


/-! ### Ball 2: `h ≡ 2502526 mod 3^14` and `2^43 ∣ 3h+2`, a 3-helper chain
The class is `h = 15466824203862977194 + 42071440246337175552·z` (modulus `2^43·3^14`); `B = 82+288h`.
* `c1`: `3^2·c + 195163231038 = 2^31·(B+110)`, gate `c1 ≡ 36098866 mod 301989888` (2^25·3^2, ExtraCheap).
* `c2`: `3^5·c + 12779602918026 = 2^37·(B+110)`, gate `c2 ≡ 372019762 mod 1207959552` (2^27·3^2, JointInterior receipt).
* `c3`: `c + 23695587278 = 2^20·3^5·(B+110)`, gate `c3 ≡ 161613874 mod 301989888` (2^25·3^2, JointInterior receipt).
* Chain: `T^41(B) = T^72(9c1-1)`, `T^79(c1) = T^85(9c2-1)`, `T^84(c2) = T^67(9c3-1)`, `T^67(c3) = T^47(9B-1)`. -/
namespace Ball2

abbrev hh (z : ℕ) : ℕ := 15466824203862977194+42071440246337175552*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev c1 (z : ℕ) : ℕ := 1062872066057163582638909739826+2891127359258181644557611958272*z
abbrev c2 (z : ℕ) : ℕ := 2519400452876239603291040551474+6853042629352726861173598715904*z
abbrev c3 (z : ℕ) : ℕ := 1135010355696785525014742042674+3087351335301583621409910816768*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^43 = 0 ∧ h % 3^14 = 2502526) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers in the form `c = c0 + 2^n 3^-s (B+110)`. -/
theorem helper_formula (z : ℕ) :
    3^2*c1 z + 195163231038 = 2^31*(BB z+110) ∧
      3^5*c2 z + 12779602918026 = 2^37*(BB z+110) ∧
      c3 z + 23695587278 = 2^20*3^5*(BB z+110) := by
  rw [show (2:ℕ)^20*3^5 = 254803968 by norm_num, show (3:ℕ)^2 = 9 by norm_num, show (2:ℕ)^31 = 2147483648 by norm_num, show (3:ℕ)^5 = 243 by norm_num, show (2:ℕ)^37 = 137438953472 by norm_num]
  simp only [c1, c2, c3, BB, hh]; refine ⟨?_,?_,?_⟩ <;> omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < c1 z ∧ c1 z % 9 = 1 ∧ c1 z % 2304 = 2098 ∧ c1 z % 301989888 = 36098866 ∧ c1 z < 2^30 * BB z ∧
    0 < c2 z ∧ c2 z % 9 = 1 ∧ c2 z % 2304 = 2098 ∧ c2 z % 1207959552 = 372019762 ∧ c2 z < 2^30 * BB z ∧
    0 < c3 z ∧ c3 z % 9 = 1 ∧ c3 z % 2304 = 2098 ∧ c3 z % 301989888 = 161613874 ∧ c3 z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [c1, c2, c3, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨4454445370712537431954,12116574790945106558976⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨40090008336412836887585,109049173118505959030784⟩
private abbrev f1 : TriplingLowerAffineForm := ⟨1062872066057163582638909739826,2891127359258181644557611958272⟩
private abbrev f1u : TriplingLowerAffineForm := ⟨9565848594514472243750187658433,26020146233323634801018507624448⟩
private abbrev f2 : TriplingLowerAffineForm := ⟨2519400452876239603291040551474,6853042629352726861173598715904⟩
private abbrev f2u : TriplingLowerAffineForm := ⟨22674604075886156429619364963265,61677383664174541750562388443136⟩
private abbrev f3 : TriplingLowerAffineForm := ⟨1135010355696785525014742042674,3087351335301583621409910816768⟩
private abbrev f3u : TriplingLowerAffineForm := ⟨10215093201271069725132678384065,27786162017714252592689197350912⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_1 (z : ℕ) : c1 z = f1.value z := by
  rfl
private theorem e_1u (z : ℕ) : 9*c1 z-1 = f1u.value z := by
  dsimp [c1, f1u, TriplingLowerAffineForm.value]; omega
private theorem e_2 (z : ℕ) : c2 z = f2.value z := by
  rfl
private theorem e_2u (z : ℕ) : 9*c2 z-1 = f2u.value z := by
  dsimp [c2, f2u, TriplingLowerAffineForm.value]; omega
private theorem e_3 (z : ℕ) : c3 z = f3.value z := by
  rfl
private theorem e_3u (z : ℕ) : 9*c3 z-1 = f3u.value z := by
  dsimp [c3, f3u, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[41] (BB z) = shortcutStep^[72] (9*c1 z-1) := by
  rw [e_B, e_1u]; exact joinEq (i:=41) (j:=72) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[79] (c1 z) = shortcutStep^[85] (9*c2 z-1) := by
  rw [e_1, e_2u]; exact joinEq (i:=79) (j:=85) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[84] (c2 z) = shortcutStep^[67] (9*c3 z-1) := by
  rw [e_2, e_3u]; exact joinEq (i:=84) (j:=67) (by decide +kernel) z

theorem meet4 (z : ℕ) : shortcutStep^[67] (c3 z) = shortcutStep^[47] (9*BB z-1) := by
  rw [e_3, e_Bu]; exact joinEq (i:=67) (j:=47) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (c1 z) ∧ ¬Row314OwnThreeFourFive.Raised (c2 z) ∧ ¬Row314OwnThreeFourFive.Raised (c3 z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [c1, c2, c3, BB, hh]; refine ⟨?_,?_,?_⟩ <;> omega

theorem live1 (z : ℕ) : Live (c1 z) := by
  rw [show c1 z = 82+288*(3690528007142929106385103263+10038636664090908488047263744*z) by simp only [c1]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live2 (z : ℕ) : Live (c2 z) := by
  rw [show c2 z = 82+288*(8747918239153609733649446359+23795286907474746045741662208*z) by simp only [c2]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live3 (z : ℕ) : Live (c3 z) := by
  rw [show c3 z = 82+288*(3941008179502727517412298759+10719969914241609796562190336*z) by simp only [c3]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z)) (o3 : W (c3 z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(c1 z, true), (c2 z, true), (c3 z, true)] := by
  obtain ⟨p1,r1,_,_,_,p2,r2,_,_,_,p3,r3,_,_,_⟩ := helper_facts z
  exact ⟨p1, r1, o1, ⟨_,_,meet1 z⟩, p2, r2, o2, ⟨_,_,meet2 z⟩, p3, r3, o3, ⟨_,_,meet3 z⟩, ⟨_,_,meet4 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z)) (o3 : W (c3 z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z o1 o2 o3) below

end Ball2

#print axioms chain_labels
#print axioms frontier_iff
#print axioms Ball0.pay
#print axioms Ball1.pay
#print axioms Ball3.pay
#print axioms Ball4.pay
#print axioms Ball5.pay
#print axioms Ball2.pay
end CollatzConjecture.Row314AnchorTwoHelper
