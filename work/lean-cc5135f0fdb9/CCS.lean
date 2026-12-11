import Collatz.Community.Ledger.TowerJumpIsCollatz

/-!
# Thin crest classes already suffice for the tower jump

Part think-ba586ef239a8. Write `F x = P (x - 1)` for a shortcut-invariant label `P`. The tower
jump at a crest `c` (`c ≡ 1 mod 4`) is `F c → F (3c)`, i.e. `P (c-1) → P (3c-1)`.
`DeepTowerJumpOne` / `DeepTowerJumpTwo` (@matthewhart) and `TowerJumpMod3` (@mali) show that the
crests with `3 ∣ c` (`c ≡ 9 mod 12`, Cadogan's `y ≡ 2 mod 3`, `c = 4y+1`) suffice.

`CrestJumpOn M rs P` is the jump at every crest `c ≥ 5` with `c % M ∈ rs`. Proved here:

* `collatz_iff_not_three`: the complementary crests `3 ∤ c` suffice; in the crest-link form
  `collatz_iff_crest_link_not_two`: Collatz ⇔ `∀ y > 0, y % 3 ≠ 2 → R y → R (9y+2)`.
* `collatz_iff_crest_17_mod_24`, `collatz_iff_crest_1_mod_24`, `collatz_iff_crest_9_mod_24`:
  each of these single classes suffices on its own (`y ≡ 4, 0, 2 mod 6`), so every class of
  `y mod 3` suffices on its own.
* `collatz_iff_crest_41_mod_48`, `collatz_iff_crest_link_ten_mod_twelve`: the class
  `c ≡ 41 (mod 48)`, i.e. `y ≡ 10 (mod 12)`, one twelfth of all crests, suffices.

Method (as in `DeepTowerJumpTwo`): a finite tree of residue progressions of `x ≥ 3`; on each, a
word of moves leads to a strictly smaller index `≥ 2`. Moves: `F(2y-1) ↔ F y` (`A`/`a`),
`F(2u) ↔ F(3u)` (`B`/`b`), the free jump `F x ↔ F(3x)` at `x ≡ 3 mod 4` (`J`/`k`), and the paid
jump `F y → F(3y)` only at crests `y ≥ 5` in the class (`j`). Trees found by computer search and
checked by the kernel. This proves no jump; it shrinks the family to be proved.
-/

namespace CollatzConjecture.CrestClassSuffices

open TowerJumpIsCollatz

/-- The forward tower jump at every crest `c ≥ 5` whose residue mod `M` lies in `rs`. -/
def CrestJumpOn (M : ℕ) (rs : List ℕ) (P : ℕ → Prop) : Prop :=
  ∀ c : ℕ, 5 ≤ c → c % 4 = 1 → c % M ∈ rs → P (c - 1) → P (3 * c - 1)

/-- A larger family of jumps gives every smaller one. -/
theorem CrestJumpOn.mono {P : ℕ → Prop} {M M' : ℕ} {rs rs' : List ℕ}
    (sub : ∀ c, c % 4 = 1 → c % M ∈ rs → c % M' ∈ rs') (h : CrestJumpOn M' rs' P) :
    CrestJumpOn M rs P :=
  fun c h5 h4 hm => h c h5 h4 (sub c h4 hm)

private abbrev F (P : ℕ → Prop) (x : ℕ) := P (x - 1)

section edges

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))

include hp

private theorem oddEdge {x y : ℕ} (eqn : x+1 = 2*y) : F P x ↔ F P y := by
  have e : shortcutStep (x-1) = y-1 := by rw [ss_even _ (by omega)]; omega
  simpa only [F,e] using hp (x-1)

private theorem evenEdge {x y : ℕ} (hx : 0 < x) (eqn : 3*x = 2*y) :
    F P x ↔ F P y := by
  have e : shortcutStep (x-1) = y-1 := by rw [ss_odd _ (by omega)]; omega
  simpa only [F,e] using hp (x-1)

private theorem freeJump {x : ℕ} (hx : x % 4 = 3) : F P x ↔ F P (3*x) := by
  let q := x/4
  have ex : x = 4*q+3 := by dsimp [q]; omega
  exact (oddEdge hp (y:=2*q+2) (by omega)).trans
    ((evenEdge hp (y:=3*q+3) (by omega) (by omega)).trans
    (((oddEdge hp (x:=6*q+5) (by omega)).symm).trans
    (oddEdge hp (x:=3*x) (by omega)).symm))

end edges

/-- A descent for every member of one affine progression. -/
def Descent (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ t : ℕ, ∃ y, 2 ≤ y ∧ y < a*t+b ∧ (P (y - 1) → P (a*t+b - 1))

private theorem splitTwo {P : ℕ → Prop} {a b : ℕ} (h0 : Descent P (2*a) b)
    (h1 : Descent P (2*a) (b+a)) : Descent P a b := by
  intro t
  rcases Nat.mod_two_eq_zero_or_one t with e | o
  · have et : t = 2*(t/2) := by omega
    simpa only [show a*t+b = (2*a)*(t/2)+b by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h0 (t/2)
  · have et : t = 2*(t/2)+1 := by omega
    simpa only [show a*t+b = (2*a)*(t/2)+(b+a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h1 (t/2)

private theorem splitThree {P : ℕ → Prop} {a b : ℕ} (h0 : Descent P (3*a) b)
    (h1 : Descent P (3*a) (b+a)) (h2 : Descent P (3*a) (b+2*a)) : Descent P a b := by
  intro t
  have rem : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases rem with r | r | r
  · have et : t = 3*(t/3) := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+b by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h0 (t/3)
  · have et : t = 3*(t/3)+1 := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+(b+a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h1 (t/3)
  · have et : t = 3*(t/3)+2 := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+(b+2*a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h2 (t/3)

abbrev Aff := ℕ × ℕ

def atIndex (p : Aff) (t : ℕ) := p.1*t + p.2

/-- Check that `L*x+s = R*y` holds throughout two progressions. -/
def aligns (L : ℕ) (x : Aff) (s R : ℕ) (y : Aff) : Bool :=
  decide (L*x.1 = R*y.1 ∧ L*x.2+s = R*y.2)

private theorem aligns_sound {L s R : ℕ} {x y : Aff} (h : aligns L x s R y = true) (t : ℕ) :
    L*atIndex x t+s = R*atIndex y t := by
  obtain ⟨h1,h2⟩ := of_decide_eq_true h
  unfold atIndex
  calc L*(x.1*t+x.2)+s = (L*x.1)*t+(L*x.2+s) := by ring
       _ = R*(y.1*t+y.2) := by rw [h1,h2]; ring

def residue (p : Aff) (m r : ℕ) : Bool := decide (p.1 % m = 0 ∧ p.2 % m = r)

private theorem residue_sound {p : Aff} {m r : ℕ} (h : residue p m r = true) (t : ℕ) :
    atIndex p t % m = r := by
  obtain ⟨h0,hr⟩ := of_decide_eq_true h
  unfold atIndex
  rw [Nat.add_mod, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod, hr]

/-- The whole progression lies in the crest class. -/
def inClass (M : ℕ) (rs : List ℕ) (p : Aff) : Bool := decide (p.1 % M = 0 ∧ p.2 % M ∈ rs)

private theorem inClass_sound {M : ℕ} {rs : List ℕ} {p : Aff} (h : inClass M rs p = true)
    (t : ℕ) : atIndex p t % M ∈ rs := by
  obtain ⟨h0,hr⟩ := of_decide_eq_true h
  have e : atIndex p t % M = p.2 % M := by
    unfold atIndex
    rw [Nat.add_mod, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
  rw [e]; exact hr

/-- Moves, followed from the index to be proved toward a cheaper index. -/
inductive Move where
  | halfOdd | invHalfOdd | toThree | toTwo | freeUp | freeDown | paidDown

def parseMove : Char → Option Move
  | 'A' => some .halfOdd
  | 'a' => some .invHalfOdd
  | 'B' => some .toThree
  | 'b' => some .toTwo
  | 'J' => some .freeUp
  | 'k' => some .freeDown
  | 'j' => some .paidDown
  | _ => none

def next (m : Move) (x : Aff) : Aff :=
  match m with
  | .halfOdd => (x.1/2, (x.2+1)/2)
  | .invHalfOdd => (2*x.1, 2*x.2-1)
  | .toThree => (3*x.1/2, 3*x.2/2)
  | .toTwo => (2*x.1/3, 2*x.2/3)
  | .freeUp => (3*x.1, 3*x.2)
  | .freeDown => (x.1/3, x.2/3)
  | .paidDown => (x.1/3, x.2/3)

def permitted (M : ℕ) (rs : List ℕ) (m : Move) (x y : Aff) : Bool :=
  match m with
  | .halfOdd => aligns 1 x 1 2 y
  | .invHalfOdd => aligns 1 y 1 2 x
  | .toThree => decide (0 < x.2) && aligns 3 x 0 2 y
  | .toTwo => decide (0 < y.2) && aligns 3 y 0 2 x
  | .freeUp => residue x 4 3 && aligns 3 x 0 1 y
  | .freeDown => residue y 4 3 && aligns 3 y 0 1 x
  | .paidDown => decide (5 ≤ y.2) && residue y 4 1 && inClass M rs y && aligns 3 y 0 1 x

private theorem permitted_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {M : ℕ} {rs : List ℕ} (h : CrestJumpOn M rs P) {x y : Aff} (m : Move)
    (hm : permitted M rs m x y = true) (t : ℕ) : F P (atIndex y t) → F P (atIndex x t) := by
  have pos (p : Aff) (h0 : 0 < p.2) : 0 < atIndex p t := by unfold atIndex; omega
  cases m with
  | halfOdd =>
    exact (oddEdge hp (by simpa using aligns_sound hm t)).mpr
  | invHalfOdd =>
    exact (oddEdge hp (by simpa using aligns_sound hm t)).mp
  | toThree =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    exact (evenEdge hp (pos x (of_decide_eq_true p)) (by simpa using aligns_sound e t)).mpr
  | toTwo =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    exact (evenEdge hp (pos y (of_decide_eq_true p)) (by simpa using aligns_sound e t)).mp
  | freeUp =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    have eqv : 3*atIndex x t = atIndex y t := by simpa using aligns_sound e t
    rw [← eqv]
    exact (freeJump hp (residue_sound p t)).mpr
  | freeDown =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    have eqv : 3*atIndex y t = atIndex x t := by simpa using aligns_sound e t
    rw [← eqv]
    exact (freeJump hp (residue_sound p t)).mp
  | paidDown =>
    obtain ⟨pqr,e⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨pq,r⟩ := Bool.and_eq_true_iff.mp pqr
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp pq
    have eqv : 3*atIndex y t = atIndex x t := by simpa using aligns_sound e t
    have big : 5 ≤ atIndex y t := by
      have := of_decide_eq_true p; unfold atIndex; omega
    rw [← eqv]
    exact h _ big (residue_sound q t) (inClass_sound r t)

def replay (M : ℕ) (rs : List ℕ) (x : Aff) : List Char → Option Aff
  | [] => some x
  | c :: w => do
    let m ← parseMove c
    let y := next m x
    if permitted M rs m x y then replay M rs y w else none

private theorem replay_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {M : ℕ} {rs : List ℕ} (h : CrestJumpOn M rs P) (w : List Char) (x z : Aff)
    (hw : replay M rs x w = some z) (t : ℕ) : F P (atIndex z t) → F P (atIndex x t) := by
  induction w generalizing x with
  | nil =>
    have e : x = z := Option.some.inj hw
    rw [e]; exact id
  | cons c w ih =>
    cases e : parseMove c with
    | none => simp [replay, e] at hw
    | some m =>
      by_cases ok : permitted M rs m x (next m x) = true
      · have hx : replay M rs (next m x) w = some z := by simpa [replay,e,ok] using hw
        exact fun hz => permitted_sound hp h m ok t (ih _ hx hz)
      · simp [replay,e,ok] at hw

def validLeaf (M : ℕ) (rs : List ℕ) (x : Aff) (word : String) : Bool :=
  match replay M rs x word.toList with
  | some y => decide (2 ≤ y.2 ∧ y.1 ≤ x.1 ∧ y.2 < x.2)
  | none => false

private theorem validLeaf_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {M : ℕ} {rs : List ℕ} (h : CrestJumpOn M rs P) (a b : ℕ) (w : String)
    (v : validLeaf M rs (a,b) w = true) : Descent P a b := by
  cases e : replay M rs (a,b) w.toList with
  | none => simp [validLeaf,e] at v
  | some z =>
    have ⟨lo,sl,base⟩ : 2 ≤ z.2 ∧ z.1 ≤ a ∧ z.2 < b := by simpa [validLeaf,e] using v
    intro t
    refine ⟨atIndex z t, ?_, ?_, replay_sound hp h _ _ _ e t⟩
    · unfold atIndex; omega
    · unfold atIndex; exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t sl) base

inductive Tree where
  | leaf : String → Tree
  | two : Tree → Tree → Tree
  | three : Tree → Tree → Tree → Tree

def validTree (M : ℕ) (rs : List ℕ) : Tree → ℕ → ℕ → Bool
  | .leaf w, a, b => validLeaf M rs (a,b) w
  | .two s t, a, b => validTree M rs s (2*a) b && validTree M rs t (2*a) (b+a)
  | .three r s t, a, b =>
    validTree M rs r (3*a) b && validTree M rs s (3*a) (b+a) && validTree M rs t (3*a) (b+2*a)

private theorem validTree_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {M : ℕ} {rs : List ℕ} (h : CrestJumpOn M rs P) (tr : Tree) (a b : ℕ)
    (ht : validTree M rs tr a b = true) : Descent P a b := by
  induction tr generalizing a b with
  | leaf w => exact validLeaf_sound hp h a b w ht
  | two s t ihs iht =>
    have ⟨hs,ht'⟩ := Bool.and_eq_true_iff.mp ht
    exact splitTwo (ihs _ _ hs) (iht _ _ ht')
  | three r s t ihr ihs iht =>
    have ⟨hrs,ht'⟩ := Bool.and_eq_true_iff.mp ht
    have ⟨hr,hs⟩ := Bool.and_eq_true_iff.mp hrs
    exact splitThree (ihr _ _ hr) (ihs _ _ hs) (iht _ _ ht')

/-- **A valid certificate gives every positive label from the label at one.** -/
theorem label_of_certificate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {M : ℕ} {rs : List ℕ} (tr : Tree) (cert : validTree M rs tr 1 3 = true)
    (h : CrestJumpOn M rs P) (h1 : P 1) (n : ℕ) (hn : 0 < n) : P n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases one : n = 1
    · simpa only [one] using h1
    · obtain ⟨y, lo, hi, eqv⟩ := validTree_sound hp h tr 1 3 cert (n-2)
      have e : 1*(n-2)+3 = n+1 := by omega
      rw [e] at eqv hi
      have lower : P (y-1) := ih (y-1) (by omega) (by omega)
      simpa only [Nat.add_sub_cancel] using eqv lower

private theorem reaches_invariant (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- **Collatz ⇔ the tower jump on one crest class**, given a certificate for that class. -/
theorem collatz_iff_of_certificate {M : ℕ} {rs : List ℕ} (tr : Tree)
    (cert : validTree M rs tr 1 3 = true) :
    (∀ n, 0 < n → ReachesOne n) ↔ CrestJumpOn M rs ReachesOne := by
  constructor
  · intro H c hc _ _ _
    exact H _ (by omega)
  · intro h
    exact label_of_certificate reaches_invariant tr cert h ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

/-- Certificate for the crests with `3 ∤ c`. -/
def certNotThree : Tree :=
  (.two
    (.leaf "A")
    (.two
      (.three
        (.three
          (.three
            (.leaf "BaJaaaabbbajAABABBkjA")
            (.leaf "BaJaababaabajAAABABBkjA")
            (.leaf "BaJaaaabbbajAABjAA"))
          (.leaf "aJbajAA")
          (.leaf "aJbajAA"))
        (.three
          (.leaf "aj")
          (.leaf "aj")
          (.leaf "abb"))
        (.leaf "b"))
      (.leaf "BA")))

theorem certNotThree_valid : validTree 3 [1,2] certNotThree 1 3 = true := by decide +kernel

/-- **Collatz ⇔ the tower jump at the crests with `3 ∤ c` alone.** -/
theorem collatz_iff_not_three :
    (∀ n, 0 < n → ReachesOne n) ↔ CrestJumpOn 3 [1,2] ReachesOne :=
  collatz_iff_of_certificate certNotThree certNotThree_valid

/-- Certificate for the crests `c ≡ 17 (mod 24)`. -/
def certC24r17 : Tree :=
  (.two (.leaf "A") (.two (.three (.three (.two (.two (.leaf "BBk") (.leaf "BBJaaaabajakjAkA"))
  (.leaf "BBaJaabajAAJaababajAAAkA")) (.leaf "aJbajAA") (.three (.three (.leaf
  "BaJaababbaaaaaabajAAABBBABBkjAkbajAA") (.leaf "aJbababajAk") (.leaf
  "BaJaaaabbbaabajAAABAAABABk")) (.three (.leaf "BaJaaaabaaaabajakjAAABAAAABABk") (.leaf
  "aJaabaababajAAAkA") (.leaf "BaJaababbaabajAAABAABABk")) (.leaf "aJbabajAA"))) (.three (.leaf
  "BaJaababajAAAk") (.two (.two (.leaf "BBk") (.leaf "BBJaaaabajAAJaababajAAAAABkA")) (.leaf
  "BBaJaabajAAABBaJaabajababajAAAAABkA")) (.leaf "abb")) (.leaf "b")) (.leaf "BA")))

theorem certC24r17_valid : validTree 24 [17] certC24r17 1 3 = true := by decide +kernel

/-- **Collatz ⇔ the tower jump at the crests `c ≡ 17 (mod 24)` alone.** -/
theorem collatz_iff_crest_17_mod_24 :
    (∀ n, 0 < n → ReachesOne n) ↔ CrestJumpOn 24 [17] ReachesOne :=
  collatz_iff_of_certificate certC24r17 certC24r17_valid

/-- Certificate for the crests `c ≡ 1 (mod 24)`. -/
def certC24r1 : Tree :=
  (.two (.leaf "A") (.two (.three (.three (.two (.two (.leaf "BBk") (.leaf
  "BBJbaaaabajAAABBBBJbbbaaaababajAAAAABAAk")) (.two (.two (.two (.leaf "BBBJAJaababajAAAAABA")
  (.leaf "aJaaaaaaaaaaaabajAAABBBABABjAAAAAABBkjAA")) (.leaf "BBBAA")) (.leaf
  "aJaaaaaaaaaaaabajAAABBBABjAAAAAAAABkAb"))) (.three (.leaf "aJbaaabajAAABBJAJaababajAAAAABk")
  (.three (.leaf "aJaabbaaabajAAABBAABJAJaababajAAAAABk") (.leaf "BaJaababbabajAAAABA") (.two
  (.two (.leaf "BBJbaaaababajAAAAABk") (.leaf "BBk")) (.leaf "BBaJaaaabbabbabajAAAABAAA"))) (.leaf
  "BaJaaaabbaabajAAABAABBAJaababajAAAAABk")) (.leaf "aJbajAA")) (.three (.three (.leaf "aaabajAA")
  (.leaf "aJaaaabajAAABBBJbbaaaababajAAAAABAAk") (.leaf "aJaaaababajAAAAABk")) (.three (.three
  (.leaf "aaaaaaababajAAAAABAA") (.leaf "abaaabajAAA") (.leaf
  "aaaaaaabajAAABBBJbbaaaababajAAAAABAAAA")) (.leaf "abaj") (.leaf "aJbaabajAAA")) (.leaf "abb"))
  (.leaf "b")) (.leaf "BA")))

theorem certC24r1_valid : validTree 24 [1] certC24r1 1 3 = true := by decide +kernel

/-- **Collatz ⇔ the tower jump at the crests `c ≡ 1 (mod 24)` alone.** -/
theorem collatz_iff_crest_1_mod_24 :
    (∀ n, 0 < n → ReachesOne n) ↔ CrestJumpOn 24 [1] ReachesOne :=
  collatz_iff_of_certificate certC24r1 certC24r1_valid

/-- Certificate for the crests `c ≡ 9 (mod 24)`. -/
def certC24r9 : Tree :=
  (.two (.leaf "A") (.two (.three (.three (.leaf "aJbajk") (.three (.leaf
  "BaJaabajAAJAJaabababajAAAAAA") (.leaf "BaJaabajAAJAJaaaabaabajAAjAAAAA") (.three (.leaf
  "BaJaabajAAJAJaababababajAAAAkA") (.leaf "BaJaabajAAJAJaaaabaabajkjAAAAk") (.leaf
  "BaJaabajkAbbb"))) (.leaf "BaJaabajAAJAJaababajAAAAABk")) (.three (.three (.leaf
  "aJaaaababajAAAAABk") (.leaf "aaabajAA") (.leaf "BaJaabaaaaaaababajAAAAABAABjAAk")) (.leaf
  "BaJaababajAAkA") (.leaf "abb")) (.leaf "b")) (.leaf "BA")))

theorem certC24r9_valid : validTree 24 [9] certC24r9 1 3 = true := by decide +kernel

/-- **Collatz ⇔ the tower jump at the crests `c ≡ 9 (mod 24)` alone.** -/
theorem collatz_iff_crest_9_mod_24 :
    (∀ n, 0 < n → ReachesOne n) ↔ CrestJumpOn 24 [9] ReachesOne :=
  collatz_iff_of_certificate certC24r9 certC24r9_valid

/-- Certificate for the crests `c ≡ 41 (mod 48)`. -/
def certC48r41 : Tree :=
  (.two (.leaf "A") (.two (.three (.three (.two (.two (.leaf "BBk") (.leaf "BBJaaaabajakjAkA"))
  (.leaf "BBaJaabajAAJAJaabajakjAkA")) (.leaf "aJbajAA") (.two (.two (.leaf
  "BBJaaaabajAAABBBJbbaaaabajakjAAABAAk") (.leaf "BBk")) (.three (.leaf "BBaJaabajakabajAAABABk")
  (.leaf "BBaJaabaaabajAAJAJaabajakjAAABAAABk") (.three (.leaf "BBaJaaaabaabbbaabajAAABAAABAAj")
  (.leaf "BBaJaabajAAJAJaabajakbaabajAAABABBkj") (.leaf "BBaJaabaaabajakabajAAABABAAj")))))
  (.three (.two (.leaf "BBaJaabajakjAk") (.two (.leaf "BBJbbaabajAk") (.leaf "BBk"))) (.two (.two
  (.leaf "BBk") (.leaf "BBJaaaabajAAJAJaabajakjAAABkA")) (.leaf
  "BBaJaabajAAABBaJaabajAAJaabajakjAAABkA")) (.leaf "abb")) (.leaf "b")) (.leaf "BA")))

theorem certC48r41_valid : validTree 48 [41] certC48r41 1 3 = true := by decide +kernel

/-- **Collatz ⇔ the tower jump at the crests `c ≡ 41 (mod 48)` alone** (one crest in twelve). -/
theorem collatz_iff_crest_41_mod_48 :
    (∀ n, 0 < n → ReachesOne n) ↔ CrestJumpOn 48 [41] ReachesOne :=
  collatz_iff_of_certificate certC48r41 certC48r41_valid

private theorem crest_low (y : ℕ) : ReachesOne (4*y+1-1) ↔ ReachesOne y := by
  have e1 : shortcutStep (4*y+1-1) = 2*y := by rw [ss_even _ (by omega)]; omega
  have e2 : shortcutStep (2*y) = y := by rw [ss_even _ (by omega)]; omega
  rw [reaches_invariant (4*y+1-1), e1, reaches_invariant (2*y), e2]

private theorem crest_high (y : ℕ) : ReachesOne (3*(4*y+1)-1) ↔ ReachesOne (9*y+2) := by
  have e1 : shortcutStep (3*(4*y+1)-1) = 6*y+1 := by rw [ss_even _ (by omega)]; omega
  have e2 : shortcutStep (6*y+1) = 9*y+2 := by rw [ss_odd _ (by omega)]; omega
  rw [reaches_invariant (3*(4*y+1)-1), e1, reaches_invariant (6*y+1), e2]

/-- **The complementary crest-link family suffices**: Collatz ⇔ the crest link `R y → R (9y+2)`
for every `y > 0` with `y ≢ 2 (mod 3)`. -/
theorem collatz_iff_crest_link_not_two :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ y : ℕ, 0 < y → y % 3 ≠ 2 → ReachesOne y → ReachesOne (9*y+2) := by
  rw [collatz_iff_not_three]
  constructor
  · intro h y hy h3 hr
    have hm : (4*y+1) % 3 ∈ [1,2] := by
      have : (4*y+1) % 3 = 1 ∨ (4*y+1) % 3 = 2 := by omega
      simpa using this
    exact (crest_high y).mp (h (4*y+1) (by omega) (by omega) hm ((crest_low y).mpr hr))
  · intro h c hc c4 hm hr
    obtain ⟨y, rfl⟩ : ∃ y, c = 4*y+1 := ⟨c/4, by omega⟩
    have hm' : (4*y+1) % 3 = 1 ∨ (4*y+1) % 3 = 2 := by simpa using hm
    exact (crest_high y).mpr (h y (by omega) (by omega) ((crest_low y).mp hr))

/-- **One crest link in twelve suffices**: Collatz ⇔ `R y → R (9y+2)` for `y ≡ 10 (mod 12)`. -/
theorem collatz_iff_crest_link_ten_mod_twelve :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ y : ℕ, y % 12 = 10 → ReachesOne y → ReachesOne (9*y+2) := by
  rw [collatz_iff_crest_41_mod_48]
  constructor
  · intro h y hy hr
    have hm : (4*y+1) % 48 ∈ [41] := by
      have : (4*y+1) % 48 = 41 := by omega
      simpa using this
    exact (crest_high y).mp (h (4*y+1) (by omega) (by omega) hm ((crest_low y).mpr hr))
  · intro h c hc c4 hm hr
    obtain ⟨y, rfl⟩ : ∃ y, c = 4*y+1 := ⟨c/4, by omega⟩
    have hm' : (4*y+1) % 48 = 41 := by simpa using hm
    exact (crest_high y).mpr (h y (by omega) ((crest_low y).mp hr))

end CollatzConjecture.CrestClassSuffices
