import Mathlib
import Collatz.Community.Ledger.TriplingProfile214Core

/-! # Profile (2;1,4) from seven rows, without the (2;2,5) row

Write `QS P c` for `P c ↔ P (9 c - 1)` (`TriplingProfile214.Q`). The (2;1,4) parents are `B = 10 + 144 k`.

`relative`: for every `T`-invariant `P`, if `QS P c` holds at every positive `c` in the seven classes
`46 mod 144` (2;1,3), `244 mod 288` (2;2,4), `568 mod 576` (2;3,5), `91 mod 144` (3;0,3), `118 mod 288` (3;1,3),
`82 mod 288` (3;1,4), `460 mod 576` (3;2,5), then `QS P (10 + 144 k)` for every `k`. No gate of the row
(2;2,5) (`28 mod 288`) is used.

`local_step` is the local form: `QS P B` at a target parent follows from `QS P c` at the seven-class parents
`c < 24583 B` and at the target parents `c < B`. So the target row is used only strictly below its own parent.

The certificate is a residue tree over `k` with 265 leaves (progressions `k = a + s t`, lcm of moduli 62208). Each
leaf carries two words (packed in base 7, `TriplingProfile214.unpack`) in the letters D H O I G R of
`TriplingTowerForkRoute` that take `u = 5 + 72 k` and `v = 101 + 1458 k` to one affine form in `t`, valid for all
`t ≥ 0`; every gate is accepted by `gateS`. Credit: cover `c214_low225.tsv` (SHA-256 f717ed0d…35bb) and its
exact Python checker by the Fable worker of @mali (findings n-2bbf8ad1c5); the checker infrastructure (`follow`,
`walk_label`, `target_iff`, `unpack`) is that of `TriplingProfile214Core`. -/

namespace CollatzConjecture.TriplingProfile214Seven
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- The comparison at a parent (that of `TriplingProfile214`). -/
abbrev QS (P : ℕ → Prop) (c : ℕ) : Prop := TriplingProfile214.Q P c

/-- The local helper bound. -/
def KS : ℕ := 24583

/-- The parents of the seven rows (2;1,3) (2;2,4) (2;3,5) (3;0,3) (3;1,3) (3;1,4) (3;2,5). -/
def inS (n : ℕ) : Bool :=
  n%144 == 46 || n%288 == 244 || n%576 == 568 ||
  n%144 == 91 || n%288 == 118 || n%288 == 82 || n%576 == 460

theorem inS_mod (n : ℕ) : inS (n % 576) = inS n := by
  simp only [inS, Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576),
    Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod]

/-- Every value of `a + s t` lies in the seven classes. -/
def resS (a s : ℕ) : Bool :=
  (List.range (576 / Nat.gcd s 576)).all fun i => inS (a + Nat.gcd s 576 * i)

theorem resS_sound {a s : ℕ} (h : resS a s = true) (t : ℕ) : inS (a + s*t) = true := by
  have gpos : 0 < Nat.gcd s 576 := Nat.gcd_pos_of_pos_right _ (by decide)
  obtain ⟨s', hs⟩ := Nat.gcd_dvd_left s 576
  obtain ⟨m', hm⟩ := Nat.gcd_dvd_right s 576
  set g := Nat.gcd s 576 with hg
  have hm' : 576 / g = m' := by
    conv_lhs => rw [hm]
    exact Nat.mul_div_cancel_left _ gpos
  have mpos : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h0 | h0
    · rw [h0, Nat.mul_zero] at hm; exact absurd hm (by decide)
    · exact h0
  have i_lt : s'*t % m' < 576 / g := by rw [hm']; exact Nat.mod_lt _ mpos
  have hi := List.all_eq_true.mp h _ (List.mem_range.mpr i_lt)
  have key : s*t = 576*(s'*t/m') + g*(s'*t%m') := by
    conv_lhs => rw [hs]
    conv_rhs => rw [hm]
    rw [Nat.mul_assoc, Nat.mul_assoc g m', ← Nat.mul_add, Nat.div_add_mod]
  rw [← inS_mod] at hi ⊢
  rw [key, show a + (576*(s'*t/m') + g*(s'*t%m')) = (a + g*(s'*t%m')) + 576*(s'*t/m') by ring,
    Nat.add_mul_mod_self_left]
  exact hi

/-- A gate at the leaf parent `B = pa + ps t`: below `KS B`, and either every value in the seven classes, or
every value a target parent below `B`. -/
def gateS (pa ps : ℕ) (x : Form) : Bool :=
  decide (x.1 < KS*pa) && decide (x.2 ≤ KS*ps) &&
  (resS x.1 x.2 || (decide (x.1 % 144 = 10) && decide (x.2 % 144 = 0) && decide (x.1 < pa) && decide (x.2 ≤ ps)))

/-- What a leaf at the target parent `B` may use. -/
structure HypsS (P : ℕ → Prop) (B : ℕ) : Prop where
  prof : ∀ c, 0 < c → inS c = true → c < KS*B → QS P c
  own : ∀ c, 0 < c → c % 144 = 10 → c < B → QS P c

theorem gateS_sound {P : ℕ → Prop} {pa ps t : ℕ} (H : HypsS P (pa + ps*t))
    (x : Form) (pos : 0 < value x t) (ok : gateS pa ps x = true) : QS P (value x t) := by
  obtain ⟨a, s⟩ := x
  simp only [gateS, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨ka, ks⟩, hr | ⟨⟨⟨h10, h0⟩, ha⟩, hs⟩⟩ := ok
  · change 0 < a + s*t at pos
    change QS P (a + s*t)
    have bound : a + s*t < KS*(pa + ps*t) := by
      have : s*t ≤ KS*ps*t := Nat.mul_le_mul_right t ks
      nlinarith
    exact H.prof _ pos (resS_sound hr t) bound
  · change 0 < a + s*t at pos
    change QS P (a + s*t)
    have hm : (a + s*t) % 144 = 10 := by
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
      rw [hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]; exact h10
    have : s*t ≤ ps*t := Nat.mul_le_mul_right t hs
    exact H.own _ pos hm (by omega)

/-! ## Leaves and the tree -/

inductive SevenTree where
  | leaf (l r : ℕ)
  | two (x y : SevenTree)
  | three (x y z : SevenTree)

/-- A leaf at the class `k ≡ a (mod s)`: the two words take `u` and `v` to one affine form, for all `t ≥ 0`. -/
def leafS (a s l r : ℕ) : Bool :=
  match follow (gateS (10+144*a) (144*s)) (5+72*a, 72*s) (TriplingProfile214.unpack 1000 l),
        follow (gateS (10+144*a) (144*s)) (101+1458*a, 1458*s) (TriplingProfile214.unpack 1000 r) with
  | some x, some y => decide (x = y)
  | _, _ => false

def checkS : SevenTree → ℕ → ℕ → Bool
  | .leaf l r, a, s => leafS a s l r
  | .two x y, a, s => checkS x a (2*s) && checkS y (a+s) (2*s)
  | .three x y z, a, s => checkS x a (3*s) && checkS y (a+s) (3*s) && checkS z (a+2*s) (3*s)

theorem leafS_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {a s l r k : ℕ}
    (h : leafS a s l r = true) (hk : k % s = a) (H : HypsS P (10+144*k)) : QS P (10+144*k) := by
  have ekt : k = a + s*(k/s) := by
    have := Nat.div_add_mod k s
    rw [hk] at this
    linarith
  generalize k / s = t at ekt
  subst ekt
  show TriplingProfile214.Q P _
  rw [TriplingProfile214.target_iff hp]
  have Ht : HypsS P (10+144*a + 144*s*t) := by
    rw [show 10+144*a + 144*s*t = 10+144*(a+s*t) by ring]; exact H
  have gate : ∀ c : Form, 0 < value c t → value c t % 9 = 1 →
      gateS (10+144*a) (144*s) c = true → (P (value c t) ↔ P (9*value c t-1)) :=
    fun c pc _ ok => gateS_sound Ht c pc ok
  unfold leafS at h
  split at h
  · rename_i x y hx hy
    have ex : x = y := of_decide_eq_true h
    have lu := walk_label hp gate _ _ _ hx
    have lv := walk_label hp gate _ _ _ hy
    have vu : value (5+72*a, 72*s) t = 5+72*(a+s*t) := by simp only [value]; ring
    have vv : value (101+1458*a, 1458*s) t = 101+1458*(a+s*t) := by simp only [value]; ring
    rw [vu] at lu
    rw [vv, ← ex] at lv
    exact lu.trans lv.symm
  · exact absurd h (by simp)

private theorem childMod {k s a p : ℕ} (hk : k % s = a) :
    k % (p*s) = a + s * ((k / s) % p) := by
  rw [Nat.mul_comm p s, Nat.mod_mul, hk]

/-- An accepted subtree gives the comparison at every target parent of its class. -/
theorem checkS_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (c : SevenTree) (a s k : ℕ), checkS c a s = true → 0 < s → k % s = a →
      HypsS P (10+144*k) → QS P (10+144*k)
  | .leaf l r, a, s, k, h, _, hk, H => leafS_sound hp h hk H
  | .two x y, a, s, k, h, spos, hk, H => by
    simp only [checkS, Bool.and_eq_true] at h
    have c := childMod (p := 2) hk
    rcases Nat.mod_two_eq_zero_or_one (k / s) with e | e
    · exact checkS_sound hp x a (2*s) k h.1 (by omega) (by rw [c, e]; simp) H
    · exact checkS_sound hp y (a+s) (2*s) k h.2 (by omega) (by rw [c, e]; ring) H
  | .three x y z, a, s, k, h, spos, hk, H => by
    simp only [checkS, Bool.and_eq_true] at h
    have c := childMod (p := 3) hk
    have e3 : (k / s) % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (show (k / s) % 3 = 0 ∨ (k / s) % 3 = 1 ∨ (k / s) % 3 = 2 by omega) with e | e | e
    · exact checkS_sound hp x a (3*s) k h.1.1 (by omega) (by rw [c, e]; simp) H
    · exact checkS_sound hp y (a+s) (3*s) k h.1.2 (by omega) (by rw [c, e]; ring) H
    · exact checkS_sound hp z (a+2*s) (3*s) k h.2 (by omega) (by rw [c, e]; ring) H

theorem twoS {x y : SevenTree} {a s : ℕ} (hx : checkS x a (2*s) = true)
    (hy : checkS y (a+s) (2*s) = true) : checkS (.two x y) a s = true := by
  simp only [checkS, Bool.and_eq_true]; exact ⟨hx, hy⟩

theorem threeS {x y z : SevenTree} {a s : ℕ} (hx : checkS x a (3*s) = true)
    (hy : checkS y (a+s) (3*s) = true) (hz : checkS z (a+2*s) (3*s) = true) :
    checkS (.three x y z) a s = true := by
  simp only [checkS, Bool.and_eq_true]; exact ⟨⟨hx, hy⟩, hz⟩

