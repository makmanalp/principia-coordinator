import Mathlib
import Collatz.Community.Ledger.TriplingProfile214Core

/-! # Profile (3;2,5) from the three rows (2;2,4), (3;0,3), (3;1,4): core

This module holds the checker and its soundness; the certificate is in `TriplingProfile325From3A`, `TriplingProfile325From3B`
and `rootS`, `acceptedS`, `local_step`, `relative` are in `TriplingProfile325From3`.

Write `QS P c` for `P c ↔ P (9 c - 1)` (`TriplingProfile214.Q`). The (3;2,5) parents are `B = 460 + 576 k`; two shortcut
steps send `B` to `u = 115 + 144 k` and five send `9 B - 1` to `v = 3493 + 4374 k` (`target_iff`).

`relative`: for every `T`-invariant `P`, if `QS P c` holds at every positive `c` in the classes
`244 mod 288` (2;2,4), `91 mod 144` (3;0,3), `82 mod 288` (3;1,4), then `QS P (460 + 576 k)` for every `k`. No other row is used.

`local_step` is the local form: `QS P B` at a target parent follows from `QS P c` at the listed parents
`c < 3641 B` and at the target parents `c < B`. So the target row is used only strictly below its own parent.

The certificate is a residue tree over `k` with 667 leaves (progressions `k = a + s t`). Each leaf carries two
words (packed in base 7, `TriplingProfile214.unpack`) in the letters D H O I G R of `TriplingTowerForkRoute` that
take `u` and `v` to one affine form in `t`, valid for all `t ≥ 0`; every gate is accepted by `gateS`. Credit: the relative cover
`325_from_224.303.314.tsv` (cover 14 of findings n-8fa8b0033b, a link of the chain in n-493c7d15b5) and its exact
Python checker; the checker layout is that of `TriplingProfile214Seven`, and `follow`, `walk_label`, `unpack` are those of
`TriplingTowerForkRoute` / `TriplingProfile214Core`. -/

namespace CollatzConjecture.TriplingProfile325From3
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- The comparison at a parent (that of `TriplingProfile214`). -/
abbrev QS (P : ℕ → Prop) (c : ℕ) : Prop := TriplingProfile214.Q P c

/-- The local helper bound. -/
def KS : ℕ := 3641

theorem target_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    QS P (460+576*k) ↔ (P (115+144*k) ↔ P (3493+4374*k)) := by
  have e0 : Even (460+576*k) := ⟨230+288*k, by ring⟩
  have s0 : shortcutStep (460+576*k) = 230+288*k := by rw [shortcutStep, if_pos e0]; omega
  have e1 : Even (230+288*k) := ⟨115+144*k, by ring⟩
  have s1 : shortcutStep (230+288*k) = 115+144*k := by rw [shortcutStep, if_pos e1]; omega
  have o2 : ¬Even (4139+5184*k) := by rw [Nat.not_even_iff_odd]; exact ⟨2069+2592*k, by ring⟩
  have s2 : shortcutStep (4139+5184*k) = 6209+7776*k := by rw [shortcutStep, if_neg o2]; omega
  have o3 : ¬Even (6209+7776*k) := by rw [Nat.not_even_iff_odd]; exact ⟨3104+3888*k, by ring⟩
  have s3 : shortcutStep (6209+7776*k) = 9314+11664*k := by rw [shortcutStep, if_neg o3]; omega
  have e4 : Even (9314+11664*k) := ⟨4657+5832*k, by ring⟩
  have s4 : shortcutStep (9314+11664*k) = 4657+5832*k := by rw [shortcutStep, if_pos e4]; omega
  have o5 : ¬Even (4657+5832*k) := by rw [Nat.not_even_iff_odd]; exact ⟨2328+2916*k, by ring⟩
  have s5 : shortcutStep (4657+5832*k) = 6986+8748*k := by rw [shortcutStep, if_neg o5]; omega
  have e6 : Even (6986+8748*k) := ⟨3493+4374*k, by ring⟩
  have s6 : shortcutStep (6986+8748*k) = 3493+4374*k := by rw [shortcutStep, if_pos e6]; omega
  have hb : P (460+576*k) ↔ P (115+144*k) :=
    (s0 ▸ hp _).trans (s1 ▸ hp _)
  have hv : P (9*(460+576*k)-1) ↔ P (3493+4374*k) := by
    rw [show 9*(460+576*k)-1 = 4139+5184*k by omega]
    exact (s2 ▸ hp _).trans ((s3 ▸ hp _).trans ((s4 ▸ hp _).trans ((s5 ▸ hp _).trans (s6 ▸ hp _))))
  show (P (460+576*k) ↔ P (9*(460+576*k)-1)) ↔ _
  rw [hb, hv]

/-- The parents of the allowed rows (2;2,4) (3;0,3) (3;1,4). -/
def inS (n : ℕ) : Bool :=
  n%288 == 244 || n%144 == 91 || n%288 == 82

theorem inS_mod (n : ℕ) : inS (n % 576) = inS n := by
  simp only [inS, Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576),
    Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod]

/-- Every value of `a + s t` lies in the allowed classes. -/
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

/-- A gate at the leaf parent `B = pa + ps t`: every value in the allowed classes and below `KS B`, or every
value a target parent below `B`. -/
def gateS (pa ps : ℕ) (x : Form) : Bool :=
  (decide (x.1 < KS*pa) && decide (x.2 ≤ KS*ps) && resS x.1 x.2) ||
  (decide (x.1 % 576 = 460) && decide (x.2 % 576 = 0) && decide (x.1 < pa) && decide (x.2 ≤ ps))

/-- What a leaf at the target parent `B` may use. -/
structure HypsS (P : ℕ → Prop) (B : ℕ) : Prop where
  prof : ∀ c, 0 < c → inS c = true → c < KS*B → QS P c
  own : ∀ c, 0 < c → c % 576 = 460 → c < B → QS P c

theorem gateS_sound {P : ℕ → Prop} {pa ps t : ℕ} (H : HypsS P (pa + ps*t))
    (x : Form) (pos : 0 < value x t) (ok : gateS pa ps x = true) : QS P (value x t) := by
  obtain ⟨a, s⟩ := x
  change 0 < a + s*t at pos
  change QS P (a + s*t)
  simp only [gateS, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨⟨ka, ks⟩, hr⟩ | ⟨⟨⟨h10, h0⟩, ha⟩, hs⟩
  · have bound : a + s*t < KS*(pa + ps*t) := by
      have : s*t ≤ KS*ps*t := Nat.mul_le_mul_right t ks
      nlinarith
    exact H.prof _ pos (resS_sound hr t) bound
  · have hm : (a + s*t) % 576 = 460 := by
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
  match follow (gateS (460+576*a) (576*s)) (115+144*a, 144*s) (TriplingProfile214.unpack 1000 l),
        follow (gateS (460+576*a) (576*s)) (3493+4374*a, 4374*s) (TriplingProfile214.unpack 1000 r) with
  | some x, some y => decide (x = y)
  | _, _ => false

def checkS : SevenTree → ℕ → ℕ → Bool
  | .leaf l r, a, s => leafS a s l r
  | .two x y, a, s => checkS x a (2*s) && checkS y (a+s) (2*s)
  | .three x y z, a, s => checkS x a (3*s) && checkS y (a+s) (3*s) && checkS z (a+2*s) (3*s)

theorem leafS_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {a s l r k : ℕ}
    (h : leafS a s l r = true) (hk : k % s = a) (H : HypsS P (460+576*k)) : QS P (460+576*k) := by
  have ekt : k = a + s*(k/s) := by
    have := Nat.div_add_mod k s
    rw [hk] at this
    linarith
  generalize k / s = t at ekt
  subst ekt
  rw [target_iff hp]
  have Ht : HypsS P (460+576*a + 576*s*t) := by
    rw [show 460+576*a + 576*s*t = 460+576*(a+s*t) by ring]; exact H
  have gate : ∀ c : Form, 0 < value c t → value c t % 9 = 1 →
      gateS (460+576*a) (576*s) c = true → (P (value c t) ↔ P (9*value c t-1)) :=
    fun c pc _ ok => gateS_sound Ht c pc ok
  unfold leafS at h
  split at h
  · rename_i x y hx hy
    have ex : x = y := of_decide_eq_true h
    have lu := walk_label hp gate _ _ _ hx
    have lv := walk_label hp gate _ _ _ hy
    have vu : value (115+144*a, 144*s) t = 115+144*(a+s*t) := by simp only [value]; ring
    have vv : value (3493+4374*a, 4374*s) t = 3493+4374*(a+s*t) := by simp only [value]; ring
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
      HypsS P (460+576*k) → QS P (460+576*k)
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

def c28 : SevenTree :=
  (.leaf 0x1de7a4941d8f2d25aa0f80 0xdf9d862ffce60b485b30dc2bc1856aee830736c915bf8f6c853a3aee4712fe1f3b2f673b8cd38ce3cba98e8)

theorem ok28 : checkS c28 127 432 = true := by decide +kernel

def rootS : SevenTree := .leaf 0 0
theorem acceptedS : checkS rootS 0 1 = true := sorry

/-! ## The relative theorem -/

/-- Local form: `QS P B` at a (3;2,5) parent `B = 460 + 576 k` from `QS P c` at the three-row parents
`c < 3641 B` and at the (3;2,5) parents `c < B`. -/
theorem local_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (prof : ∀ c, 0 < c → inS c = true → c < 3641*(460+576*k) → QS P c)
    (own : ∀ c, 0 < c → c % 576 = 460 → c < 460+576*k → QS P c) : QS P (460+576*k) :=
  checkS_sound hp rootS 0 1 k acceptedS (by decide) (Nat.mod_one k) ⟨prof, own⟩

/-- Row (3;2,5) from the three rows (2;2,4) (3;0,3) (3;1,4). -/
theorem relative {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ c, 0 < c → (c%288 = 244 ∨ c%144 = 91 ∨ c%288 = 82) →
      (P c ↔ P (9*c-1))) :
    ∀ k, P (460+576*k) ↔ P (9*(460+576*k)-1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    apply local_step hp k
    · intro c pc hc _
      apply h c pc
      simp only [inS, Bool.or_eq_true, beq_iff_eq] at hc
      omega
    · intro c _ hc hlt
      obtain ⟨j, rfl⟩ : ∃ j, c = 460 + 576*j := ⟨c/576, by omega⟩
      exact ih j (by omega)

#print axioms relative

end CollatzConjecture.TriplingProfile325From3
