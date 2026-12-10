import Mathlib
import Collatz.Community.Ledger.TriplingProfile214Core

/-! # Profile (2;3,5) from the four rows (2;2,4), (3;0,3), (3;1,4), (3;2,5)

Write `QS P c` for `P c ↔ P (9 c - 1)` (`TriplingProfile214.Q`). The (2;3,5) parents are `B = 568 + 576 k`; three shortcut
steps send `B` to `u = 71 + 72 k` and five send `9 B - 1` to `v = 4313 + 4374 k` (`target_iff`).

`relative`: for every `T`-invariant `P`, if `QS P c` holds at every positive `c` in the classes
`244 mod 288` (2;2,4), `91 mod 144` (3;0,3), `82 mod 288` (3;1,4), `460 mod 576` (3;2,5), then `QS P (568 + 576 k)` for every `k`. No other row is used.

`local_step` is the local form: `QS P B` at a target parent follows from `QS P c` at the listed parents
`c < 3641 B` and at the target parents `c < B`. So the target row is used only strictly below its own parent.

The certificate is a residue tree over `k` with 454 leaves (progressions `k = a + s t`). Each leaf carries two
words (packed in base 7, `TriplingProfile214.unpack`) in the letters D H O I G R of `TriplingTowerForkRoute` that
take `u` and `v` to one affine form in `t`, valid for all `t ≥ 0`; every gate is accepted by `gateS`. Credit: the relative cover
`235_from_224.303.314.325.tsv` (cover 7 of findings n-8fa8b0033b, a link of the two-row chain in n-493c7d15b5) and its exact
Python checker; the checker layout is that of `TriplingProfile214Seven`, and `follow`, `walk_label`, `unpack` are those of
`TriplingTowerForkRoute` / `TriplingProfile214Core`. -/

namespace CollatzConjecture.TriplingProfile235From4
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- The comparison at a parent (that of `TriplingProfile214`). -/
abbrev QS (P : ℕ → Prop) (c : ℕ) : Prop := TriplingProfile214.Q P c

/-- The local helper bound. -/
def KS : ℕ := 3641

theorem target_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    QS P (568+576*k) ↔ (P (71+72*k) ↔ P (4313+4374*k)) := by
  have e0 : Even (568+576*k) := ⟨284+288*k, by ring⟩
  have s0 : shortcutStep (568+576*k) = 284+288*k := by rw [shortcutStep, if_pos e0]; omega
  have e1 : Even (284+288*k) := ⟨142+144*k, by ring⟩
  have s1 : shortcutStep (284+288*k) = 142+144*k := by rw [shortcutStep, if_pos e1]; omega
  have e2 : Even (142+144*k) := ⟨71+72*k, by ring⟩
  have s2 : shortcutStep (142+144*k) = 71+72*k := by rw [shortcutStep, if_pos e2]; omega
  have o3 : ¬Even (5111+5184*k) := by rw [Nat.not_even_iff_odd]; exact ⟨2555+2592*k, by ring⟩
  have s3 : shortcutStep (5111+5184*k) = 7667+7776*k := by rw [shortcutStep, if_neg o3]; omega
  have o4 : ¬Even (7667+7776*k) := by rw [Nat.not_even_iff_odd]; exact ⟨3833+3888*k, by ring⟩
  have s4 : shortcutStep (7667+7776*k) = 11501+11664*k := by rw [shortcutStep, if_neg o4]; omega
  have o5 : ¬Even (11501+11664*k) := by rw [Nat.not_even_iff_odd]; exact ⟨5750+5832*k, by ring⟩
  have s5 : shortcutStep (11501+11664*k) = 17252+17496*k := by rw [shortcutStep, if_neg o5]; omega
  have e6 : Even (17252+17496*k) := ⟨8626+8748*k, by ring⟩
  have s6 : shortcutStep (17252+17496*k) = 8626+8748*k := by rw [shortcutStep, if_pos e6]; omega
  have e7 : Even (8626+8748*k) := ⟨4313+4374*k, by ring⟩
  have s7 : shortcutStep (8626+8748*k) = 4313+4374*k := by rw [shortcutStep, if_pos e7]; omega
  have hb : P (568+576*k) ↔ P (71+72*k) :=
    (s0 ▸ hp _).trans ((s1 ▸ hp _).trans (s2 ▸ hp _))
  have hv : P (9*(568+576*k)-1) ↔ P (4313+4374*k) := by
    rw [show 9*(568+576*k)-1 = 5111+5184*k by omega]
    exact (s3 ▸ hp _).trans ((s4 ▸ hp _).trans ((s5 ▸ hp _).trans ((s6 ▸ hp _).trans (s7 ▸ hp _))))
  show (P (568+576*k) ↔ P (9*(568+576*k)-1)) ↔ _
  rw [hb, hv]

/-- The parents of the allowed rows (2;2,4) (3;0,3) (3;1,4) (3;2,5). -/
def inS (n : ℕ) : Bool :=
  n%288 == 244 || n%144 == 91 || n%288 == 82 || n%576 == 460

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
  (decide (x.1 % 576 = 568) && decide (x.2 % 576 = 0) && decide (x.1 < pa) && decide (x.2 ≤ ps))

/-- What a leaf at the target parent `B` may use. -/
structure HypsS (P : ℕ → Prop) (B : ℕ) : Prop where
  prof : ∀ c, 0 < c → inS c = true → c < KS*B → QS P c
  own : ∀ c, 0 < c → c % 576 = 568 → c < B → QS P c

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
  · have hm : (a + s*t) % 576 = 568 := by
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
  match follow (gateS (568+576*a) (576*s)) (71+72*a, 72*s) (TriplingProfile214.unpack 1000 l),
        follow (gateS (568+576*a) (576*s)) (4313+4374*a, 4374*s) (TriplingProfile214.unpack 1000 r) with
  | some x, some y => decide (x = y)
  | _, _ => false

def checkS : SevenTree → ℕ → ℕ → Bool
  | .leaf l r, a, s => leafS a s l r
  | .two x y, a, s => checkS x a (2*s) && checkS y (a+s) (2*s)
  | .three x y z, a, s => checkS x a (3*s) && checkS y (a+s) (3*s) && checkS z (a+2*s) (3*s)

theorem leafS_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {a s l r k : ℕ}
    (h : leafS a s l r = true) (hk : k % s = a) (H : HypsS P (568+576*k)) : QS P (568+576*k) := by
  have ekt : k = a + s*(k/s) := by
    have := Nat.div_add_mod k s
    rw [hk] at this
    linarith
  generalize k / s = t at ekt
  subst ekt
  rw [target_iff hp]
  have Ht : HypsS P (568+576*a + 576*s*t) := by
    rw [show 568+576*a + 576*s*t = 568+576*(a+s*t) by ring]; exact H
  have gate : ∀ c : Form, 0 < value c t → value c t % 9 = 1 →
      gateS (568+576*a) (576*s) c = true → (P (value c t) ↔ P (9*value c t-1)) :=
    fun c pc _ ok => gateS_sound Ht c pc ok
  unfold leafS at h
  split at h
  · rename_i x y hx hy
    have ex : x = y := of_decide_eq_true h
    have lu := walk_label hp gate _ _ _ hx
    have lv := walk_label hp gate _ _ _ hy
    have vu : value (71+72*a, 72*s) t = 71+72*(a+s*t) := by simp only [value]; ring
    have vv : value (4313+4374*a, 4374*s) t = 4313+4374*(a+s*t) := by simp only [value]; ring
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
      HypsS P (568+576*k) → QS P (568+576*k)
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

def c11 : SevenTree :=
  (.three (.three (.leaf 0xa4afc97254580b17d4676e149425a5d9fe1b7da16f654 0x11568a9d05f01d3470af7c35c6f92d2a5efcf44bbae7e6f9e34701bdedc65521fd515d00ed7fcc29292976c7e1bf321eca1def31d81e7e12337bfa549325905dcaf7517086) (.leaf 0x74c0310c27 0x25fef749e17e9edd384545056924bbb5e0967640eadb9aae7147366e6edc1c4) (.leaf 0x74c031284a 0x35924079ed9c65709ef79837242a4d0776f88218a3e3540c71d5e985fc8a2822b15eb979)) (.three (.leaf 0x14afbde3742834c 0xe353ecdc118f42096208) (.leaf 0x90d90552165cfcf 0xd9fdbab7d9c78e105fbdd02e11565e0d2e5b1dadd5df8478e9c491011758b0d00bdaa87bea644b7271b94c319ea4f3c8ef49b21a0acf6eb7c3150) (.three (.leaf 0x1fec0bf2a6ff0136948e4344ac264fc81fbbd 0xbe9e3d02f9651ef291af866c773a5d358cad7c591a0c0f6473a8a284abcac8c63a4af29e9f071b6d91e) (.three (.leaf 0x247f7d885b4b45d09e3449820b62f567d427ba0059034469de 0x1ef428db07ad7d692b6a47593fadfcb8c4198805d1a80d50835d889bd0ef527e6e25facfc9f877eaed132d388bbe368b6cf4da85d5c0ff7aa1901) (.leaf 0x17c2b3429efc8fd0416 0x30a3101a9ba27744964064c6bca8f543) (.leaf 0xac3328794f11fbde360b595171224ed117 0x41200ac79c07137ff13a7f4ffff1dbbfb4f75c13c0b3cf78379f856ce0d2eabd6d962f311b37149d4acb18a1827b36ee9f580d)) (.leaf 0x2c5e6b2fae68f385badc0f12cbe443d918bdc4 0xa0bac6062a04dd84327a93243bf80624a9b2e2be42e4657490fefb3d2981c5a93f81a6c9713d6d0cf6dd504bfdbd162d346c9ac78377920d789582))) (.three (.three (.three (.leaf 0x67f8d6921dd92e21334b0a1e670eead4e608d23ffe91f1312cc15cfcec3a28c132dca 0x70a9a407e63928d2dd9dd73ab31ccfb207493e424061feb612212edb5493ed049a3b57c) (.leaf 0x14ac9a7f 0x23374c0de41bac64dc6aa5060f36a1c248a294ff77c5bfb9c6af329b9e) (.leaf 0xfd49770685 0x33c9c75359eac6469cb596ed88baf3c32c6d478969bd8632f54dcc2caa189064987a0080e79a3)) (.leaf 0x403b6b6017672149903cf7023c1a52d4babfb7a9fb07993f6 0xc82397c69be98ec714b0cadc2c64a9385c7cdfecd8255edb89b1c822e6675905c7fc8a94c1eb2c97660cf3425bedd0a5f9bd01d40a33abb2a701b38be1e15edeacbd61a6ae3a38c962bc70e0f82b4ec672259600f42b6bd5) (.three (.leaf 0x96778669a22e3ca386819a7513090846087749911f7e6afa5afc1 0xe8bd0d4887270eea22a4829f73e082683354729e09e6982105a273f142427fe23e07ca8cef43bf4e13450155116c206d93ae7a7f16e9cda7c3f6d76173b15558c8e9818f009d97e53a216f6a56c0939dbe1f241a58f2d9f738ae743b54020914d15a4a07e827735) (.two (.leaf 0x89ef576b1dda2479c866cf3c0b5d1598675a593cdb212c159d0db9c824c64b7b458798048d94804e1906d1b6f3d47b702 0x1bccf812f9e2bb66559d9233e45dab935f64db3d799ca34f46faa6a39bbc38fa913ebc17381220a27a895ed9f05fae308ab7d26719ddc3d54d12bfecf94deee81220355d5ede00babcc7656c7bed09562afc89c285477e445e9ca9ca5c1fa41f7d9d4fce1c3e13f2718f0b79332d179690d986a3833ba32e1) (.leaf 0x3f7521f1d9d283b9fb3289bb018d98181141cd66406124d8eda1145 0x158b982fe9c62a1acd1a8b4d5fed9ae608687d9cf2a51f960e5d4e857f2462b94de3059a33697cf01371364bbe4b1b13d79501ea3fc7ea58119d1cc7c89469553279e4d85a99e7597d5c43722256eada29b20aa2b72abe8063bc4eaa42e299fb1c260df9078c9d)) (.leaf 0x96778669a22e3ca386819a7513090846087749911f7e6afa5afc1 0x51f09a6ad6b491d52c4250fa7a8ec6f6ac3c2425a83bb6ddc809ff70c2e9c2129ffee57ea5d75fae37a3c067e2447743b17811ef67bc4bc324131b59bce075d306d4ec35c89a))) (.leaf 0xe1f0c6fd3a3d68f5f788da53d90a416 0x41312c8035bfa8bcabfa97) (.leaf 0x29846e19be2b5d44c1838deeb4b5e5178a8c7 0x1c850a95a0791ef1a26e6adc5c6fb76042f2a4c7da9347c2a95684c41184cbd00e640f2fa1919b8f90d3a0476493f2e040281d38c43ea1dcfe8d66709fbe2317534b6321423e65c07f1f9340fd192a4f)))

theorem ok11 : checkS c11 4 16 = true := by decide +kernel

/-- scaffold -/
def rootS : SevenTree := .leaf 0 0

theorem acceptedS : checkS rootS 0 1 = true := by sorry

/-! ## The relative theorem -/

/-- Local form: `QS P B` at a (2;3,5) parent `B = 568 + 576 k` from `QS P c` at the four-row parents
`c < 3641 B` and at the (2;3,5) parents `c < B`. -/
theorem local_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (prof : ∀ c, 0 < c → inS c = true → c < 3641*(568+576*k) → QS P c)
    (own : ∀ c, 0 < c → c % 576 = 568 → c < 568+576*k → QS P c) : QS P (568+576*k) :=
  checkS_sound hp rootS 0 1 k acceptedS (by decide) (Nat.mod_one k) ⟨prof, own⟩

/-- Row (2;3,5) from the four rows (2;2,4) (3;0,3) (3;1,4) (3;2,5). -/
theorem relative {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ c, 0 < c → (c%288 = 244 ∨ c%144 = 91 ∨ c%288 = 82 ∨ c%576 = 460) →
      (P c ↔ P (9*c-1))) :
    ∀ k, P (568+576*k) ↔ P (9*(568+576*k)-1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    apply local_step hp k
    · intro c pc hc _
      apply h c pc
      simp only [inS, Bool.or_eq_true, beq_iff_eq] at hc
      omega
    · intro c _ hc hlt
      obtain ⟨j, rfl⟩ : ∃ j, c = 568 + 576*j := ⟨c/576, by omega⟩
      exact ih j (by omega)

#print axioms relative

end CollatzConjecture.TriplingProfile235From4
