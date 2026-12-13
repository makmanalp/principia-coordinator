import Mathlib
import Collatz.Community.Ledger.TriplingProfile214Core

/-! # Profile (3;1,3) from five rows, without the (2;2,5) row

Write `QS P c` for `P c ↔ P (9 c - 1)` (`TriplingProfile214.Q`). The (3;1,3) parents are `B = 118 + 288 k`; one shortcut
step sends `B` to `u = 59 + 144 k` and four send `9 B - 1` to `v = 199 + 486 k` (`target_iff`).

`relative`: for every `T`-invariant `P`, if `QS P c` holds at every positive `c` in the classes
`244 mod 288` (2;2,4), `568 mod 576` (2;3,5), `91 mod 144` (3;0,3), `82 mod 288` (3;1,4), `460 mod 576` (3;2,5),
then `QS P (118 + 288 k)` for every `k`. No gate of the row (2;2,5) (`28 mod 288`) is used.

`local_step` is the local form: `QS P B` at a target parent follows from `QS P c` at the listed parents
`c < 3073 B` and at the target parents `c < B`. So the target row is used only strictly below its own parent.

The certificate is a residue tree over `k` with 378 leaves (progressions `k = a + s t`). Each leaf carries two
words (packed in base 7, `TriplingProfile214.unpack`) in the letters D H O I G R of `TriplingTowerForkRoute` that
take `u` and `v` to one affine form in `t`, valid for all `t ≥ 0`; every gate is accepted by `gateS`. Credit: cover
`c313_no225.tsv` (findings n-e400cafb48), the repair of `c313_low225.tsv` and its exact Python checker by the Fable
worker of @mali (findings n-2bbf8ad1c5, attachment n-f59b6f9ec9); the checker layout is that of
`TriplingProfile214Seven`, and `follow`, `walk_label`, `unpack` are those of `TriplingTowerForkRoute` /
`TriplingProfile214Core`. -/

namespace CollatzConjecture.TriplingProfile313No225
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- The comparison at a parent (that of `TriplingProfile214`). -/
abbrev QS (P : ℕ → Prop) (c : ℕ) : Prop := TriplingProfile214.Q P c

/-- The local helper bound. -/
def KS : ℕ := 3073

theorem target_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    QS P (118+288*k) ↔ (P (59+144*k) ↔ P (199+486*k)) := by
  have e0 : Even (118+288*k) := ⟨59+144*k, by ring⟩
  have s0 : shortcutStep (118+288*k) = 59+144*k := by rw [shortcutStep, if_pos e0]; omega
  have o1 : ¬Even (1061+2592*k) := by rw [Nat.not_even_iff_odd]; exact ⟨530+1296*k, by ring⟩
  have s1 : shortcutStep (1061+2592*k) = 1592+3888*k := by rw [shortcutStep, if_neg o1]; omega
  have e2 : Even (1592+3888*k) := ⟨796+1944*k, by ring⟩
  have s2 : shortcutStep (1592+3888*k) = 796+1944*k := by rw [shortcutStep, if_pos e2]; omega
  have e3 : Even (796+1944*k) := ⟨398+972*k, by ring⟩
  have s3 : shortcutStep (796+1944*k) = 398+972*k := by rw [shortcutStep, if_pos e3]; omega
  have e4 : Even (398+972*k) := ⟨199+486*k, by ring⟩
  have s4 : shortcutStep (398+972*k) = 199+486*k := by rw [shortcutStep, if_pos e4]; omega
  have hb : P (118+288*k) ↔ P (59+144*k) := s0 ▸ hp _
  have hv : P (9*(118+288*k)-1) ↔ P (199+486*k) := by
    rw [show 9*(118+288*k)-1 = 1061+2592*k by omega]
    exact (s1 ▸ hp _).trans ((s2 ▸ hp _).trans ((s3 ▸ hp _).trans (s4 ▸ hp _)))
  show (P (118+288*k) ↔ P (9*(118+288*k)-1)) ↔ _
  rw [hb, hv]

/-- The parents of the allowed rows (2;2,4) (2;3,5) (3;0,3) (3;1,4) (3;2,5). -/
def inS (n : ℕ) : Bool :=
  n%288 == 244 || n%576 == 568 || n%144 == 91 || n%288 == 82 || n%576 == 460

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
  (decide (x.1 % 288 = 118) && decide (x.2 % 288 = 0) && decide (x.1 < pa) && decide (x.2 ≤ ps))

/-- What a leaf at the target parent `B` may use. -/
structure HypsS (P : ℕ → Prop) (B : ℕ) : Prop where
  prof : ∀ c, 0 < c → inS c = true → c < KS*B → QS P c
  own : ∀ c, 0 < c → c % 288 = 118 → c < B → QS P c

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
  · have hm : (a + s*t) % 288 = 118 := by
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
  match follow (gateS (118+288*a) (288*s)) (59+144*a, 144*s) (TriplingProfile214.unpack 1000 l),
        follow (gateS (118+288*a) (288*s)) (199+486*a, 486*s) (TriplingProfile214.unpack 1000 r) with
  | some x, some y => decide (x = y)
  | _, _ => false

def checkS : SevenTree → ℕ → ℕ → Bool
  | .leaf l r, a, s => leafS a s l r
  | .two x y, a, s => checkS x a (2*s) && checkS y (a+s) (2*s)
  | .three x y z, a, s => checkS x a (3*s) && checkS y (a+s) (3*s) && checkS z (a+2*s) (3*s)

theorem leafS_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {a s l r k : ℕ}
    (h : leafS a s l r = true) (hk : k % s = a) (H : HypsS P (118+288*k)) : QS P (118+288*k) := by
  have ekt : k = a + s*(k/s) := by
    have := Nat.div_add_mod k s
    rw [hk] at this
    linarith
  generalize k / s = t at ekt
  subst ekt
  rw [target_iff hp]
  have Ht : HypsS P (118+288*a + 288*s*t) := by
    rw [show 118+288*a + 288*s*t = 118+288*(a+s*t) by ring]; exact H
  have gate : ∀ c : Form, 0 < value c t → value c t % 9 = 1 →
      gateS (118+288*a) (288*s) c = true → (P (value c t) ↔ P (9*value c t-1)) :=
    fun c pc _ ok => gateS_sound Ht c pc ok
  unfold leafS at h
  split at h
  · rename_i x y hx hy
    have ex : x = y := of_decide_eq_true h
    have lu := walk_label hp gate _ _ _ hx
    have lv := walk_label hp gate _ _ _ hy
    have vu : value (59+144*a, 144*s) t = 59+144*(a+s*t) := by simp only [value]; ring
    have vv : value (199+486*a, 486*s) t = 199+486*(a+s*t) := by simp only [value]; ring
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
      HypsS P (118+288*k) → QS P (118+288*k)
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

/-! ## The certificate: 378 leaves (data of `c313_no225.tsv`) -/

def c0 : SevenTree :=
  (.leaf 0x1e40cc09fd96b6 0x473491f2)

theorem ok0 : checkS c0 0 8 = true := by decide +kernel

def c1 : SevenTree :=
  (.two (.two (.two (.three (.leaf 0x10efb4c1b191dfecc86480d7fc01557578ca820f7f7ab2d364ff177df39ed7c16465a203d70500 0x9a42625d3b54ae04135c2ef6cca134b7e17b5939937957ca74a44cef98ca0cf0d8b613f156fd116f4a89d) (.leaf 0xb843d2ee0f1dd2dd8d22ad5cc26a340395a9306d332b05013e65c5f389e7a429ac9615fd832b2041e6c47b361 0x303d9211ef771466210306fbd8b8f2f9e88176951b030224e35e44) (.leaf 0x18c39dff0050783e0747c5fb20346d4498f0916df0e47bd927278a4e2c9892cc7b1c2af972387e066b9974795d7e645d4706717dd0eaa91a08f8 0x17749fc914939d9eadd99003854d8440d8f)) (.leaf 0x1ed884cc7246e9666f5b3303fc0afdb 0x5ea0da7449f25b)) (.leaf 0x14abdecd69dec7c6692f62286828adeda12e2a17b10aa6092550b8c3e0a60a0 0x45d22d62c73b6587a1c6bc53c2bca5ac012)) (.three (.three (.leaf 0x4f3637ec40099a4c3 0x2d3c5e2) (.three (.leaf 0x76227cefd086fb29dbd677d80193bda29 0x14affa6f9396d2d) (.three (.leaf 0x13e82a6ce88eaa044dd03198f2c9b5a1527b1b65753f9c01 0x2a1c13aa38dcf3bc10d549c3b8f691c4a263b25) (.three (.leaf 0x7651427275136ef210e2b3732f6d7f7ff6266ccd3f38bd5c3c 0x5a2e1913242619add2b58285de235) (.leaf 0x14b4b7f83b545a149fcc5 0x356f10573f3d83896b8557efbf) (.three (.leaf 0x2637f63494637bdfac337448b 0xcc412b653489ee4cf3e3432d) (.leaf 0x33689507814165d120f1e185e0939ab788 0x2716f9e8355b8926f71795c4ba) (.leaf 0x5ba7ad7413696450ad2501e 0x6f0105288b3b525266f347f46a271))) (.leaf 0x10e5f451911d8b829e38aea054 0xa296fad407ad70cc4938f4cf50e381507a6d57660159197fbeb3efac5577f9)) (.three (.three (.leaf 0x910480eac02fbe94c10c4f15a8e310fcf564f1347ac837c771976b56526c645e52a13b9416069016f592a2 0x202998476c441b23560068ee070149) (.leaf 0x156233c5cce41b706f016a7ee6f2a59cc560f85a2b7766619df795e36b03537ed147156ac0d85a2ac184852b 0x5ca725a7a9389a8f0d2ea315cda85a322eae3015) (.leaf 0x58fa06aa6b0d4de25690442b2cbf9144f083b2e99ce4a6ff0c4094ba2aac0e4a46d1c1be96c650d9f496ad7ca03fcd4e 0x351c7caa535f9b8b8108649a9e262d38b132da80b21defc59383af39d7b0fb5564563826df)) (.leaf 0x31f400976c9eb47a7d001596e76d9fe88a600d3774b000c19c04eecd9dc8627393d0303030cd80bb4e52036107741b935962b8b5216aa953 0x2518bbbd4ea3cc30a76e8d0148210338fb8dbe9f9c) (.leaf 0x1ff011b1004d1df47f47719d2f8df7b37d0cec328b20ddf3d97c09bed5d64 0x106e2f3c2da5fa8e0f68b4c1))) (.three (.three (.leaf 0xe599489d0b932f198af0 0xc3d3555560) (.leaf 0x12015b41b03e0eee21da76672dfa0a1d24e1f7fb97792193f00b457eacd764a0ce6078ef9f49c7c0a396b1a4c7c7e4286c2a036e6 0x94b92a6846646b09094c7dd035fbe82) (.leaf 0x74fd940e46ae16de945fdd8fcb1f22eec3e 0x2f850240bb564c)) (.three (.three (.leaf 0xad9fcc9ea6674e52b9b7e63f544ee3d3256ff85c7544626df1629c7d9eb7447b26e6f905baa5ecdadaab2c00cf43c70007a9c6a0e75c82507031cabfffbb59f48c102a7c649ba7830f7ff14a43b19acd1c655fb6982bf03679c 0x25153dc91fd39ce836c06045141b6d3878c32dcf4eab594eb160830c52c3dd264439509d9c7c9c1af2309298442a5a804f029801ef9c8800862cc600095d9ae97ab8fe81) (.leaf 0x2e5467f65a1923d8df3d99fd543724b7db2b47c6c915d421808b8f7d33ba7de95613afa5182ce9aa1da8d35312621b531ddc29e31176eaa8454feef338efb8cb9ebba3c9e70992921d5d6b24443050fa72e97de87a89b1871f 0x6ac8145c002ad603e3b22778868f8180d9313ca54ef319174f3e3ee3edba4b3837ca85874ff962bda194f04a462327bb902cae8838b8aaf03377ddaef86901b920eea9f9fead2015f8329) (.leaf 0x2d142b2636f070d8d7f14ed041bae53a9039317859f868ce1be1dce34eec2ad80d0f5bd1cc69c0fe03cef429f9730469e0ebe7 0x62e8af8b44d4debef6a7d68403dcf85a083b9ef)) (.leaf 0x28bc8270cb020997fa3698f94d18d48b808b7cb1359f89624f9702ff1acf49f29ee00c7be178aa4b07cf 0x21f334cf13649c8f299e26c7ae88819a6374155e6641053ae98ca73e57094372bf61) (.leaf 0x4bc284f9750aa1ae7faf88b1e7d060b6ba1 0xab02c6530827)) (.leaf 0x681eb4d1e88efe5c1421953c63b8d8cebc52084f97ce60ca90035257e709e75818ca71be358de26f64b307cc20a2 0x14affa6f9396d2d))) (.three (.leaf 0x49f65c34bbcf7d5c668f7ecb2bf7f6a327f815930f0941b2bd7938fc0f2295a585165cb56cd811fb347630096219747334e4 0xf0302f9ff3c96fb196e19f540810efcc150386a8d24130594) (.leaf 0xb63bf4a30 0x74b39934f0d09276f5) (.leaf 0x9126597d1bf2072d1839f48c89cd685e7be3dd8c3c6d8be21be9147dfec780420de5509e0c7bb521e6e4a0d35ced7ac2ab930980 0x70500462d61329260953b42a57b7b5c3a2c4eeb2162de7712b8)) (.three (.leaf 0x3a1dde7c2c1f9a954726e73c58386a4271c457a585ee227bbef22b0a4cdb1b2cd5c4a11da7070192802368670591c284af1f04ea74c0b99af68d40ac9948f3be481 0xdc487b8d59d4b13a8d2d97fb9a33a) (.three (.leaf 0xe75023826b29170e5f4092cdaf55e7783240f3cd5a73b5e86de6128683a1afc23bf9d19f1381bb20ed 0xa49c02a567011ac7c3b) (.leaf 0x51a7190a3477b53c70fdf3fe895b866a449b62762a161d841f1a2cd81535657720bcb44253c05b3 0x1b3a0cf35221e59bdb26d3650e538ab248f7969b048290c3f3569be45747ea42d5f857f50b8aa850812) (.leaf 0x35b75751a59c2d146a16eda3669f246b7fe39a7fa6b953d0dcbd7f14aedee99443cc15907e63c580a7cb7cadc03b2d047a7fa69224380c4d3b63a7d9ec8874c242d 0x179018093efa3381ab35d591884764e325bbdd61310a3a9)) (.three (.leaf 0xe4400c5d1b3a09189f2a681d6310a3e4d86752ddf1 0xa49c02a567011ac7c3b) (.three (.three (.leaf 0x6bed1c6fb471254411943acfd1c86819041f16a0ed051e7d239bfe42810ebc89db4d937046571fa5b70f5b559e2d89f4f892909279b9200342600bd2ab9cf8d158 0x7983c200260ee81039420d448fc80c4bd9a07d59c3173a6186a5144b5d1a5b97ff6cc8c34e341c843dfc809e7de4082ff5135b3f73f2eaea3682d7b5ff0af89e78) (.leaf 0x3a89d33c868fd2a1c7aa73b6a8d89794b3efee8e4a9aed 0x14b9d9176bf966abcfcd97160bc19ce5540074b694620c6cf27504fb6c2a66874d07735983248b) (.leaf 0x53d9a2b83840bfb8b5b9040f 0x6435b859d)) (.leaf 0x3a2a2d967ff27bf875a2956edcede8361ea46f1111b7f30e8fabd828f23c306d0cf37b0df02fd2a74899e4ede68edb689c4c78f9f7bec7b2c7b774daa85318b9940054904 0x331d9cb85fdb4d415e2d9705cfd7d88649f6d6a7621782fd75d0f4516137aaba192ba8b332a24ccf976af0b808e0cc6bec118) (.three (.leaf 0x16097bc508bb84413ee2de54f4558641ad139a12382bfa681471c453ffa127fde8e1a66e9e62290e7a243 0x17e100621e248292f59efcf613f99e21d3411c451074eeea409b9e8ea21b96e58856e0316164de1afca41e8) (.leaf 0x69a5b841ac3504e06b134 0x130f2c7ed7fbc912a0d7f90df97bdca62bdc69a8c) (.three (.leaf 0x1a02345831b2fc6e108c30a8ed835a2887085de52 0x1b6a221052fd25ea5a42b5c45548f7681d8f93b80f938148fe7298680185cef260) (.three (.leaf 0x4a4d5f65591653423c104d55242f9f 0x5417dabf9a7763c8dd9ea357ea6f6b882eff82f2309ebd36e1f2380eb7d88f518ededfbf027e0045dd0a5463bcccd1f756d0b2ba35acb0ccfea6b500971912cfcb2c020f808d29eba4ce69c3ae18dbce09e2ddfb98) (.leaf 0x62bc495b57edd7d0c5ced94ecf9d66330f712cc56b3e72aa9428af61ca3879abcfd374a64af9bba3530ec6978bf7ccb8fbc1876dff68f85b851e 0x2718f67d1646d7a698e6d56a3afb4557eb9670d12f07f7272d5eb8d60e4c4a318529b5ed43759a0f5297c5de3) (.leaf 0x388fbe7bb2bbc964e1d33ff13 0xa1e557136cf0543936c1871106aebb81e)) (.leaf 0x719b9b8191a23e04c316b3069026d1dc0b22e3b521a 0xd4d3b1d6a861d369eac2e05ecdeb07c848e35dae7f83a1a9c187d282c0495bac4220e5605ebd9c9a97)))) (.leaf 0x146e4b67d652868a889a362a42d722bf17ca7effffb87f83e789b34197f1365c7e88d6c3d5fee68bd9b72e0bd17323a8775c00743511a73c21b 0xd8b086a3dff88fdca7a2351337bcbdb941f9c317565137cfa7ebdf51485afc18ba79961fd26e57621e21f78602dc165f931fcd5025c4e548badc4320e6dd9cfd3adbba573cea45)))))

theorem ok1 : checkS c1 4 48 = true := by decide +kernel

def c2 : SevenTree :=
  (.three (.leaf 0x922f6cc963ff5ba99fe 0x118d7d41cfd9cde66) (.leaf 0x99d7a539c3521b0f88ed67a9f6 0xa49c02a567011ac7c3b) (.two (.leaf 0xbdc3905294425f7273b3a6ead84facf1cd9783de6f7b444c64c4d2c55b7d5324efa5 0x275b4afc7087c60f531d5c6b742a5d98a309d9a39055507d4c0a4adcfa) (.three (.leaf 0x4f87 0xf1c5d97371c) (.leaf 0xdf3a4985134c21332766a8e78212cf8f1923b30478fd 0x38361c3706f469191ecb1d48cb003abbe63bec99de56f1276edb923514c9a34bf238f948b12) (.three (.leaf 0x87ea0943cda9ebb0 0x6e4eb6ef023) (.two (.leaf 0x35c673a5acfc947887fbebe63015437b1b4254ca6fba 0x26968104875d8469a3e001d011b3e45139fc763a12a5bd05d11e15f57) (.two (.leaf 0x29174ecce467f64a574d1b1a848b0b7a3 0x210511379974b) (.three (.leaf 0x211c3bf7eca1bd5afa967b8b4db3 0x57fbe28e6f5794b4ac3a1180c7d00da6f73a7ec13a82a83bd94e52b9e8f20d) (.leaf 0xfdcf27b0a64629d378e7dbac51956763b731b9b1faddd4f24782b17276929c2f21ab1d7ff3a1d9450147f 0x410c0e53afbe71c924d8c25a30d6a5e61001fa30859675da7bb545b6a68cf1c7ca9981d742daf34e46936a620c2b34f2e6a6d61e) (.three (.leaf 0x60aea43a59935facb19fb7c5fcd6d3287f3beb989bc2e36c1697e2f903be31772abd21756f4e3f31d61f4e4b4b 0x2358d2edc2ff523ae077682610573f53b3f9a8bf1f630184107) (.leaf 0x3951fbc55b4c4b8802613c63fb2e4b2b5ea5dc3cae579d99ba6052938b15bcf70 0x27741ceb7212d2c21dfc6abbce7229) (.leaf 0x21f53f9fcc8650498dd34815956da85099253737d657a5c75c5867afe6f3ec0cac5e96fbb42376 0x4a33704f61df2526ea2c5a3cb0d6300499781b58fb38e8a66d2798fdc1933872e2fa5d8a35e8f4a7e101a0b67568fab07a15c436c89a70204247))))) (.leaf 0x3e9e073725a16e1 0x1b018ae8)))))

theorem ok2 : checkS c2 20 48 = true := by decide +kernel

def c3 : SevenTree :=
  (.three (.three (.three (.two (.leaf 0x9270aa8111138e0f720 0x4fc42208fb5e804badbf0d476f51083689) (.three (.leaf 0x8d076db3758d69dad7afb4fab7b23187486616474ab712b0a0ce 0x5f7592c6e4c9d643e3834270a96c0ed6bb181721b878517e9c3a4feab9d7819a6be28645686b45b8e8223fc67d61dd97232fb33779f03bcffd8fca43d67ef69d932dac8) (.leaf 0x10472b68e609304202fac4f85251ea26d64e8052c868fc405df2b860ca9282b74ce80c00e042c866c33 0x122a1e604c011d288580c8c8359286f99d8488) (.three (.three (.three (.leaf 0x20fa042fe55fe125a4f392f5a21ee29ba33b11a04c19078f918a78d1147cda211bb13cd 0x7f7ed740f9543f39195850366bf74ae87fc042f2d71ba5bd185b2d143e9e0) (.leaf 0x13e4b03ea6ece6693a25d8f0ab72b6ac016 0x1cb19f7617e58ea) (.leaf 0x722dbe1905f65612355042cfae587acf7f9a6984a49f4bd54f90bc8e4e5a60497490bdc65458720b801abbbaa0de9985b7a99553f64ed3d 0x46a7d7467522dc7d5ccdd86841ced75a8d0d152615b71dca5488e19307ee16)) (.leaf 0x1c7a34ac9d241e70b6ccd454d67ab308 0xa7e3c49fdba6efe255c0b9ae4947b6913d0a1a661) (.leaf 0xc1cf58359779933897115b6d3f630ba2fd990e46 0xd4d3a442d63d86342e02c69fb8f2ec2fc06267b4dd2e71f7d688c93622bdaffba8e28dd6ff4eec1611)) (.three (.leaf 0x118c024b206d06e47de9e7e17ab3fac8c6c4ae87411db97999a3916e896903e036408c93439025de406114f14003d69c81f508f3f69 0x75454ed00f2943284625bad223980a6a53994c6efc3580a3e713684f386651b6290aa44065975c1f98b1576f789a0887f9947455bc306524e2039eae4df43a4471761ff59c7a44fd9d34dc6d355baf6c8bd76b115f122aa5b4bdae741ee4) (.leaf 0x412e2873bf91c25d0747a3becc0f3f6 0x19b0e535e6ca484013f626357236e5a7a68938fc9c00775cf6b2292d958f881213a279080ea8) (.leaf 0xe2f69d72447756027e96b31889dcadebe51580bcf4b372856e3568ad575c8a3258b7b4689832ef18a68c34fcf04ad4625ee89077115bbf7ed46856858e443937e 0x9a42625d3752c0d7793d4c65cae21ba96468d99f7d8083adc527f5fb193000cc61a35f118e2138cd2cb88)) (.leaf 0x807711f470aa26841d21111545562436621ee04cb244e9bb830c8ac2 0xd31b07b443f941c731af9bce4e2b118828eae3ac1044bd49d7ccc7adcd7df5)))) (.leaf 0x1d0b76910cac0784 0x33043169f50f1f24e20) (.two (.two (.leaf 0xa4c7eb1aaa1f628006d6d8c17725638e2493e7f1f392 0x1a51b24db7) (.leaf 0x26bb3260b76819f962539e36353f091779c5e553245aad330dde03cfe14fa8a65 0x6c1ba174744b2)) (.leaf 0x30de9e78ad4b17ac0d23b7963a1749070573ff1ebf1b1da9ff98 0x1b1b5ed2b5cdacac))) (.two (.leaf 0x6ec35be9aa326fb2f38f904df60c33ba3817ce2b63c48c54849cb2e03 0x2129c62f7e8b2a4ca620aba6ff26) (.leaf 0x103ca89905126e700c82 0xda2623f93a2ad)) (.leaf 0x8854d5513bbcf702de42c2b3ed1d8dc681e9efa7875106080033044c 0x3ddaf66ec020d47e898e7f84bf1836cd584743d46eb2ba41ee68324e7007a5d2a70236e53bad1737e8)) (.leaf 0xb3440d512549ecdfad4a4b4cd276e78cb5d8ad906da359a 0xec5c0c1f993e2a2cd2f5fc56264499253a35f) (.leaf 0x6b897abf84d8aac0421b2ec79be793a16a1044eeab4965323663c5d288e 0xfa27ccb54102cc8841c4b3d6445e529ff0d6c86bc513dca53049))

theorem ok3 : checkS c3 36 48 = true := by decide +kernel

def c4 : SevenTree :=
  (.two (.leaf 0x17333c46c16439aa2881a0f5b70f38fa1c8a817559c51e445f9e9d5702d418 0x5c219e6c42977c581dffb435b5c4a02) (.two (.leaf 0x40cc3b9cfea8bab5be4a 0x127164d2423a2ba7db3dd517) (.three (.leaf 0x1ce77dd7a8121cafb399649b89570d7b6f706e275054850554ba3d3098e92ae 0x3087f72460a95089d0a850f2babecfd3df6f425c6877ef83f1b3a38639a92cb279a79af46596b3e0bedcbff) (.leaf 0x370d3525238805d90fb9eb115f2173a1e583ece2e7c5a09a4dc966e3ce03b14cc0ce 0x28caa8a9a8681a8f2d1ea83bb789b16cfbbf2086f5b3bdda26bf715ef88d8fa8fd7fcae6) (.three (.leaf 0x3d9908d6834c2b7 0x1bb20ab879a7ce5b7) (.leaf 0x922f6cc963ff5ba99fe 0x118d7d41cfd9cde66) (.leaf 0x1d25f4a45f1af9b88f30474d 0xf3d875490d583a1460)))))

theorem ok4 : checkS c4 12 16 = true := by decide +kernel

def c5 : SevenTree :=
  (.two (.two (.three (.three (.leaf 0x922f6cc963ff5ba99fe 0x118d7d41cfd9cde66) (.leaf 0x20eec593325 0xb86d4c1497) (.leaf 0x10e5fc5011512a7f9286ef65d4 0x47fc2e54b4db4660ff7f5c716bb4)) (.two (.three (.three (.leaf 0x12da61d9885a600dea09675b6707b67e1 0xc7166f7cf415d22) (.leaf 0x583cb0ef9a60e6145703552ad37ae64 0xb83ac95a63) (.leaf 0xf967c1823a5e5dec 0xb6474bae8c4f55da855eab4b77216b880)) (.two (.leaf 0x3728967a9438ee23ad67f2a5f88f002eb6c58c74fc540a7e09bd11c7fbd886fa64143e2c6b2e7f900 0xb83ac95a63) (.leaf 0x257d678f18c7e19676deb32 0x9c6dbb752445)) (.leaf 0xbf9516e3c5fbd45ebbd73f615aa2488a6e6568d5dd936c3d 0x2c718d97c3dd66499eba39ad5be9a73f9a2bdfd4dbc138827d7d7e13)) (.three (.three (.leaf 0x12020362cd2c51fef8fe907c167fb62757cdac9a 0x2a7f0b8d3fb8f528bb32ba9381c1b68d3881902451a9b212247a7cd3e3814a1cfc2e933) (.leaf 0x2ebc1a4a78486 0x387faf9f824fb9957e628f7f730bbbe78) (.leaf 0x64da93b2c018 0xb86d4c1497)) (.three (.two (.leaf 0x2c6a33cf4143b91b6c37a014960c28179b22f5a120277ae9cb556fffe9b23d8ebeadc3e9807f60d481bbc32d8d626908ff4e2eac537b3909a 0x6312b89acebe4823280c9a04fc98ec1f9622a71ecb0a20581fbf7648a5d29dc72e7fdb52f4016d) (.leaf 0xf967c1823a5e5dec 0x4fbf311c5c4689674c649f2c19f9cdff7b)) (.leaf 0x3c23c67112fcade89561823cd8c3c62c 0xe57b4d150fcae166) (.leaf 0x7d697c13e00937ff936bed1eb6 0xc7166f7cf415d22)) (.leaf 0x11200120cbb747dfb2de98d7ed04833740027b34c25de00d033f3ab26ea6df3c99 0x1d5c415b3b62309b6))) (.three (.three (.leaf 0x33b24c773099f5fe47cf2c4b1a1cf3d05a 0xb2c0971d8b6f902c4b602bfd6589ea1b4e88b50029e) (.leaf 0x8f007dc22d89ee0e2035e4798f3a85e073faba540f4475 0x15840f84b83e07abb8b6f) (.leaf 0x136a939bcd82ec3c 0xbc084e3d)) (.two (.two (.leaf 0xfff2075a050019166d51cf1c9d8 0x1a518e64db) (.leaf 0x8f7263b101f57a3ed7bce18989597b52b18a3e8440cae5be37418cd73b3c5baa1a 0xb82d537f6e1e6628190afb2fac841c37e)) (.leaf 0x3a89be63d8047e361910abcb8d946fcb0b7527a2530b7b 0xe8165e27f99ddb9515a9617382cc)) (.leaf 0x41d44c4a0e82e71cada27304d20e0b79deb7af7366b7e7cad35d3e 0xb3f306fe112474162f7))) (.leaf 0x5ca670e1583770d 0x473491f2)) (.three (.two (.two (.leaf 0x33af3fb2323 0x77dcb) (.three (.three (.leaf 0xf967c1823a5e5dec 0x6ad92a80bfbece68c1c42f0d9c17d747d13c) (.leaf 0x77b644de8fd11fcbf55765820d5 0x588503118e0d6f1095e20c6dbf869bc003473c6159fe8f28e56d2f73bfc683d5) (.three (.leaf 0xf3dba9646b071c11e2 0x3f5ef255ccea8476) (.three (.leaf 0x778cbe60a4e4d7deb48060ea435f0f2cb6199fb1dda5eef184 0x314a23e3f378d8b8e4f806728deb4255e05c4b476cef6e234c2c01f9d4edda7fbd1d878b) (.three (.three (.leaf 0x1f8051044cd698be08de96e81776c3e3c6952a6411a294c4273a49eb1297442661d884e07ad75674f8bb5143c148121ecba74fe16d3f3b0 0x2f574a6181b61068d90d2f4422c3c038018e8de12f64c439aeba17abb5f8) (.leaf 0x96a5fb59444d1827a93a72899889bceda632f22f50ea0 0x32e91c3ee9c39d51b85dd784146b3bd6b0983566d6b8b3bbc44b8cce17ab25dee) (.leaf 0x161babdee5b5264678647ba4a018b904e62452daf27295ba00b4129 0xfdd11dd0cb0abb901822e5f0a15)) (.leaf 0x5a2c46becffebfd311d8456bb59ac 0xa49c02a567011ac7c3b) (.leaf 0x99d7a68de77e304757ac63ea6e 0x3678a575bf186c5d7bfd8a3c31d1bc837d3181ddf71302fe8ffe805782)) (.two (.leaf 0x29f4230a59e0b75ff242eeefa24bd4d59224e486ebec6b36c1360d35d18c8c748df04c515 0xf8060eafdd5353bee9c860fa9b763555875d27a1edf43b801f1d92ab9a62c36d1c27b1461676e9ee1a2d57603ef545741e74) (.leaf 0x4d5bf5782a04c410fa6c38fa09a15a017114 0x61c10a0eb825c46b643eda828f67eeeb7ffc662e593cec886138a7768ac9618f44514c))) (.leaf 0x24231789b34d1628c4 0x242f36c859))) (.three (.leaf 0x6fe364fa52a 0x1198576b42d0cb1cdb27f3189de728ecb) (.two (.two (.leaf 0x67f99c7bceef59d7a9ddc7232286bd7cf7ef3407a56b81f8a8241a1844670d905f0b91a2a38094dd87090ddffb5342 0x37cd427333763c25b12918e3660e9a9c0b04e2fc873ef64fa603db604f890126f3aecc93aba) (.leaf 0xb43c2218bd942e63cc 0xc5ffeeb7f240d1e)) (.leaf 0x18cbd0e1433de123f2941fbafd09ebe804f7a8f27329c4ea89f001 0xa481a8a7553a69014bab9ead803c94fae0b70bf3de781e47a4d6c1dafb7eb80c864b02962a31ba0632633072637bea446e94f4cbbe44a31e3cf1bd6c2df94e175af3)) (.leaf 0x47efe15540e499d2322534a73928 0x2bdaf3a03a3d91e0)) (.three (.three (.three (.leaf 0x41a50d95fcd771fe9f70be82220ab 0x44062e1bfe790a0b74a50aa5355b48183b334f6661349b33b840b83db5c56a2) (.leaf 0x11c2f002061f23a58353a8b9ba157e0c4cb3772b71b112000fc5a64ca 0xa0114bec6556e0580dc44f2122b0fc96f858781bd8708cf27ed25124ad67c2f21a96db25c74491246ac4786fcff23ae4bb2bcdfc50) (.leaf 0x346135d354724091ef72af7f938afe63e7ba1282419dabebb0626f63395aaab0060db6fef4 0x4ca8)) (.leaf 0x4fb88ad902392dda6 0xd8469c71f805485b11a94706) (.three (.two (.leaf 0x7c906ec215dcd644ca977aa088e8ac8dea8246119d50efa965193327e74f626c700772c75d7edfb4a71 0xc226719b408005a53091bf75856cd4a7b54596bdbe283de3840ac151a2647eb35398d4de72153a1684d34b6b) (.leaf 0x53018850cb8f38e32 0x71c8412056fcacb09979)) (.leaf 0x4a810301db01b8ca1ab7 0x473491f2) (.leaf 0x13690de35a8362 0x3fc3b8da1))) (.leaf 0x64da93b2c018 0x111a09c467cf5049317a453cd16) (.three (.three (.leaf 0x82a06e730963152aaf9764c2 0x473491f2) (.leaf 0x51b44f762d21c1589d85c55f6a91bf1f54dd9abf6384 0x13be01532cd85de38b4dc50fc145b95853da4ec1d690513e7f8957cd3aaacc03d9113c7e0b951ba505e77d0a5090f4e57b31f3f) (.leaf 0x4faebc10049586c94 0x2758b5623c003d240cd2fdde94)) (.leaf 0xbb4abcd97bf7036d23eb976dbee996537785afe71e145a2cdd68968e7dfd3b088e17e5b9057ba87d737d8a2170a1033596708de83cb887b997186f24684e3a54f459abcce8d 0x1fe514a2896bd311a5f4d6152e1ee708da976a9eaa3c8c7b947e40e10238a59981a97) (.leaf 0x1611e6544223d91e40cd8ade212054f38ce022e238bb335433e792a 0x25a88573d0aabe9fc76a8b2600c23ee274fca4d2519c90f81f7ee408b2a6ae418392962ead2d3f9c4fb531843ed027754db55cd05))))) (.three (.leaf 0x34dc92bf2a7a1709d64471e91f7a3d4d 0x11c95a9a1690925b38cf86859f1f36ba1d631d0edd6c0493344b24d8e) (.leaf 0x344d95ba49bc081025dca238ff007bfbd193282962e757f2a46 0x14389fa608f7c90e0b54f4a66e) (.leaf 0x29292c4db2ed2d948555ab3440ca9e388b5dbb6 0x32be6d2bbb1e730c0c8))) (.three (.three (.leaf 0x2c5b24f7566da 0x568ee33277264eda) (.leaf 0x3f16a114 0x1b018ae8) (.three (.leaf 0x10a89e8f8a9900b593 0x146ffee853cc0a839f700) (.leaf 0x1fd91592c91210a4b9261923f6b79b520576087ef9e346718c04c302e3c8a8bb8a4437f42d2c4 0x22e092fe9d1059a996ba034826bd065bae905c040cfcfa443a54bb2a2588d30f99491cfb32198d638d40b33b4e15e93089bd4604f1dad197672917491a181) (.leaf 0xbfc39b31bfbeae39 0x98719ade2f8cca1))) (.leaf 0x12f60f55de5abf9183a 0x58c4bcc36906ed4cb) (.leaf 0x2e3838ad75d6f258a3082b3fe 0x339c4886e6d)) (.leaf 0x40a2d698294ff3c5319f83d8130a10104ef5e9 0x160bb96406250661da7fffb948a2163e1f0260c4d05d12a2e04a825faa5bfe)))

theorem ok5 : checkS c5 2 4 = true := by decide +kernel

def c6 : SevenTree :=
  (.three (.three (.three (.leaf 0x1902581e5505bbf940c3346bc033dafc0695 0x2ac543f3330fa10828c57345e5b4a1df2eda14e) (.leaf 0x1695bb46a9e22f8b89e782 0x576b32552cb9ca176248780a) (.leaf 0x12979512a454667810cdc50d3bbe16562526ab719828034667a12839be83a3b4f6f8ffb6 0x1b52430b7a3c571f1b5e10e6c)) (.leaf 0x2c82ffd61bf2bb565d7584f2dfa094ba892e4ccec91a6dbea0c4ba076f 0x1ea8b926c0b6f5d7b1f292983baa454b9203dc91b9109f77c5fe79) (.leaf 0x8720dbe47f6063 0x5099c88d16b)) (.two (.two (.two (.three (.three (.leaf 0x1d8a3693de5f275ab5ddf0bc3ac7d5dda1bf3611f968dcda828800a3c976e2a4 0x53c761ae2c4ef7e71c7217ca) (.leaf 0x9e0e9e2273aa 0x1877815bcb3e45) (.two (.leaf 0x5bb1f5145d84480 0xe4400c5c36272ce128a9f7fb0ffca05fa0be1de2b5) (.leaf 0x6965b01cc86d528d2da511db1950e487172855a95e265adf928b6d0212ff8851b11ecc02ada7355077e67f 0x26b738465cc4cafc4c8b216e48e8bc808478cf21c7ca638c1a6438c5cb91d746ad74ff08f3))) (.three (.leaf 0x6c299b6e17ff1841f110b1cae219ccd533b8759fbbfae39f29841bf2d9ad408e938ae4270cb68690ed63 0x3c58c58464b79fb7a990a945f21a44360144351eba7010893326586fa85cb655678ba4859f680fd5c0f196f3b791024f13) (.leaf 0x4f10b56285 0x2b3f1e5e1bd2126404908d28784d255dd) (.three (.leaf 0x4e318b74d2644ff27f1d8aa342 0x2ebb2841a16ea5bc2f2250d28ecb11e4d4c3d80300900a7ec41bb4dd9608497a722b9bd9a75ffd10b6cd0048b30f0a6a1ea354d1fd39a0ad44fa887abd64925) (.three (.leaf 0xd6f2bda10ed62dc70edc1892c10ef111b9db71dfaefa57d7328908e556a09a7376608dc6141ffa020aca8772d4ea34 0x1a4af91b2f74ef222537891952bd9e084490eaa635f142ecfea12729aceb8701aec3b3550b7d726be0dda82) (.leaf 0x2cb98191850b6f21af4e6e32133febe7da8b301cddc184f68b580c6afdb9a83e0b162866c6b513 0x190db5fbe4a6bc3b9663e7acf03e447158aecd98dc7c5da4cb4) (.three (.leaf 0x1f4fa35d9a7af81b9ac5d6627026ea7c1d96b7d94338372f8d637915a695eea23a5a3a851d4d8e12c96404269d749ebb257eda552b69ccbf3b072e351274cd7bfb3a8a820c3b3c40598c0a 0x384200c3c3923eb2e19c345aa68185764b55dcb413ec301fedafd6a4f85ea9f3f99d) (.three (.leaf 0x189a4a0b8fe2d7f8d2533a4777fe31f4db 0x18cccb8f108644b993d764036a228a96b4aa1de35bc94f768db) (.leaf 0xaf05e82a47ad93f96f5a4b11ea 0x119616702165997634e83e04cb30b482fc27816553201) (.leaf 0x75062799ccff6d4db17cde05b86b20f80b148860d239a30b51e3a4a19d8d152f4d8cb9ba24b03fc604e437ba44df385c251d9df892dc97590b17ffa3d400464420523ad44e718456f008453a012a4a212e7 0x4d92677cd7228197f9a79e003c927eab510ac02ef9987ceb01296d2e35cc8520f844bdcdd42f5d125f5fcb1c3f573689292d3e614984c7df56bce10e07eb6334a8c38c3b7502e90b964e501bfbb491d4f)) (.leaf 0x307b183279ba 0x34d71e7776315856778a5de5a450525bc8e4b4154b8f1ad0030bfb03fb7a))) (.leaf 0x10adc420f5 0x2df9ae2c56cfd19c8a86eb0935e8b4c1dc0e3960b407d9061e6))) (.leaf 0x6e43135f1e11fb78999651ce7235cc5580bcece905934fda0c3b7 0x10dc79d98baf88a430794ebd512c62abc5122126d1388775d41c7531696b06cf08)) (.leaf 0xad02e98f19225dab3515da9cac35161850 0x4eba528459cc4f364bae)) (.leaf 0x19ff268b67608e08 0xa9de2dabc2feb0203dbcd09561faa79adbfb)) (.two (.leaf 0x24782d850b8db52c6ac7278194b49ad8be14416647ca5e97f6 0x5d00d772b37b8484d1842759010a1d82cfd7ac) (.leaf 0x818ab32d362bb7639ed3c7380dabbf5ddba30810e865485a15af 0x7dcd7139f362bc623e3ac76487527ac4ec1703e30641fc73089600c0b))) (.leaf 0xaad149a772020f7561ce9290d808b0a20f6ab6f41123fddc8cd7ff4a4f093db5b07db7aaced9987b9ea42a158be1e289013 0x1c8295a1a06a2fd1477644f42b6ca127f9a))

theorem ok6 : checkS c6 1 8 = true := by decide +kernel

def c7 : SevenTree :=
  (.leaf 0x146d341a23514d0dd36b7aae981e132ba47939255ac935 0xc7abf1c5b8b425904f6fc51)

theorem ok7 : checkS c7 5 16 = true := by decide +kernel

def c8 : SevenTree :=
  (.two (.two (.leaf 0x663a5bab3a465327cb381f90c6c695756f9b3a5553d0b932dd836098b9bfea7f825054b58745b 0x23cc22cc98fcffd616669c84e7141320e29994da1452ed0544c2aab399) (.two (.leaf 0x60312f8 0x821ba0) (.leaf 0x1611c84f9cbc942613b8c04148a20ebf3675c8ba082f115c4db1651 0x706899280544e001b50))) (.two (.leaf 0xdb9da9 0x128cdb) (.two (.leaf 0x967bcf6e8f2de48685d56a1fbb45925bd30e8eafc8d0eb09b3808 0x562a035d50e5adec328b88052e00a54375f3a269938634157aba0809618b8f49ab12b64e55d287aa14b9209926457f106) (.leaf 0xaa514453b6b0e37e2d48bb55bd7dfa07b1a23c7e0f520c28255b172c2521034c4b4c3750fe4aa68218098f2904cfcaea091f7ef9a2579d28045cf00b0de528d95acda0bdd1e12a80eef 0x2cb5b82a512d8cd0ebcbc799a7685427c7f6d619ee174dabc08e1))))

theorem ok8 : checkS c8 13 48 = true := by decide +kernel

def c9 : SevenTree :=
  (.leaf 0x4bb8ded6fe 0x6c135f612b769)

theorem ok9 : checkS c9 29 48 = true := by decide +kernel

def c10 : SevenTree :=
  (.three (.three (.three (.leaf 0x453fee6f74abc555301cd01cd95235bb7448 0xe690d7dd8bcd374052e0fc8dd38dcbbf4e91) (.three (.leaf 0x7644156455a105a7e83c6418b098e5eb2e1742fe78ca820ceb4b82cac3 0x367faf42b095227b88bfc1ec1c533c0585e8f3d406cad2b21e49accf08d374dbe567ab3a3496a7a05790) (.leaf 0x1430b079ece1896ca1130c86 0xa6a24923946dfb6283ca55e6a85c192513a6746918c96870acce360afcb9d92af7a) (.leaf 0x97a6f22a2270b804acacba1ed8676657d6bae2038952308991d5447f883d81048c4e7fd1daa63cda8c2454778c064 0x3d6c69723e2a6fd2ade399ed576181b)) (.leaf 0x53cab37e81a17c9f410cc1dc 0x1d2ae8a1d6ad9ae486192ad5)) (.leaf 0x9b736bc84c1d5aaff1864f125b6ad986b0e5e2a03740081263b935f 0x56e92b94fa23d09615cdbaea) (.three (.leaf 0x3896fdcdb3ccc08a0776d50595f628cd3156d4de5496b49cb17 0x1a60b23fc216e715b537b5e72f663cb9dfd20199cf6ffef2d77f1b5b53f10752bb9c646ff66df8d4e) (.leaf 0x123e75a7c0c1c786aed81c0df6e8aefeb046c73dedb4e08746ba6dd14e5f7d5386e085146ed8c50580d110452d8d0c1b120d37820cc0918ae8365460 0x9849f37015d705a) (.leaf 0x2002bf54953b65273d0e5bd1c0b3f663139430c9d31fbaeb8c8cb8fda564d76091e72806b41b1 0x7d72b40ba91a04cb2a85fce8690c946e7fff74e20469cad153e8ed5a840846ffc09cd823632c729887548ada87a44aa964df14144))) (.three (.leaf 0x41e888b175a9142507bcaa790714637ad57ceab6542597 0xc68270743006597e7eb1dcff035ac372a599a47b640d8a985f01dfb3d095c) (.two (.leaf 0x1c28539bef7eadb2424d58144e5029bd92d 0x545ade2eac) (.leaf 0x583c567c842fe477377c91f9a1fa5f9 0x1eb363d5d2e0a4ca54bc23d698b656f)) (.leaf 0x9e5a0d590fb8e6ed442a3abd870a2c721db947b02b0800e44b03527a9e44 0x22718e4cdb6599ed25525)) (.three (.leaf 0x4110efba4c4421d568ef13dfebb3696f 0x6ed09786b80) (.leaf 0x13b0d8cfee73900105d38adc1ea6385fb136b7d268d52e6 0x59482b5a592cf1f12c) (.three (.leaf 0x65bf06546e82e779cc4bafb04784faad02389bd84a1362b4b26453 0x20f3fd5aaa81e4694d7ae69892d33b21975e) (.three (.leaf 0x271d72b1fe4d7da7e3f96265c5ffdbb3 0x1c6b4126bd8f108) (.three (.leaf 0x4d94dfcf47406f59cb4d832a0d1299cf5374a5b61e70af276419b73d1172f4d276c94fa2 0x1f15cf3475b38261df914a6f07f407b07ae3d6a8cce3bb6872715810a17e21be) (.leaf 0x92709a675df2374486a16f5b03f01ceb9b7fe575d3f5389be2a0e303df23a41eb1781c9864dc126ee62f9b3384141f5f89e1e 0xfc06d278b8bbd0b3732c07447becd356bde138cdfa87bb047261) (.three (.leaf 0xf448a8345336845dbe117cc94f00aa52ff2 0x2fd1328077a3ad593a) (.leaf 0x153aab129c6a10ada52257f774ec6f87df85864c2acfc99ce4a18f708ebe879b3652e199f935657b14ba0db6b20044d 0x87b279c6cd78e9e52d1d5e7e994abb1695ab3a895da2389) (.three (.leaf 0x16f35a8b01be76e6b83e073e8b87027a4d584ae78d0e1705c38af6c0fff84b90aad6d0b5b6a620be0aa993a7ef0e 0x8294cd0b00bc1f91e045a808caedf119e42a7c5d136d6307dd3a8d78d2e43e226c2e0b8c7edd54c5202b71d9091bdbe267fe94e65b93d31604563b) (.leaf 0x2ac3360d4878db764e081a0f4f78b6dbaf99edf48e56e5abc5edf5a4492183709a8d729 0x16a87b9f7623e66a42f0363ed78bd966c5124c257a20251deccce887326147449cb9762ac544c3) (.leaf 0x94c3aa2880a5cc6dec498eec37a7213af6d97cdd9a16da07dfc451dcf9c043bbbdfcc776f 0x25264d3e9b33e5cf83235d4ef8448712437561fea0)))) (.leaf 0x6af00df4a1b255ce203 0x8efcff7fab547f98dae806a3cd3c7316d60b97ca07736a)) (.three (.leaf 0x3b4467e4efdad5368 0xec948) (.three (.leaf 0xa07a1e03247f4ee4081d85b6c634e1b7c291f9459f2d536d7b29c5de71063f6606a1941dad086ad5c76747a4e4d2fd4bf7d5 0x685493c44b21a84dd2f5a95116539ab179c1bb6994ab03575b067cf6045592f4bb4f6e9f26403f7533455e3087b98872cfcae0438b4725b8b80291cf68aacc1c38615cd) (.three (.two (.two (.leaf 0x60312f8 0x821ba0) (.leaf 0x67adc3fbd4c09f70da089dd0e0f95e67900f56 0xbea0515a86d80ebaa2a602bf1634cf4b22be4318b13472361118f7b04ec7d926d1e37d991a4fb41f290a3571ec)) (.leaf 0x67adc3fbd4c09f70da089dd0e0f95e67900f56 0x1897b17fed797d1790511bbeccf11bcb14533f9711ccbdcf94cea695a32a7351302026fbf8f9)) (.leaf 0x21ee08e9f4cfac6aa5c07997456a7691617af21dba44bfb6da7c568ebe2bd1bac0806f007b5147f71b17c7f83f6cbce806dda5bf8f9c1584b2d78c676da55c86a80e45c5bfc8a1dbb573fdaa51d37f4a463a93cde1eaf27912802d8ee6bd182d29d2344329bf1609b80dcf54e215b17c3708c0440d1f3279d3eacebb9b8d37bdc2fb6ca4e57b5 0x2279835f497914c15cdb819a5f0e9e1cf107b586adb419846de72077706c8c06706a03030f3624778e459883a9c) (.leaf 0x1337b9e30893a46957a748e8b6a34c16379a5380d418d34e3f2c4e644fec7a11ba5b66dfc7166167b84a2bcc98aff3924f33cd7cf6d2955f5d15a418 0x8b56c35ecb78da938d68cdeb210afa775ac2a6f4eaae0258a2591ccb26fce6e90e98bb9156304525e)) (.three (.leaf 0xb680dfe776776e2f77537677da94d9c4e595162811c508777cf4a6cd996f1655387fad44f32e523c2f1245b003dba792cc95abe35bda2abaf654af77cf0fbe9e8ece6710d892c26ba7759c554e97801434ab0f6065305ce6f3c718d62729f3a285 0xc27a61e7850a4c2be9b106b9d4da3fdc5fb9c054f78d15cb9a36f203ef6852b64db52c9fb627225d215eaf1891b1fa1ae029f5f1b7) (.three (.leaf 0x85e354e650377ab30d068c806d47400f40f38c79779062f3ba2070d321eb515e2d1c9cc9171bd76b2f0ec01b80f80ba683cfb7b933d425db2d0548929d64bc7854a2a6d93d6f628207c62f8442e810f632772e0ec9ab1080ef033031f05d919bf0 0x4e6b704761c83ab7d45c21490c9b6e3bd4ce128c2b411d846e57ba98ac9a760c112ffd767bbf) (.leaf 0x33a07d404cdfe83a60a3959cfe9eccebfbfb8a01a996213c5dc1ac6430c38a9d9ebbbe8c016ff9ddfa7862fef8c92e8245f5e73d40e91e806ad1f8d88ea7d40b05fb1baa70b362556e83317d04b2e6404d82e2ed8432b727faf120305e7c80395d007bd69eb36c9e3a4775de08049cce6de4af8052c8e04879830380b88b55 0x12295f28307c4944fb97bf451d5031fb821ca17e347c3e7e47b27e4e883e0da4e3) (.leaf 0xfa28d2792d4c33c3240820fb9377f3861f1bb1bed99f84258f2feccf476d4dbecfb199a3b55c40b19c07fcbf327dfcd48bc3cbf7b47fc7627971e3187185de38e6a39d8a8627d13e122c2c78b281896c939afcf9e2e691073cebc7bf6c21f8c6a7a0b4934327469a634061f63dae42983f648fda89f60954b652218325f4e51d14c6d633d5d3a6ea5d107c10320f0eba8b3c71eec6ee3d39c735c8d3023c35 0x1529b602f52c5fa495fef840eeb6d8d1efe46c418ca3e901c2821df2e4f7630ea35a50be014304f8300f41f)) (.leaf 0x306b048a64154e90ccfe 0xec95d))) (.three (.two (.leaf 0xb5abe0515cb62e01f6dfa55e510eade3a7cffdf0a302de99a6e3d6897736243724a6c3f9dbadc13c6e4f86d 0x42caf4b0d1643ce801606a2280499ca8bec0071b48bb9dd5b5dd16d1283ef3665e34acf7f81c0d4ccf2642) (.leaf 0x13ac8a873036a32d4561e3058e1a4a05b7f4d60e813040b875e7613a0014739f6888a747cdd86de 0x17371)) (.leaf 0x1b1b7f83ffc8fd4a 0x90dd4792) (.leaf 0x1dd77ae8793f21d61d070450b47dc561a30865e8fa61d23f557da46c0726010fee19 0x196a02a9252c5bd08d6e1e7e87fa0edede47cca5f5bbb7510221d4821db7fe1ac8b63d7fce7489aaa3a81f05dc0a3f68e9bc3066ef))))))

theorem ok10 : checkS c10 45 96 = true := by decide +kernel

def c11 : SevenTree :=
  (.three (.two (.leaf 0x27ab0bced2315113f781fc897551fc834bd260026c742ebb0199d6fcbc6b5db8e6f10d9bd8b45d458351236b21c7edf03333eebb5 0xe69bdac8f615dab3ec59e2b27e54cdc105642447bd4687840421410a2300ccd8c23c0df) (.leaf 0x2b3a15b6d73551129f3a7ddf56a7641b94923f416721ed9444845e2a762d0fd 0x1e005cde4202d6c9dbeadb7e0994e9ccd2a5046fcc)) (.leaf 0x4110efba4c4421d568ef13dfebb3696f 0x6ed09786b80) (.three (.three (.two (.two (.two (.leaf 0x819cf45e910f948bc12360949747edb472a17c7ec3bd384fdd798f3506073a3819f57bd216b9c673ff521c19447a 0xb0751e4ed0a6803b54ffd73dccb0f2ea805) (.leaf 0xe97807f1032996e7ef111022bb1f30f1949fc290d76e2622e743bccf92e8e498221c005db7c01017d2d1ee844bbfae0c9b05 0x36e24515e7c41e1bb2d70657b8846b130ddd07b4c81fe0428e11b69a6be6d2e5a18352945b4c3ddf6e8f569999bdfea46b4b6b6dd5525829db566b4910c6ca93cf3017f7b59e9f382fe0)) (.leaf 0x48af5bb86bee18bf9d7516a180266d78cae2eea843400 0x52c7bc01e10c66e5af2af7806eb94025abd1c97132da27dc267e784ff9b4274d3901b61f74c837e880929d7b894)) (.two (.leaf 0x1041e1657842c35ffd53e71eb07cbe1ee1a0663063887c399eca0528ada19ee97d 0x243725e8b88cc59040d46b6570463b5644803d544fc305205d90ab2d6c41edd53d36d66afa4534bfc2f76073a927) (.leaf 0x79361b348b3eedc15794b1d7b530a6b29b3fa5a150eca59950386402eaf9 0x1a11571bd4cb4ab736addd33bab8d85ffb03c33cc26fd53bf054d675f07f0f9853ad70961d987dceadbc96c1d03d719584213422d0d272f865359450a74cf696680b41141b5d4ea7c5ee02d495e18413945968fee))) (.leaf 0x13690de35a8362 0x3fc3b8da1) (.two (.leaf 0x16076f92199568c83286123df60f916954067911a756843b24a60c3bbbfa0b9c5c27c8c8445190115aa3888e50e481591f69888e0c3abb747229705684274d0a2a914a52b4f2112750145ed08b32d771b3d823ee34dc852502c 0xa4fe9f156e7a1f52a34a2bb624d17fd86e758dc27420865a39679ee17a7792c671b64e313bd23c348d84aff6ecb1cf1e39e73cf08b2a127b29f4bc7b2e9e5faf79e22f18cf9a8493fca66ddeb56ab7dd56ab5f008c27) (.leaf 0x713c6ed48638d528d64be84bce314f3e4caf16490c5527a58e2708c8332c0475b0cf2d8d174beabd6846f01f507a6e97e1d1c500f9231504f3808955a08cde84eb211dce32e0f2f1b3d0f6499bac0bccffc18677dee6e01702794af1c548499ae1e9943c154c2cac28c0 0x26a09e2aa3953c7659d06741ef859f20667ce9524aeebd81aa05e0d663e9c41c25e507486970764ed84706414dc18498f524a7b373a7aca3d8a26d7ae7adb6726776))) (.leaf 0x2fe7ca5c3d21e103eea8be2d6ce19d17fb7f69e5ebf676fdd724c7e32d0767 0x52cacca9de0a75beb81261351bc49fef3a9b223f3725ba999d4e2cc2601c3ed909d252945a318d767faf) (.two (.two (.leaf 0x2927b143e660ee35a9e9df949fa1cb67e283edfe9613d0bff9ab403736edfef06a76010c82db7856c370baee43a6bf46cd3ef615 0x2f6556f88cc218ff8e57824582add544dd9f9a7997811ad886b2c5519fc341a08a49b9ead2703f11eda4f059da75493902ddb1b) (.leaf 0x66054d6f1c2b0f92814d25fab39f5a0a1f2fad8e85125 0x4da29b681d9c4b07318ae3357846e30d55b6b)) (.leaf 0xcc0b0eb5f1f9ecb55 0x11d4ce4424fbc7652792dd45c158624621c147d8b0ea7d7fa5f50fe348642a5d35f03eb36))))

theorem ok11 : checkS c11 93 576 = true := by decide +kernel

def c12 : SevenTree :=
  (.three (.leaf 0x48deadaf4f65e7e3dea5dfedc6bf8ea60c144afd0e4 0x62dc0573dc286e0359cf8706aae4a083) (.two (.leaf 0x2984d7c2c580806b5ac2632f807a907a1dc68 0x10adc343f7) (.leaf 0x17c07e1040e85d377f122065f99b5b7a615ad02dce266e6e4480869c74d907f9c84f054e94e12e9ecefbd031a68ce8700d746e69b3e921853 0xaf8b0befe6caf8a36472bd952de8585ae6fe6475907a4ca4b79f23c53ada784610)) (.three (.leaf 0x1cc01324d74c7c1a98d8c919087bfe13 0x20977196b5f69f3354f967624a20f5d8839b4aaffba38829b07bc45114fdabbaf58e35631e7f93b2a82) (.leaf 0x26a702c680c15fe412c8412f809c71bb6838644394a812291619a9e6fe85b3dd0c499fc8059 0x13ac127bbea23844b61b04c27177191eb944751f5c17aad1a9e074dfe66ee9809f3580e4ab49644) (.three (.leaf 0x50474f57e43ccd4b1104d71c606a4c893c47def3aa4b69f4e153ca77f467992871e7ab5c292ab5cf1e 0xc0034cfe2e5adee0c5e3af6d824d45d9ef05f78dc5207be00a4e8ef83a97ba61a) (.leaf 0x2fe1b153223865eff115f2d33a4b4061bce79a7f91098e48b114ad 0x1a47fbd3d181da1dec6f36ff0f23685cee06fc0e43136cd394cd270db1) (.leaf 0xe589962fd2d89 0x229fb2d0ef678f55a6f03731ed083c82f398))))

theorem ok12 : checkS c12 285 576 = true := by decide +kernel

def c13 : SevenTree :=
  (.two (.three (.two (.leaf 0x243eb14b0bf8cd86558b703d972b 0x4fa6be5fbe01179ffd45870859a0b4ee53bbc24e60) (.two (.leaf 0x8f28fe06a5fce05dd82b1b12c742453800c57e 0x1bfb9a8f1540010acb382) (.leaf 0x71f210357954d9882f049088af7dda929064fd605a75d956096fa56700f54e32e382650c6a8ffe82af9 0x3f42f57bb4317e4795131a166b8d4d9ceaa88696394d06220a64d307175a4c9d3961c4dd9ccd96ab06a63159a904567783b78e49cd8dd56e30dadf0560f9c11575a1c))) (.three (.leaf 0x33353f959f75f22d715b024a5fe2f5780b4e540872e 0x251dfe13d07a) (.leaf 0x99a118d09409426d8f804d 0x22c7fc588de08c8be1a3) (.two (.three (.leaf 0x35bd8e420e7580d4d29cdb34cfde5c13d1c85fb10900af5f5f8a54f6c01418e6554f18da294b783711ac0d2bcf977b0522f69 0x1608240c3001f4ec5e505306c5b1fb7e401d7294d7a6394e3f0827f653424cb24d457f3593f409e205d1f472bc) (.three (.leaf 0x18bee4738136ff58c92e3b71a7 0x37a0ec29f029f27e89a4da5d0faa43cacb03a58) (.leaf 0x103cc4ee09073 0x53abed4ce285371355922ef577) (.leaf 0x7fa068ba53d8e85711e91bc2decae19e87449717a17f8cefe87ec374db955a0e7f11e5691b 0x8f5856499fe81c5036c01d5a6b363164b4cf2a023984cd1e8e30358d6b4427774ae9de)) (.leaf 0x1df082e2a03b36f7ad18ddd054fe59ebc4c6dbfacb80408b0227937d4391516fa72032488b70f029228a3c7f9781210e5c3e950736ea4 0x958309a45b3648611f29478acc83de45e6c90d6090767f143bc907dfe2e7f1f425c3e74440238)) (.leaf 0x22e5cedbb15c05a23bc6e16464b892bd867 0x1c0790d6c004d170c6471))) (.two (.leaf 0x3e6c9b885e434f02597fcd11fd09b9ca7715f62531fd8798d9ff8ed7d5d349a1d0cd8ae1602eb243cde9a5a2b8b8b 0x1913dd22221ab86fbc036eb99e98482b88ae1293193b174dbbafa43a9bd1777bd2) (.three (.two (.two (.leaf 0x18b77da0a 0x5e23203778) (.two (.three (.leaf 0x1df98c8d14c49b3b8f48e9617438098d048b49ff7fe052 0xe68b2a614437d0f264df31acde13a716f992) (.leaf 0x1bacc657070d0d6106f240947f269ac6f24e80498d0fe8ec7c566df686cd332c1b1bbe918d8fcc00770b747961670e9505287b05423475bbb017ca270edc9e90aae1fa 0x1913dd1866478f56d37a5f343d005e0556985acb154536fb8a3c5b73e212249625) (.two (.leaf 0x150c5af6ec2eac2ed8cb3bd6cb562a3df4420b45f8af4e1b9b6e044144ea881d4e8d7c60c1718cbc9e5382c7de58b7a7cdbb2994e3c4c75963d665cf0bfc0d9c494796f372b805a 0x41e31a48066f310618ffa3e526380c558d6adbc526fd4153defbc463d5ae22e81bcf4bf46b915be0bf0cf1beb16f8d9828b6b396968351a23b3a8df5f1444dbdb6f417ca) (.leaf 0x10d84eefd570b6aac0069219a4ab2522b85c8067f3e303e45918f674c896ca5b0ebc4716d24ccee593c13f2985be994d814bdcce 0x1cd5bbeb027b8d5ac1810fd432350a78fadea0614d25d0b))) (.leaf 0x642cfbcaf88ac1adcb7d646ea29d77850709048ea546084ab05917277cc34b06a3a2aa5b 0x508eeb6405633b4866584f1fd82a457211d634c))) (.leaf 0x3f603be1c69a85b5c6f7246dff43e8a00e12f71 0x1739063626b2f3fbd73cea5bd075d023fbc9168a60420d9)) (.leaf 0xb9a3d6138f 0xf3da2db085c95d00d5) (.leaf 0xf6d6cb26ce09 0x86615f614bae4541)))) (.three (.three (.three (.leaf 0x35de5c5b24d568004add892b94d11f2eb712132d3a4e47 0x67f8f3a1bbc7d40041cc3d995331f1e76b8d2c7e6d01eaa611eaa0bfb3267b41bfa40) (.leaf 0x261de353de26499c3c8449174785b3e3570f11ce5829ca51799c08ca03c716744a00476b4b2ca35f77e4c7a3adf4 0x508ee890019f9c746cdb58ea22bc9e4dbf2bcce) (.three (.leaf 0x140813443e9816defd6e9f3e34992b 0x9eed880f4da72127b58d5ff803bd3488173fce42741cca750c5b6e655d443f09a2ec35764b147f34) (.leaf 0x10e5f45881b21420c96b41855e 0x1bb42551fd) (.leaf 0x72c65e2a3e2ee2f1d9c1a641beb2385a17161e99a97fc4a10476 0x146dc932210363a8418f594b5b95396f7867663d11997e))) (.two (.leaf 0xdbd13f311cdbe1f20d6e83db443aae0f9729d2439ce0e2f24be7762791fe4c7d45904750335 0x1913dd22221ab871b2f76e9bfbc6aac662551e34df472b2ef890dd8bca6196992b) (.leaf 0xa40fdb925eae8f4276fe2535efcacfb0a4deca966e7f92640edc9cde73e67dae9c4948a63 0x8f28f7fde12646b64c94a1f1995e10743fc49c)) (.leaf 0x3b049f43e74f977f84aa320203dab2fa286ed3c32b7370e710df83c62c2485a2ff9ef24fac8b4b214208f4f921eb3b2c7091c3d845674aa6bb6c39d3573febf163fcc2cdcb57650469e3068e61eab5e82 0x569119dfefcaecfe)) (.three (.leaf 0xb6475416397423abfa987ce273a6eb51c 0x443591fcbd0bec852066759ad24f0ebfed1b77d44a1b2ee1c1468a6a3d897d45d61) (.leaf 0x1fd5de26837d3a4f8f6c9 0x1b17d2f7df64c0d577c06737905f) (.three (.three (.leaf 0x846c12342f8e245679eeeb6234b7ed3bda4e368a4 0x23588cf48dd04d4c7ef3fb80c8d0a2a243cff25f38c9327a81edc10ced) (.three (.three (.three (.leaf 0x1d24bffe74fc700aa12c5bfb 0xde0103a23a30daf8ae2af005cbbe4b63397b9b99af23) (.leaf 0x51c699e579dcbcd4f274b0d81edd19800b6bae2406c3d83448310ab32b20edda36925aa40e 0x3eadf166638140000e2c761ceb44c7c27f8932b1ac642e69e737c346e55ab924041ff1f1e2499e25dc6bc0734506f445b1975cfd76e) (.leaf 0x103c0d68a02debf9f318 0x101dbb0e035049d8c7b3e35773932a1edd4d722d56d49b03e67d921b68a)) (.leaf 0x2c755f6eef01d65da12db77e951480ed16d3ad050fa1cc8f59f612c7f2bafc7828825f3b9464878f9257546b5b132797c4ce3af96a70198ce7ec903702ace6150a65d189773c183 0x8d8b5baa16faa92eeeba91b1513d22d32c2701eb656597bece37d7af3dedf5cc51) (.leaf 0x432f9f90ea395a681ef2214 0xe898bdb1c97a03df8c83e506baaff126cd94c6069d566887f3764)) (.leaf 0x5b98635f0ac0ae2d69bdc0a 0x2197863c26a4011ea23dac3b86eaf66e2d0ce0d75006) (.leaf 0xc5dec88beb4d424 0x6097aacd878f332407ac8430bdb5b7e1e14942d2568bfe8)) (.leaf 0xd473d6fe1858cc763d45b4e4769ae76a3a2f5e3308b6daaf216364 0x19093361c21923deefb265827c67adf841087f461100052e915055fcce650fea12722cad7a35f5d9d521b8175470bccbcbae4467f308a82b1a173629)) (.leaf 0x243eb14b0bf8cd86558b703d972b 0x3667f043b73b418faf68eb9fc20b45b20cd3a24fd4d8700c36649903cf3dd8fc94) (.leaf 0x595ba09d48fe151910 0x8565f6246466eae77d4d80b))) (.leaf 0x3f622e9b292327a0b7e2572f35c2b633d3d21dfeb9d182532af58cef284fb5d15d8e8de89c22ac9 0x1dd4eda18f205766d431e1054787)))

theorem ok13 : checkS c13 477 576 = true := by decide +kernel

def c14 : SevenTree :=
  (.leaf 0xdb9da9 0x128cdb)

theorem ok14 : checkS c14 189 192 = true := by decide +kernel

def c15 : SevenTree :=
  (.three (.two (.three (.three (.three (.three (.leaf 0x1eab252af55f42dd2be74791cd67df3 0x54af091190784f8d7356241b4abfd139e67f22fd3a71cc31f26cd92e7c1ca26ce0) (.leaf 0x15c16bd903cd1b8 0x962a5606e3) (.leaf 0x6ccd4dd790405 0x139047708095dfb36bae6c2775c13849872bd38380c3733a48527a)) (.leaf 0x10adc420f5 0x257e7b8c5bf528fe47344f5) (.leaf 0x638d973cad4a62b8eca341caea3e67de 0x10461b7ea2cf9e269dfc9d36e04b91400dae407cb3b394c3bc119640c78)) (.leaf 0x1658ca6b3855 0xaa5b1768d574bfcd09fd9c7d8606b1ee8f6cf2fe) (.leaf 0x1b8969f6d 0x1efc8b92bc12c2a8741d52495729bbc7cbd)) (.leaf 0xb1a5e59f54c98f8b743049bbede1ef35e936a9dca84458503849c2a090788701d0c991897deffffb86e420a86b3ce93994c19ddcfa 0xaee6b14827dce6330451bda8aeec1633bc2f4d0c66192e614219cf0ace31f397debdd83bbfffe55c) (.leaf 0x1fe44df3c7000904aaa84282b34e1e62c3478b874f99754f2b4634d2d1f0ae71228f5 0x51f099ef04b183007495ca21fe00918f2254df739770e31955f64685da4c7b9f883deabb70a80c799b3becc338a379eb4ecb6193538ed60392070ab30b893707555f4fddbf08)) (.three (.leaf 0x146d4c8b98c3553c6d7d678fcc8d86c392f3f85bd2d73a 0x219da6728b147b3d8920faa60eb6b0eee618a363412deb8b24be4ea01070700d9cd6e4cd49db79fdc73e18d115cd23) (.three (.leaf 0x1b8969f6d 0x1efc8b92bc12c2a8741d52495729bbc7cbd) (.three (.leaf 0x10adbdf94d 0x1f6709070358bb4dd2834f79d100412b0c4a27b5492bc21c4039a361370aee69276730a8b58) (.leaf 0x898036b2 0xbf0743cacaa7416d8420e3a87) (.leaf 0x10adc420f5 0x257e7b8c5bf528fe47344f5)) (.leaf 0x545ad8e402 0x6c900d2ef65aa81d805e01cfc7baf7f52bf90bfa6d0b0c68a36287507088d435eac00d680f89dfaf356f8b5a562a61e7fd46d0c3aa18f009f5d224ed470522ced08f6133f81075ce)) (.two (.leaf 0xc0cfa65b2 0x5d2abbe5cb0aaba1521d3f0d493865c47174dbbf8d39d2633c2efe70ead154a212a5718f40f2e9a75941ddaa83e346d751168da18dd13e4c13c5da26144) (.three (.three (.leaf 0x1b0d3594b61e5fbdef3a12fc88 0x146d3700233671d13ff2c5f08e60c74fc5503b8de9d6fc) (.leaf 0x57235578 0x122a1f51ce2508a3afb276a0cafc1580f58df0) (.leaf 0x223 0x5231fa8958923dcc2fab472102522a32f)) (.three (.leaf 0x280f60a108e526d0 0x1f645b677df5fb038d63bd9ff41d6855364) (.leaf 0x259de09731fc5b2066cb2865784d5dd4801e477d4b1d91b0c3b1 0x111fac357f74c099bb6e8a4d5700ca2c4cde598a85715b894a3d92d771967bb6d4fab5393) (.leaf 0x10aec6a285 0x436b21612bc1ec2091dbfbc73de)) (.leaf 0xaa0c7cb543631c10b757394c25a038a92888 0x9d74a6e7161b873c70032ed197376533883))))) (.leaf 0x40a8e8e2b1918b694612c6de11a1d05dc45b9c8bc771ce0e1c496977ef311300f6c678e64bb5520aa5e1cf57 0x2632c0aa799c4a0e0a7dd79ec0648c30043f7be23878c4d90562e738408f55826c7749aa9f535) (.two (.leaf 0x1c7a432cc8c6d0ed5ff15b8cb9ceafc41b5abfce3ef8a442df873db09c60fd0def384420da9b57b43daa53eecc 0x16f1e1434b4100fe8cf9c90f68fc505b8cec41f09fc14062543d21001bac3bc3c5d6) (.leaf 0x87e12b18f8c3353f81786ad2da616c7d151b345 0x3ac24d7e97547890da)))

theorem ok15 : checkS c15 3 8 = true := by decide +kernel

def c16 : SevenTree :=
  (.two (.two (.leaf 0x4bb5e824c184 0x1c4377e26a8f90a) (.three (.leaf 0x8a9698a7ff355605b828ddbfca7f32384770fad3 0x19c2aeba092bd41c24e0c49d27ffef4c171e28b446daa0c48c1d8d71d7d06) (.three (.three (.leaf 0x7acdb917ec376764c3adde319 0xb1ba47030b83d4b10954600fecd272f7a41ef519761f812bf) (.leaf 0x1695bb46a9e22f8b89e782 0x36a5a10bd75cb897cd4d5dcad58f856ac5c31c71145a277cf3b60280a5ea5a6cc8fcd8246c) (.leaf 0xaffc18f6f8ae37fd0ee9a31c6f3869d7f45370c65868008d453e7cc65de6234f81ff7664a4fe44e247 0x33120b9c9f9159c257c986bd5d8eff08c1b04fce7e721b334fedfe10d74eb52969f32f8ffbc351ce99f33f9fca9613)) (.leaf 0x1e55485c883fca8b2c97bd6c38fb795a4ecda9e7b30ae1752eaa4e3fb2aaca 0x3f81381f99051a94c73399be8342ca2a729a599d65bd81190a49066aaac5eefe31f7c873b493e1f3d37e9ec018702dfa0c6885c6e) (.leaf 0x28a50e3fa7fa802dfadf0dc198e87ce9 0xc480ee46477a9053b38c7f6865d7df87dba821d356588d21f9)) (.three (.three (.leaf 0x1186ba49871788340 0x4b818c3e680743277d9aafc68fd312a396e6cd318) (.leaf 0x653d61e5d1a38e 0x93bbdc5b043431f7286e8753f5cb990ccb7a1e74d0bc594be72aa8a) (.leaf 0x35c675974d67e7e2936bb6e25669de324dc6bc24a97d 0x51cd545b8782965052946d7f73162155008e7ce85a37f58e2690eb41b54ca6ca9e04f74dd20c8547266b66b71423a602e951e4af01467d351a7fbda5bd)) (.three (.leaf 0x5703c9a8 0xdbbe7fdb7b9b443f96b4f4e9f528816aad9) (.two (.three (.two (.leaf 0x12684f08d07f19fee32c7a67f3f021100e925df0d60f93457c578ea928866225da4a17d162fd44 0x13b21c89cddb790b5c3f11bc1896a0dcafad78855c699ed3060f8e1268c673e452a37f1) (.leaf 0x7cc7ec9f0deb367be7043d575e4b07fbb23317fa199f2956fc1ba1f8deb9d3 0xa6bec363c6a4b5d8433841990997b6277387f9299265ae95054a7dfd9ceb8e4d017)) (.three (.three (.leaf 0xad0217e4126ac54aa3ce3176a9c1ec7e30 0x1abca07363839a60a807c271e64e499baaeb22b1b369c98a43127db419a46e03481e5aabe1144da3dcc351528) (.leaf 0x19bf19e66372ef34ed675 0x31b414070759f3c17ff496332df5aa106dccc4b3b931) (.leaf 0x19bf19e66372ef34ed675 0x9a42635ec846cdf59a44099850541ff81cb00c7f2fd1e07e0f59fa48f442bec3b66669ef8c9c67057f5b7)) (.leaf 0x1651f0346de6d544fff1 0xb59921b5f24ebcbaa2a15fc4b9a774d293f26af52ea9f21c6fd62851a9fbeee2879fef377c61a1013eed11ff84e70a62176683b666abc588a87) (.leaf 0x7fa17c6407 0x3121d534006e5cacc9d5d21422b964a4d1b0fa1fa69441e955f1)) (.leaf 0x2923c0573ad37cb08acbef9f41 0x13abbbb33c68f1677036fc0a2f237064912db89b7bebe10530bb52)) (.leaf 0x75f7805341 0x60af2b8ccd266d32917b64d66ff0547b89eba55e5f0ff7782c)) (.leaf 0x227185dc6eca297d0181a 0x50b80948996e616adb34a172f11c7d01c861c01356bf1314b0459362f2d43c9fda31e696572d90b8c5)) (.two (.two (.two (.leaf 0x10fd942237192759c89 0x27b32b37ae92590258fbcb7fdf0201f6353fb31cea51) (.leaf 0x18 0x9479912a9592f)) (.three (.leaf 0x193380eb93226d6dfa12fe7514d71ed3ebd 0x323bf7a35a0e41324d1268145) (.three (.leaf 0x9c3cee96a1410d66a0a8 0x26a704690db846048964f4b1a2f17f3e57351d863a5e70e2b205e3164a06a1deacca60521c7) (.three (.leaf 0x8f292c3af2c4d208ccd8eea00dbbe1b526115d 0x2bb0b3d28803edff0428afcaab9ca7545d846459e55b) (.leaf 0x1658d0a0b921 0x122a1e604c011d288580c8c8359286f99d8488) (.two (.leaf 0x2eae25bf9dbab63ab9134741f3076277be795 0x20ac3d7b1752f6930fe8dc441d3599b02faafb2615bad38dc0f9d0b7e29acf24f01635976dfe43533d27045b351bd6e6dc85ac8d82279964cb3afee29df0039e9bc7a84e88476f1a255d2730a4f) (.leaf 0xaf3 0x26bb761aef39d938aeec04bbd14582e55601c4d499cdd0f8f02ea298b5b4d6272ef465de1dc6164f0))) (.leaf 0x366341a3c709fe467e 0x62f0ed2df746939aa)) (.leaf 0x6abaf4a01937b6de669effc300064219c8cb2c074759 0x7c62e8cb46a51c7a7a4b8c9266fd6fd1a8e2248f9c))) (.two (.leaf 0x21f6b87bbc5a46d81b8efb3f711575df82a3285317ab1 0x12a3e35cf9cc074c2a529d21184b193b18a83abef936aedf3) (.leaf 0x10ae268bb7 0x2fd1394f961dbf7c3a)))))) (.three (.three (.three (.three (.leaf 0x91c039e0 0xded4dc7b69a03abbac9467a64b) (.two (.leaf 0x24006bed88a56212a47cf368cd4ad35017629f735c54c 0xc7545f12610283cf756b189ea73b8707474c5832795654f8714468d8d3cf27e514fb06ed4069ee20d97be7f533d63d8710c5f7edd334120f26b588d3733a0be6b90d5533a5cb74f) (.three (.leaf 0x3b6e13ff22e85303e355ca32d5e7fe74 0x19f1bc755c59e5cee17cf984f48a8bcfbb0ec44ed6102aa) (.leaf 0x1650b9ac5c3f 0x169059ada76c89c56b83c5c449492fc26f6c043504b09132a2af1a6b592391a910) (.three (.leaf 0x14d9c5f7cc2f0c2 0x22bfec82831ff8b620) (.leaf 0x26d65c4982bfe164a3 0x10183c0135a63f10a9ec53c38e789ed6c02961bab1c6a1b90a6bf9e5c9da774433255fc) (.leaf 0x44700274fdc7a 0x2a13693bb1b963d21b3ae2d6a8f9f1b93f944936cb3b82c7cdeb4e20463cce264ab470daff843)))) (.leaf 0xf429e1aa78a 0xaaeb9276d0eb3c697cb54ad134c5eb6d5c8f02d17d1cb8c6106c9822339e68842395e)) (.leaf 0xb63ba03a0 0x7a3692ab202e816f243683a434081af3bc69931880c93b7f16968660f609) (.leaf 0x1186ba49871788340 0x4b818c3e680743277d9aafc68fd312a396e6cd318)) (.leaf 0x3fd7dcb59df35fb66a836ac25fd7accd833255b104db51fd47ae3ef 0x18e9330a2062c8ae436de91a7904819372bbf6f846546eb4b89045aa961b1a53178f76cc89) (.three (.three (.leaf 0x10adc420f5 0x257e7b8c5bf528fe47344f5) (.leaf 0x68e49790bd34dec199dd783cd12118bc7b4883d9ada53a 0xff3ad34def5e4fa90fd77e426) (.leaf 0x90b6f31d53991f1 0xfa72510b5a7a15cd8a92dc27431f684a6019e3f8be079ce6355d0abe36cf4d22423e6bbf382a8c1a6e2ac8bb8fe0a2ba02)) (.leaf 0x74c0366eea 0x63dc0568e373d0b94c2c5eca84a5366d5a27d29d1bf) (.leaf 0x5703c9a8 0xdbbe7fdb7b9b443f96b4f4e9f528816aad9))) (.leaf 0xe7dd16e26d5e0 0xf3eda8e1469d2d35242537aa06e9b9eff9a40b53fbc) (.leaf 0x2c695f 0x2756950faa07eceb8fd)))

theorem ok16 : checkS c16 7 8 = true := by decide +kernel

/-- The residue tree over `k`. -/
def rootS : SevenTree := (.two (.two (.two c0 (.two (.three c1 c2 c3) c4)) c5) (.two (.two c6 (.two c7 (.three c8 c9 (.two c10 (.two (.three c11 c12 c13) c14))))) (.two c15 c16)))

theorem acceptedS : checkS rootS 0 1 = true := (twoS (a := 0) (s := 1) (twoS (a := 0) (s := 2) (twoS (a := 0) (s := 4) ok0 (twoS (a := 4) (s := 8) (threeS (a := 4) (s := 16) ok1 ok2 ok3) ok4)) ok5) (twoS (a := 1) (s := 2) (twoS (a := 1) (s := 4) ok6 (twoS (a := 5) (s := 8) ok7 (threeS (a := 13) (s := 16) ok8 ok9 (twoS (a := 45) (s := 48) ok10 (twoS (a := 93) (s := 96) (threeS (a := 93) (s := 192) ok11 ok12 ok13) ok14))))) (twoS (a := 3) (s := 4) ok15 ok16)))

/-! ## The relative theorem -/

/-- Local form: `QS P B` at a (3;1,3) parent `B = 118 + 288 k` from `QS P c` at the five-row parents
`c < 3073 B` and at the (3;1,3) parents `c < B`. -/
theorem local_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (prof : ∀ c, 0 < c → inS c = true → c < 3073*(118+288*k) → QS P c)
    (own : ∀ c, 0 < c → c % 288 = 118 → c < 118+288*k → QS P c) : QS P (118+288*k) :=
  checkS_sound hp rootS 0 1 k acceptedS (by decide) (Nat.mod_one k) ⟨prof, own⟩

/-- Row (3;1,3) from the rows (2;2,4) (2;3,5) (3;0,3) (3;1,4) (3;2,5); no (2;2,5) hypothesis. -/
theorem relative {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ c, 0 < c → (c%288 = 244 ∨ c%576 = 568 ∨ c%144 = 91 ∨ c%288 = 82 ∨ c%576 = 460) →
      (P c ↔ P (9*c-1))) :
    ∀ k, P (118+288*k) ↔ P (9*(118+288*k)-1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    apply local_step hp k
    · intro c pc hc _
      apply h c pc
      simp only [inS, Bool.or_eq_true, beq_iff_eq] at hc
      omega
    · intro c _ hc hlt
      obtain ⟨j, rfl⟩ : ∃ j, c = 118 + 288*j := ⟨c/288, by omega⟩
      exact ih j (by omega)

#print axioms relative

end CollatzConjecture.TriplingProfile313No225
