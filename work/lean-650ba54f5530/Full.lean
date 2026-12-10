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


/-! ## The certificate: 265 leaves (data of `c214_low225.tsv`) -/

/-- The residue tree over `k`. -/
def rootS : SevenTree :=
  (.two (.two (.two (.three (.two (.two (.three (.three (.leaf 0x903fc85 0x37770e861a77c1ab100005dc42b1) (.leaf 0x41cea7 0x92cb5c294e7ba9f6ab248528415d3f130)
  (.three (.leaf 0xc94acfd2f535f7432 0xc4bace8ac06af8394d3b70d0ae9382ef4ccc7bb25a18c3955) (.leaf 0x2ab9722132e2ebd359fb987 0x14ff19aa90ef9b14f505f8e9ccb6f23fa)
  (.leaf 0x1b8969f6d 0x3060c7888efb92f8c499ab8f7d3a3c5eef52d2536a49446033844b35b2))) (.two (.three (.leaf
  0x1815c70fa9f1d857bd24b1db92f1a71a94f3b55270b25d760609754a5f5d518f3c48e
  0x5e79f08092509a1165ba5ab1db5707a82f02e60f51b79a5857a3c6a1c87b2b58dd1e43bf086cfd465c7cbad4b3c6e5ae32110a9f7ca5e1e) (.three (.leaf 0x147241cd526e56
  0x2ecad6eadd08a16a83854997913f11654599ef495ac1cdff9a2715550c563a36720d2fa8baa7ea3f820d9035a909189cf30888fd747d73748a2e90b9) (.leaf 0x24b470c181e47aacc2
  0x5f35d6f2411cfd9051e1e90f741034942166767bd95701043b82791c9c3f1c78f) (.leaf 0x9c807bf38b0754b7b116686a93a475df65b4d7
  0x190cca1ed175ec163b0fb377534d6da20c5d6f712abc0e5efedfd18ddb5da6dce9519f8b9b)) (.leaf 0x452caeb34fda2cab6ab06a6973ed8a19931a3ad675e1a55e25b9f7b374fdf38177286
  0x704d443a8f0c2fafa7c61599b5f3a52d5aa961e42829157e015)) (.three (.leaf 0x6bfc6593928155c932dd0f78197f775296431ce21cf7ef
  0x12298eb4c54352df48eebb4335d2d72e34a43448ad25e898f44dc338aac5e6c1fb) (.leaf 0x84cda3482d09bb4976e
  0x123fa4975059a4cce671e75fc49ec678056ad0a2a6c272309e9dc739449a9300a089666a1a8354755c5b96b9c11a2e3fd) (.two (.leaf 0xf8cd8da2eb504502c1ace4326b8e5ed4109293f20ca8
  0x120fb972d647f04565ab0754900ddb6aec6584245e87b4288bb804726030410758dff4125fb93f2ea4c781e204abcc0dae7065a7f06d0c8822bdfe9b1f86f) (.leaf
  0x2623fee748f5b9a1fd8b3a127fcfa538dcf 0xcc4dff026b328a18b73285b6a2bd163fd02a37459140b737089df684be7b7f600b444d10e507e2d4f0195283589d82c)))) (.leaf 0xf429e3adb9b
  0xb552bec76158c9b99b066d9505522dd6d88fa6e9b201df618771af0d06d6f6d5c692e7fb0883)) (.three (.two (.leaf 0x1bbe227d9f0c6e7fdd21a69
  0x50576821dc53280e09842584ea6b67b1613c3d1a508d0eed632db639ebf84d456992b77a9b03b56f71) (.two (.leaf 0x1784005783bb71de6d1
  0x4c8b5974993337af5a8e9a2889590811886c70e33876989e6c6fe018d9756ade443e9445df909ec680fa801529272b0e230ae4c8d53ccb0614fb5696d) (.leaf 0x24e7c13eef6
  0x353123c2d3915b345637b3f1509826837b32f629796302))) (.three (.leaf 0x270c3de6dcc1e0e09a910f70e2
  0x369bb7b0b136ec840733a29ba7ba01e93c7fa85e3f49e47d03d55a437fe03e9b1b7be93fa9) (.leaf 0x1ccbeb0 0x51f189a4b5ce668c81d17e3fa09b5) (.leaf 0x41cea7
  0x92cb5c294e7ba9f6ab248528415d3f130)) (.three (.three (.leaf 0x17f4a16996c8b5000d379c682f81
  0x5be0774f5cc6793d543806501f522c4eb8ddf9063bfe20f18e75772c13c98350dca23166b11f02cdd73) (.leaf 0x50b167302af0be5cb1b48c22da7dc37c6a
  0xcf39403060983d09a94771577e6294d05d74240083) (.leaf 0x234f7645d7eb65f6e03054e0ed43f356c33 0x3524b7a53247d320b39da0118688c827cbd3cbfcc35aea)) (.leaf
  0x3951f972c9b75196760ad135da93f4250dac2f7e67e4fc2cf1251347a296aff19
  0x13e4c6c834fcd704686427e1c818b49d1bc51fa8e9cb72eb3add9fe46919d6a7e7fd2874ba1682d3d63bc03d7f016d79fc7299c08c6d227f9466e09b7cab258754693044ecd5f3a34e855f68e98fe4b081a94)
  (.leaf 0xa6c713824fe8b332ae7f04a9594c66dc34f 0x146d491424c5b558aa664d99e7551f7ca49017d5ad3614)))) (.three (.leaf
  0x11552621066871d5edde3577312232b6063ee98b4576e70bc656e333c09ba73ba44d6ba0fbf44903adde58cc39 0x195ff85bc6861b6bec3cc) (.three (.leaf 0x149b2ea
  0x5e9fea7a0ee3991cf45a1cbfe3220bec) (.leaf 0x903fc85 0x37770e861a77c1ab100005dc42b1) (.leaf 0xead6fa8f5e88f112289505438f70 0x13f3f15493679190bdc371b0f0)) (.leaf
  0x1e92eb3c3f15c09060a507b 0x29fcccc6a77af754663ffc6331924a2a6c7e44d684aeb256fbc1b184c3d7322b46))) (.three (.three (.three (.leaf
  0x3c23b32c80f5f018da91417976da4ae6 0x369495cdcf8c6e07428b59ab63e49c7c656e5b10827727d214c14903b13aac76f8b4575614396d8650a7e9) (.leaf 0x429d69d74d7bf34e450f503
  0x10e413798b19923f499699467691601a1) (.leaf 0x5e9ae313061995e5bfb9b6d24 0x97158702d24740c8dc0e60cc8790c79e8e0fe4fa706f0d3c855fab7dabba0)) (.leaf 0x3314285b131
  0x109fb06e4c7525fddccec58abcc2b9f4cf90faf0ce82b0df2178001130ba9831) (.leaf 0x2191353899bfe6970fd56b38d8a5
  0x10b0f7dd2f0b0756593de8becbc69953883686d7e159add5e986085b233cc3eed09ae5c4c14035)) (.two (.leaf 0x105cdac282eda11b306c14ea8aec371b3612eb44745490fe242c
  0x33356c2fd086b6920f09c3abc70536696a5e8cf0fec4592324a88e24a40ea65b08513c895b354ea) (.three (.leaf 0x22e169a9618
  0x7a32b4e4794b098da224b2b93acdd44c6e852965b50ad0cfaed4aa46fc26) (.two (.leaf 0xdc4ea15f85f1fcbff697786c6d43e
  0x11d6353f334248d57b31d6dc9bcf451b26ff6be7e37545c5127485f47471c0e67a34fecc2239b6bedc119410957df9872831253bce46cfc8e8df87ca9268c21fbf4c9b3e821c97c429e175d5e336973aa789bba8abd6c7c2381ae46a392af06f08fe2f18a9cf47d4a5162934ddb28a5188f70e287d16)
  (.leaf 0x9e9a6d21727caf9d8ca5596a1a335ccb725999300b6c90663e6c1067bffac42dddd8255c2e5623
  0x1dfa6f1c617fd1fae5f0da71666a32fe298072044f804ea1d6189112b226674951791ac8f9ea273442b7d2f6d0c9e3459daf345e79ca4f00bc1e6fcdb253df3e98dd07ed7859cf5606edaf55d9b68d0cf0e7f63e2f3e2f1))
  (.leaf 0x1658c9637035 0xa40fe43de7845b1c80590e3cc8b0a6788a4aa7165bde64df112efacbff4cd82da49f90f55))) (.leaf 0x8720dbe47f6063
  0x23bc9eb3854dfa6a1fa22ddf8ff9334dfafdab574708229e8832)) (.leaf 0x14afb56dd90a547 0x1909eb618b719fee669bc5c15bd799730aeb533004fa0ed8c)) (.two (.three (.two
  (.leaf 0x999689650868e8ee4de4b4 0x10099f37b4e75b5d0f65eaf356) (.leaf 0x14afb56dd90a547 0x1b5bf9d2704916205c49955)) (.three (.leaf
  0x7f219206656d20626077653ddfa11f0c7c7a9265177ef24fb68f5e5e705890ee80
  0x2867812ba1c4472271c15dc9d75d3115c805753333fa510bf0c60ec1848b2f912c25bed6e43be37b99b9b548dc63155a5643cc98b8) (.three (.three (.three (.leaf
  0x16ea5da8826866540f667e20befdcb451182686052f31869aac8 0x4492a5f336f1092a1c80c0f5c9c7928addf150d1720fb54b9c62d40cfd12a6b2c11a0f24fe2d0822e) (.leaf 0x10e1488ef6
  0xca6ba6d9883b0b08d469390ee0d8aaf07351fb334c5b62ee9c818e1ab0578e5ffe03b738a230eb59219fb6ed86eee0bfd89852172500891c974) (.leaf 0x24fb3633600
  0xbb1fdcdc774629336dbce14a26cd620ad256e66f55d0bd2173b63b5e18c7448cb0c51ac77af6802ac6da413e428a95d8f52bbe393f8f27da8216d2ff4)) (.leaf 0x431d5c47a6435efa360c9f2
  0x239ffcb4b921afba446b96cd06e2662ae7848f9c1969) (.leaf 0xc256b7b8b6f1a8045b3af89fdf8a69c824114a89e352b1cff59f0a65 0x136d4209606034494ea1aaf5c8a62f76b176c1d))
  (.leaf 0x22e169a9618
  0x122b49a829d4b812763e013a2b200f0bf508a446f5c2b3a19e820ef7a62721df2aac71a0e08f4d46f44e3355cdb28092f9ec8b0c1c5b6642bb8d60a87c968e9e4e0061dd615773882722945bd8d9763b9d0a937cf1d01445a266)
  (.leaf 0x5becfed286fe8cd655e1d080a9c7886
  0x22e092fe9bed8b370eb148c2e30f0d54123e15b9433607ce621a0b2b24a2d54175f230936d30e40358449cd3b2a1d6b1327903b0eb863aa5d63b5eae27d51)) (.leaf
  0x1ad36895eba10b0b70fda58021cb987fd1ad4e18e1127adeb1 0x8d63ab0a56028c4f1ce9c11)) (.three (.leaf 0x5b15d92ceadce07bb2f746f 0xa07fe3fa9fd56030888b62861e45b096095)
  (.three (.leaf 0x12b2e49 0x32be81d0c8ec381dbd7) (.leaf 0xd6f8fe41bcdd583afb3a4d8f36bf233b9f631b9b99427f0d6e8dde 0x161b76c5fa17c1807ef2747351ea8382a6ef31f4)
  (.three (.leaf 0x58fbfe7f957150d4c 0x6d75b669cff1154f2359a1cf5bab565c913fe20204e7d9) (.leaf 0x39c19fcc94829d66d8828188afab35a328
  0x82a8be4216d64db063389bdd5e241132fc) (.leaf 0x4d619998ac95bdb63718588abd8cf308c5ca 0xbc214995680bdcd7bda5493e293a1ca7daaebc7450146721fa))) (.three (.three
  (.leaf 0x205094cb2ec0207772eb639601f7387 0x27faf153d287658ba60ccb7dc54e4e687f27398c88a19d50a41f4d5f76ccef118c9d8c2436ad2225a4f96d74c925b5c310) (.leaf
  0x1195f7cd05e44b2f2c1e0e3986af57525584486d28fd530d1b34c73c63137fb5963f043eb023ddb7d1704
  0xfdeecd56868eb253e14785c9e3efc52c494d43fca0c16f4085deb515b06f798157ee7c4e4125d51f4934433d9cace1fb17d2226648f076c0c4d) (.leaf
  0x30dd05b82bfeb3a0fbd63f19c35c49399135695f69e55f3ba258 0x5f3b6f9ebdd78922b5a7d8e117f6c3fa6f83ced66835758db962a6017596488a311f1cef38a5d2d2)) (.leaf
  0xc66da28fd79abf06949e93fe3dabd7c1e072b96d1d2d819ec5ca5dc446a72f34cf63246a3b46f25b2cdf57d19 0x1cccc32148d2e14f7c2d8c4306102561ed3ca796eccf93952a7c592) (.two
  (.leaf 0x1eb5956c685d7a986a8c909197e38693d6f0a1e796572ed1e2d9b5 0x20cf3e09c43fac62bfae36d554d33ca9f1dcc7d647d229982f0f965f) (.leaf 0x57235578
  0x199c4db8293d4ea3596f479492877f753e5486c37f807a1))))) (.three (.two (.three (.leaf 0x1b204b1c4b9d615b
  0xe69a76b6d715ba99b4bf34ab6ba70edb0219e05a0ae95a5c71c94810290d1e059b2acd5) (.leaf 0x22e16954ef5
  0x5bc5accf87af11fbde4802e8c4cb567d57815713f784261ca3c6923d385367e0e7238d66546284978c45b6bbbe008abeed) (.leaf
  0x985d9a4821117262fb15f09a46308b54db424f00ed600499daed191 0x109f8b031a926b77fb90317e6e)) (.leaf 0x36661882a3b77455f6
  0x33396a702b1825203c95f78ac7167b48c7dc81b77b04958dec2b62f9b27b9ae6a2fd83025cfcb0f)) (.leaf 0x568edee25b7d86f4
  0x595b854ce4ea078b489ea7aecd3ce30bc89e6d0077b766d5c642137f313c7977f1719e1) (.three (.leaf 0x1ad36895eba10b0b70fda58021cb987fd1ad4e18e1127adeb1
  0x8d63ab0a56028c4f1ce9c11) (.leaf 0x69ef6307006e 0xbd3d1d3a05c73a7ea5635289cf96ac04710710b8b22387b5ced28af5da86b80e3cd1b0833fb9ef8d813) (.two (.leaf
  0x2a2b0dc5e39be9ad3d8db895bb5b297
  0x43b8bdcd7727fb7835d4c5621514dbc79ef8ecafbd0480244faa72d1e35d44063b25f900defef23e6772e49fd64a96e2280f6a621d766342daa5d2e0677f4e0a736f8bbd2d2e7bebae320a83)
  (.leaf 0x36635085bc50eedd8b 0x2a3f9b7d90c366bdd503c3600e298c90e818bf181ed197c15f5f59c104fa56405711e3133c294bb87a6885c7390)))))) (.two (.three (.leaf
  0x50b8514bb076cd4bd9bcf44ec09ef171939cbb152a524ea707f7db525ebb0b0d537ebe9732bca5838d 0x2863c3c189aac84d56cafb695ae061774e05ab5) (.three (.leaf
  0xf962b5f5c6e34fd8 0x1278825669530fc899f3c286) (.leaf 0x3509a54211cd62cde2afda0f4fdd72e0f3a8604db2d3a2db84547171f0802 0x4d628b1a7a034fe8b97ad475c69e11136ef7)
  (.leaf 0x115184544481c238c76870ffc67c8e004f9493a3c0ff2e83e739d835e92f 0x4d628b1a7a034fe8b97ad475c69e11136ef7)) (.leaf
  0x20b4320efe7b491236d50d7580b2400ba39c13512fe253556792bdc744eee86df0ccfabd51368c91a6f12f8b050a2e1165891718e48bcea
  0x99d4a3d4df89c21cff3f215a709cc12f5a5d3d78b9dd609a30d9cc)) (.two (.two (.two (.leaf 0x452664a8cea84 0x4aedf7617798152) (.three (.three (.leaf 0x24e51cf9b46
  0x141d08d6d633544fb888e0e5801fe5bcd49783ea84f84366a718) (.leaf 0x52d91c61a8e47735bb2430eca90
  0x1feb6bfb9c5d7894f160142a8777e181538b9b264879e3111eba2e6f7e33074df8716) (.leaf 0x582be1fc 0x736eea73c68ffbe015c41f090ecbd45cc3fc17)) (.three (.leaf
  0x257a3e17f0e3a91b1156578dbfee68e1b6c595e1bb6317efe02
  0x1962d32a2c59413337240c123eae166dfd765b3bb983f031684a61afa3b8a5d56dfffedae0364a88fe81d92beaeb75ce0625ef7e97404cfc8e) (.three (.three (.leaf
  0x2f3bb6e9d76207ad336e703fa9c96fc815156 0xca41d710e8a9dd372289fdb05a0a47e02cb72f738667911ad9d96e9c0753472db3cfc3bf7ac) (.leaf 0x74c0374ff2
  0x25fee97837a68915ddab118d38657f2eb5bc604172c7bd556c586a5d3f36b17) (.leaf 0x2f3bb6e9d76207ad336e703fa9c96fc815156
  0x587cce1765ca50c81f1c5efd27647f72139024a6e2d9ff2a66a5b0bf5058104743366ac0c99c)) (.leaf 0x24b4820f656b6b219a 0x2819872815da8950c85c1f3b) (.leaf
  0x3f48edc863cf03816de87ba682a78f2471daf16 0x4aedf7617798152)) (.three (.leaf 0x1ccbeb0 0x43aa344e8a90298276e1013eb0614bda5c5540ced) (.leaf 0x5703c9a8
  0x602357f08ca5127344d6b47e50ee17cf082b) (.leaf 0x149b2ea 0x469fa8524c6ad2c2c920d054da2dec))) (.leaf
  0x1eba60ccccd2528e20813a97a4a08dbd7ba7e52c947ef35e38108578b999de1d 0x2b8306132c845d682815cd))) (.leaf 0x8980e113 0x6eaa230569a0dea6ded)) (.two (.leaf 0x8980e113
  0x6eaa230569a0dea6ded) (.two (.leaf 0x13a5447c 0x22bf2ea19bd6100fb41b) (.three (.two (.leaf 0x6d7a5ba4be4aa262afcf2edf29bd7da52eec820d63ab1c
  0x7de767f8180672adf5be315e524a2cc3c637f637c5) (.two (.leaf 0x370de748c4b775651acbb93ddb705f180e6 0x22bf2ea19bd6100fb41b) (.three (.leaf 0xaf3
  0x7c6a16741723b5856c8df8065045be7cf70cc615) (.leaf 0xa46e1b791e5e029daad73382674
  0xf1529e4e3473dd5c94a35b96fcbd39c3fd6f199de68ee66a19961d5b8b821cb364aef2f7a9792399dd94f71a519) (.leaf 0x83f8a58b665fe1c950e4df977998cf876
  0x3e9036d95059d6e0a8d3310d83bea9438d92e325933de87)))) (.three (.three (.leaf 0x8 0x28a00754ebd2e68e581a460beaa0808d4797ae6) (.leaf 0x1ccbeb0
  0x51f189a4b5ce668c81d17e3fa09b5) (.two (.leaf 0x77bee40a9b5a8a55407b7f5258dd087fdbe14b8e0116fb7484
  0xa4ef8919e46216b434fa33cb376911463013c4fbef54136234b7e43d8e87d02d0f5ad85c772959e69e6e156) (.leaf 0x5bb7a0811b13c78
  0x31c4a33a99b4357a09d26382181abd9f48eda6c0b669708508b10bb70e6b4692c4fea44a9869fe8aadd62e214e33863fe2094979997937299087664a1b85b2ad22d8e91413))) (.leaf
  0x24e7c132e3e 0x263ba364b2b2f678f684fdc5ff19947969a86fff3ba850e488a7986514511555642fa230e9165) (.three (.leaf 0x15a21855621373
  0x19c2f6b14d0ec74c37776eb51fce87ea5ceec9b158c8f5f2f85741ddd08d5) (.three (.leaf 0x5ccd521d3d84d8b 0xe5aa625b3b31a605f15961af424187f6fde20f28dc904818581e7e69)
  (.leaf 0x94dae7f3750144855d37f927a8e43c7f489f56fa3c179732a15398dac234468cc497fa06732cd39124fa78d017161687b3cbc2260870570b281308
  0x115515e34d48350b3cb73c3ef223fbfebaf224534b09c) (.leaf 0x31c23413f19dccc6e010b 0x2ab78feb0911c0a2726449d07dba8187d79ab01ceee9fd)) (.two (.leaf
  0x464945360a9f76ae98c077617611fe619083bdae2c2a9cfde54b900d42ffe58dfdc0ac84993c39dc47f175cdbf37b
  0x49b7484f957cd1a5b46432187aec80827dd945249043c7250d125d80ffc26a0b87e57a506afaba07bb15eb0e601dea6479d485056a09187ee90d6bde0efcf998e2e16af623d5a5b36bbfe0f913)
  (.leaf 0x350763c3118bfea460653553d77b8b2f03f823cce8d320d31a04cbd0771fe
  0x8eae6f21b949d50684aa606461de4cb0e706777ae8dd0ffd6ac25104ddc0e90673492b949fb698c9bfbbd4085143aa8c98fa7dfc591ad566b85b91bd)))) (.three (.leaf
  0x35af7c56c692fdeb4a60c6f8f6 0x5f474fa69a282084cc8efe3996e88b4e42e876e868b3cf4ee1853457135219336b5002d328f947edea8a2788b78635adf3991fcf64844046e996f4) (.leaf
  0x10952be04c4a6fb1f8 0x11a6dab162beb597504df2d8158cc40d05b21e46) (.two (.two (.three (.leaf 0x3ed0605eb0d58c5e37adc57719b571392f6395332423eae47fa456f
  0x6f0ba4b3339cba43ece7b1b775c184a65af027a947b1fe627d4f12a76c1f2c68c61e55eba8172538946ac32be7c0f) (.three (.leaf
  0x1abe4a57e4dd2281a936d9b8c637743f4947bdce91f2b92964f45aeba709c6d3e5cd0478f68281b3fd419aaa0d3be39ac5cb5900807e9b3ed
  0x1a4ca0a91303fc444598ab0355117317ca4b445dc0da8fca58f202bcf03f09f12a610c7595781f0e039410f2c5ff5a9cccfa061f2df099234dfec08a94ac403) (.leaf
  0xd466be8f1bbec4c142f182b8d181e83a5b75a74af667199a6f23ea 0x12684f08b273e4e00c0ad06581d6e6dd2c41f7defed370ff913252ecb8c2621a70f5689d73ba2c) (.leaf
  0x15856712b7c41c63e6cfeb92e4a54cfb5b75e3e0fa1dc 0x2a12fdcabc769d35490db12e0550daa1c07696e46de0463a7895841d2cc23ef6775d4ede36320)) (.leaf
  0x38acae70a3e05d5b8a26128d0f5a2a2ee0a6543bbdb86df5224f7 0x8461dc6f6f4fdcb0e98ce93664f4ef114b49bda0e36d887e6e5cd93a8ecd14af)) (.leaf
  0x2928b38fe2cc0b0c75c32e64d5bad202c50efc2bccdf7845b0946742
  0x10ef9dcec877d2cdf27a6a461a67e36e00737e10e4756afaa66aa7c19cf011925b7f1f49d91af3da0116ef1b85581d7826736d904db0338bdf8b39)) (.three (.three (.leaf
  0xaae9ac78cc75723be5fc652c533bba99db31b0dea11e7e3280fd706067532a3306cf3 0x3464643616efac25387710392aac211aec39b0fb302f965d44bc440ed4a1910b8633351bd6) (.leaf
  0x4c98 0x309a60a44e1764f6987bb71f314499dd0fae) (.leaf 0x7dd5a9df9dfcb18f38c11e852b5165b459f9827ed0882120d9f8e8750f424975d53
  0x31ade93e82cd54091532a0c8b6ae302aedc44fa68c2a1f876ac286400dbe24bd3f43b85fae41876f10f83c4a834eac0ada37df43ae13bc82e486217a9a2d66cd435374858d436f6e40591e49dc19cf6087a31a))
  (.three (.leaf 0x3e392e1fb1d203eb151ec3ad119c2e5d75c11e941c4d1f6 0x2430fff6cbc0b1dd53902424f7f666fd19005e15494783e5ff6c831ba5b454f80987d7f8adacf31) (.three
  (.leaf 0x1 0x638f5145fa3b1703dc5ee) (.leaf 0xf468615943e091ad5df12329205e012b6e6706843986c3e8602efb3e25bdcb6e54397e9838504e2416896542cdd5b91df4dd61a
  0x309425e7a5faf68c31ca0803d9fcc43578ea5fe7d6679105503c2d25b567750b1f7fd59fc928e4d6e8e3e22a83dfaa345968fae48dda3de74bfcc) (.leaf 0x14e298ad478613d4f1e
  0xa6d17ad44404e05c96d484b9c19708a905d77e7e882db94ff9ebac4a6e5)) (.leaf 0x1078c21c40a6bf69d131a5d08b9bbde68ac4b8d6fa5e64338d349
  0x4c92e94dac76d51fced63b77d15fcf45e17450121ace773088c08b86e08f5e6d09031eef5d74205149c)) (.three (.leaf 0x1367cdf7d7ff3a37df1ebaa9e679f3c
  0x19f1bc755aa9a387fa6fcbfa84e53666dfe7085eda80921) (.leaf
  0x1267c2f49c1325dc83b4d5e9d6f2e48ba31b2c07efcc2a5d2b708b74304ef0be1a6369d90701061f84db8da481e7afbcf5d23c0725
  0x44fff184e694c2f7ed779b3d75cecfdeb40f7b3f0a790d4962200b4acbab77adb21d24837a3dab162de361efa358080d5124146) (.three (.leaf 0x8d33de
  0x74cf4bc7ce3f86fdd163b6909b2e4862f858) (.leaf 0x37d6b938e9f
  0x1eb77fd24392274efb5c986379ee48ddf14b437ea8520ac3160236876711e6c5dd66de152436f3040a3537036340436d822e3a) (.two (.leaf
  0x1eb439895a476e4ce14b240dd9e903652801ff809df2f33b1ba882561c1e723e991a73d086cff89811ee9758707625
  0x2511fabb5c6cbf1d12155dffc6733051eca997da0d3e12114c08a361cee2301366163e4839319d84bc122a2c5ec5b701) (.leaf
  0x17c59a2c6c1d0c613235eb3d89b0f9277bff38ae417e9c78fe91e521ac7e72a4cd382942924
  0x4557c3a1119c8a15d2aee470efb163712f63c93bb3ac6f81d94df74ab85b8218f4ad9eeb6676e40516a1b165c039182ffd0be0fc65c71741ec902d324d2ae7b64067a7a9e47766a)))))))))))))
  (.two (.two (.two (.three (.three (.leaf 0x1c75bfd 0x1c079c4a26c7c5dbef198) (.leaf 0x30378737408f
  0x11ff538a48005a5f3f9ce589f30ba84604d528d6b11658dbfc0903a196fcbf016f059d8cde4923d2) (.three (.leaf
  0x136e797d35b41d2e88a5912ca924ede92f3110102f6a568fedac6ef94ed24c131b5210f0186322824f4a3687e4f2d040dc63088c2b4424ecbf
  0x410c0e8c922c79c7f3f1778688a8fd57a9da36e938a4cf70f54d7267e6f8eeeb7fd0600ba712894b6fbb85af83db79dfa7b90cee) (.three (.leaf 0xfae78272b80fcb5bad2b33b1aba92f
  0x189a3fb99ea67292abc3ea5d278743000a1284539cbfc3d3704f6ad45c138191f79afdbbf87ac84b912685e82f207a9215f8f4d0c869) (.leaf 0x1137533f0e65446b361e7396d88
  0xc76fd936bec5a08a7747d9135f1858655054aff) (.two (.leaf 0x220484ce40017542baacf246dbf30bb7268cf1bb790be1e88d832386632e87e0681a
  0xf12c49a0b0e8097766d4ae248800daf65b2c8512b89a0a61d4fe8bb0e226799) (.leaf
  0x792793373ee247c71a4e2c296098ccdf58fac01093c93f4a73f6c27ffc4664bc6bfbf0601b1fb6b81b0bfdc0ec
  0x147e471109f243dfe3377168ce003f6b5e545399a4b478f7267a659face35e05ad))) (.three (.leaf 0x90af2cbc5fa1aea4e8ebce45f07b4a94171935058136caee
  0xa6404bd30dbfff3074f1b7a0fd8f26bb5721d3ce2c2e2ddf9f8372e982e57ac08dc084aa8a41f6a79792d7b21db9b1d9b901944c0ed03eda6c51463cd1faf7b065ab97e11cdb0) (.two (.two
  (.leaf 0xd6acc58976513344177c66a395efa3c
  0xbd9003d349989a5039d19e624d92872f843ba03187aaeec6acc8cbb71f0223cb583cf1896fb78ca3538b120976cd6b6a5a68acc892885f934911d4d6035f118695898605) (.leaf
  0xfa6f9e305af6063697a9b12ae6bf95
  0x11932be089bd65233676824aed22ab42f3b564178c458358a9a2f1ac8af270178e9e3171a5a31346cb3823d52fdee1a5966d63e48ce2f4b321e5b63eff25fdd156)) (.leaf
  0x15f9935cf485d64ac678301f6d354b319737f408d7a5a3532d3084
  0xd3166219ccf20f3bc18003be41a9356b5e6fff4de5d57117de2c16e1650412df639995b115d53673e0dff30e7710ac973f0f4ae8)) (.leaf 0x8a881af3
  0x2b1ae02d359713129764823f75e9b560)))) (.three (.two (.leaf 0xf3f47cbd9f6ddb1413c0aa9a756dd485cdbb3345389 0xd6c9eb9107f9b9bf3d87122417c6e0e07a7fab6) (.leaf
  0xbad8aeb20f74da46eda4e96e59f60f9b80e284d1c7b186f324
  0x32711c8891c11cf23e864a8c6e9d036dbdea083c34ca126bd74476a6bcc717edd0661327e6977a5943b37eb5423c197dec1798f8066)) (.leaf
  0x181e6c656ec736902b0f4eff7b291fa29ac019c3f6ed64e6b97b3786f2c 0xb460df7a80de42df664558aaa81f0eb1db73b7275dd7e86aba2d49f24c533) (.two (.leaf
  0x5a79789e59e5553d75880d6fbe0b0533543a503306e24ac1a31ce7f47b 0x82d074baf2c8f41ff8e841f760dcfa983c46b6419cc5960) (.leaf
  0x6abaf4556820fdf58bfc5826f77a4021b235c321bb42
  0xbf18a047d17ee00edd3f3b4d622ea62a199008ec5bf69a45e666a942734295d3f2d99f339f111ae4a5351a0960cb5b384ef45edda8a642bff050865cf8))) (.two (.three (.leaf
  0x1efc738da15b2eeabd568bf5d82caaf67a8e837d089a38d2de7a71e74a8e6f2
  0x35bad7894710a89dc885fad45935cbfa6f84a64ff604b0a7c480c5faacf1465693acd80aeceda1744eda59b4611b0faa85badbeac763d5343c789cc51fc7996e072696c61de0c) (.three (.leaf
  0xcf1688ad90cf7fe662284906bcfa24db5fdf3c12bfe5783d393db956c3d6903001b4475a09bde3c2e9e8793 0x798a0f29f1303a9404f6d3e74c48d556d92a8313ac22c) (.leaf
  0x22d5cfab980b59ecb5 0x2e6f6ca171bbd0ef37e948a9ac146c20c53b13158d6ff) (.leaf 0xa2818 0x9c3cec8c0958cf4eddd4)) (.two (.leaf
  0xa6d17abe5b5cd5c423d022ac2b634dc4418c9f683387e7a5adabb599902
  0x10d8a00dbde11167f1e1a9b30cd459b5f1faeba35cea96dfecb4a361ad84102ae55cf13026ff71db2519d1aadfdd31e98cdeaaf8) (.leaf
  0x25a9252787680f0504231637d3863c750a26c10fd33dc0f6cfd2a9155e3198390e366411e78aa0f26f1c8e6881b299adbe6bf21ce0b027d782fd4755d1a5d92bb8
  0x2e41bf94926bc91f0aa80194ff465decd29820a0a47edd2b55c99a50b3ab5017fc6d0cc73c39b79b681f747a2723b32fa146936d4099dc31e28ebd393896a71e4fdd7bf0bee5ff7e251a73a231eef3c182fc2d0da5fb84bb)))
  (.three (.three (.leaf 0xab01ea6b02a5 0x9e7534e1d6f1812db9088eda7606a5879abede45a6c72820c74f9cbca005) (.leaf 0x137bdc7da00141e2bab328828304845b8cf48fd4447c87f
  0x1242b29d4435d71de6f71eb290ecc32f67c31ff3c3242612a472) (.three (.leaf 0x1b8969f6d 0x2250069732d55006e0b2fd7f7969ab80a3ab754b519f4867a) (.leaf
  0xd6acc58abdc1151f5dd8f4f31663e68 0x959d0cb61c77e30547dc564c1603) (.leaf 0x24fee5ccc2e 0x2fe3755a2493084b519d7b92f5fcfce75613a003ae1b6d3))) (.leaf
  0x147241cd526e56
  0x29cb6ab32049f4be89bb6cd54e8ef274859f509c823c0ef993c352b199d452ed9916067f58b70653f10b84a55ddf0e2aa9bce1299cfd3890e95e6caade0235967f111ad45cc4988596496fe1840c761a851142b2f4749bc4eb52662e789a40329dbe824eaa6ed4816cf5d221717)
  (.three (.leaf 0x387d5daa 0xc3663ed46b8d1444a) (.leaf 0x75fe99e7eae2f08e353c 0x347202f37c53f35692993617a32b17cf413bb8d8226e760c0875dbef71ceb319584) (.leaf
  0x2b010ca4326ac3e4d793e90c279d92c2 0xada94ba5fd8eb7cbe0b78661be8ad9d3f2fb8a21bcef1a0fb7993a70ec4813660b58bf2f020801d47378c02ac154af))))) (.leaf
  0x6272f03646121606a6f79fc5e7255910971e40e24c42eeb3a62fdca3c3780dfbdae61218699504cbc4844a9f331897423b5b7f9c846372 0x20401bc490e3c62dd68c7e5db)) (.three (.leaf
  0x740156f586f94ef4202f6fe96b4c5c36dbd03e7d54b003f6862bd 0x1af2d1bc45112080dcc956e658e0f2909816e435ae730d76545a27b59fa7c820486cb7645eb8fbc255) (.leaf
  0x12d075818a2115c7e21886edf37954837 0x1339fbac8efa5577b0fcdcee7103b4da84976f8eee1faed2f984da9599e) (.two (.three (.leaf 0x2271a07a30d65cd85eb1c
  0x10e241fb73bb84c1c81fe7711b809f4b7ac56101cd51043823d7a19765) (.leaf 0x20537061195b32b77fffc9652d89596275c40362ad7fdc9b6a5d009c16620
  0xdff415635989a1eadab156183cb9d9a3c81d6760e063052e437293b5797dabe419d07dcade2ccefa31b184ff266cd75a7726bc3075276a110b5de56800482997b) (.leaf 0x10adbdf94d
  0xa1e3bb17eda5680e3727a7c135efdd3d1)) (.two (.leaf 0x93a9a0801ddbc 0x167da5e3a1d1af9a66ce54ec7f516733de8) (.three (.leaf 0x84024c6456f6eb0c8d3f13868d7e5bd54
  0x34b61960b96d15ba8b4611d40793) (.two (.leaf 0x113b81fafac1e0098ed354625af 0x453904a8cf3a91424c) (.leaf
  0x116f2f09d0760b0940f5feee508d409f6d1fb4ca450f8a462e3826c99e
  0x598037567f057360a006e8bbd878b114237b45fa3cead62b8781522d3c95f94976a718ca05cba6f6cb368a42f42c19996316b41f)) (.leaf 0x2271a07a30d65cd85eb1c
  0x165fd830072e60320f60355984ff458032d3ef741e9db0cca1d5d4297787d013b1fd144e59d67d92a700d7752fe5919d98e3a9eed55e68a57a2a73496c072c0bcf8b7ae5e570f19745ea2baa4cf1fc03aa16badaa07b3))))))
  (.two (.two (.three (.two (.three (.three (.leaf 0xa2818 0x9c3cec8c0958cf4eddd4) (.three (.leaf 0x21ff9e5e3439582b11f79f3
  0x16119942430e16d8e050aeab514622e358c5dc87b8c64c24ad465c4c31cb7aabd6ad76633c985986ae192) (.leaf 0xc93f0d4
  0xca3ff7cb39e7a9ad47be3fc768885538c8493dabf4898addb40283426fd381b9a11d8eec9f9) (.leaf 0x1ed846cfcf7c50df1166f77463f26ea
  0x492229c44999998859735eec5eb4a208549e4837cc7f37ed7e56242fa02b0f864869b1d1c2d47fc48264e)) (.leaf 0x261f76e67 0x34dd1c14d4a1728a749558283b1a1699)) (.leaf
  0x4fba1550fa 0x644b57665cef8e8bc00eabf18735efccdcdb35a27dacdfb1d17a252a75525b08958ac4a1) (.three (.leaf 0x36670195676851a5673741ef431b004be952fd7dc
  0x9e75c2363dca5ed02be3ff4fbc0241ed4bc2391d7d0c991f6a28da77ecdc) (.two (.leaf 0x36de22b97821e573835e8f2b5ec
  0x2051b9e6d23c89045a2e2f191ab0f4e98d7658a80347e291ffbd744ff8d8c539ebddc8a96bd281c9d1efe43210f607f8b680ae5509642) (.leaf 0x8476d5a4ad6efa1b1f05ed52ba76dde79d
  0x19594a9478d67ce92f7a0c7fe53a2602c0750471dd93ca82ee8425db3ac214ccbfd388e3e95113d6c5f3a0b91a0d688587639219a131bcd50c94f55411)) (.leaf 0xb63ba03a0
  0x7a369314b4672a0096e751ca6f56738a550c58953f02b7a23c9b2f314e34))) (.three (.three (.leaf
  0x125ae9f82d53ba457adf8bf23cade3bde78c6d625c8da146627876c9d761b37e38e5adca00
  0x4a2d346b2a456fc390e95ea1f352ff84361c57505ee858ace297a78d3ada38e3f1fdbf4d2cd96e1221e388d7e9f02f63bd0936aede377136d1df) (.leaf 0x1b8b62b3d
  0xb462d734a84e6bd84f86b5c6c984fe0dd774d125a0ee90a24573e705e2a78) (.leaf 0x25fee78040dc05efa3d244acb48282658baf8e7034faf1c94f1344f2ddcf133
  0x76514723b6ddd800e86cea14d5120a39bf71b473dddb6f2872)) (.three (.leaf 0x3b91be69e6e7d83 0x87e4f2950d27e27a4b06d8d1373d5f19e5f8715) (.leaf 0xa2818
  0x9c3cec8c0958cf4eddd4) (.three (.leaf 0x11e11131aa204b817fa1949829 0x133a381c1600cd652cf0c9f020ee66807ff6def4df3e35790d3d2273140) (.leaf
  0x326d3aa7b21aace363e555ded4633ae9b20c63d584c7bd9739300a66f8583 0x3f381797d6f584790b7ed514653db757c1e6c02df9e4a76f793fd277de2cb7) (.leaf
  0x12780e83831a2d96e665eb01 0x9428a09bfbe7680e0e6923ff28112c29528aaee62b5dd9c9c19b53c389c))) (.three (.leaf 0x1ccbeb0 0xee7a9ef435bd432cd9608cb) (.leaf
  0x1ead6ad02eac92d7eadf2a20 0x11c6033908912c0e2a6c4881facfddf8d389115a) (.leaf 0x5703c9a8 0x32e443211031092f7c6f8de95)))) (.two (.leaf 0x153c7
  0xc3e3722fa8ef1dc3bdcec) (.leaf 0x84719598022e8aa34672829979e9f181cd0df6387 0x66350847d7cb3f649264361a4f2e65a0f0554e39f2299eeaa516)) (.three (.leaf
  0x151ae77bb1ced768ff31dda1d561c8da0a7b8589eafcea8a36d60e4 0x21766a1073bed3d4ed004c95eca87b2473aa4fcf617eac6559f44) (.leaf 0x24e51cf9b46
  0x3d98eb12103a3a230deea5302559ae10970da622451343f11dfdc) (.two (.leaf 0x269537e0b 0xc79109324548919cdb92f7441a95fbcd9ef2e62069643eab4bc38cc8b7181faf0a5fae3553c)
  (.two (.leaf 0x1aad183c6affaefb6c0f6e84e44722f98f8446abc21 0xf33afb8a456ecf6267f5) (.leaf 0x6804e0b4b7801fe0d4807e74b2190ede610120b 0xf33afb8a456ecf6267f5)))))
  (.three (.two (.three (.leaf 0x7496133053 0x1b4d2fc2e8abce6f1eeb7dadd097d9412c087418cff9d5886aba38) (.two (.leaf 0xe8246b4dc9bb76d2633c2990cd92
  0x9c2ace7c9ba1c2ba50f2d66309cfe564af74729c91fe20d88fc3fc41a221990dec) (.leaf 0xaf5f207fc8a6678699ec9be6c4
  0x3dd99214f3dab145d974d3dadd8c7ab23a54a044e8c9d8d5c37d4c4e93c4f8f5558)) (.two (.leaf 0x628938eb7936d4c3e22fb804c451c90 0x4e302eb97ec5c2b6372b7deecfdc24b144253)
  (.leaf 0x535bd716f85d8f5a762f76448366ace257599dbba148e651a 0x49bc1a9983931a4b75ad73e01b4e8a89232e0382f09b888960f8680ff9e81700e8e0c2c1d5001025facd8))) (.leaf
  0xdb252227876d46a074c6d4700f0732e2493f540d3bd1b182eb02c9550745b6fb 0x411f109111fce7098be9d11182a222ead271c1)) (.three (.three (.leaf
  0x77b6560b9ead2cc01a4eb3097a7 0x6eaa230569a0dea6ded) (.leaf 0x10adbdf9e0 0x1229f02c34225e6517dc68659c7875967100fd) (.leaf 0x181d682899461efb9f2953ed2f508
  0x1679a16952f7a3968a4fb89c88ff0cb2159)) (.leaf 0x66c9685feb87e59b5bff1d881672ed91343871094ea6aae97c3293b9c4a404e3e628f0ed00f31
  0x123e75aa6f8104d3864e4d0e2be4969f33462809eba9cee4303c7922657eb24db30a25ffc08276bae3cf4d6a365902897077d0d705a9d9d511e3e6f1) (.three (.leaf
  0x175c93d2589afdce37e9adfbc2f 0x48e403260368fe2523ddc326a47ea542cf750e9d6fe) (.three (.three (.leaf 0x548d81484d
  0x29f42bc281d6f677c363b7ae27ae310b54f2f7b6bd6e86ca17b030fe0a455713f4bb5e867) (.leaf 0x2347f38fa4401bb8442b
  0x22be49734d5042ce99ade6dfbae7c57e38b9d6b3d3c115eb8e596b2828acba754518ef9badb5b574b909159f5ae68c8f66e3a31c7b5350b8bf67dc1c2dfb554066) (.leaf 0x7628fb3c77
  0x1d9a76e25c9f12993f041d0e464b88d3eab744843c)) (.two (.leaf 0xa49c2fee127c3d1a4fd
  0x20f21ce136a19a5b35923c7ffa3ab7db8ea15e907b1512230433044530fe27017f51e5f12f9cc5532f74) (.leaf 0xcd89ea9b6d2e52de4589c5be
  0x18a9046b56b68d07cdc6fc3737a92f38500a122500a1afe3b28f1a3051adad00c0a06996ced35fce3b0f710a943d0a676d1f2e5054b3)) (.leaf 0x24e7bf3bae5
  0x4bfa1102644ab4771373de66ad1a1a9b3ff058e90b6f8d5221df2941bd6aab33f8a077840e82f939022f22e8a30aea3)) (.three (.leaf 0x33142601a6d 0x10675bdfdd96cfb8f76cf63d)
  (.two (.leaf 0x2a3998976024f4e7679fee2 0xd944da27b11c6cf16cb2a66b5a7bddd2adc) (.leaf 0x41d0c2787c7837f101dea28bf13d4b07e3f4e5794b0a26
  0x7f66ea8d0efdffdfe3d884529a333648c1840d0b408f237f7a7941b6e99b2e2451d4f60462f17c6dcda307e24cee1227cd556130c1b96466205e650b88739e5fcce4f7016b5c8a8952b999f))
  (.leaf 0x15a58926a936ab9143a11 0x29f06467a555b59b58f985239fb76ec)))) (.three (.leaf 0x27636b357f1fe98e1f4829e540
  0x257cfe28c7e381e27459bcfce5b02c6d7dac3fac2fce1a11167) (.leaf 0x3b814aa5 0x12768641d7aa733b910e8c9581181135) (.three (.leaf 0x11ff07b58227e67dfb34ac0b6047ac708e
  0x4bf6e12254ac17d823f4873c03d575043ed13a1ebf3) (.leaf 0x9478e29de005c
  0x1961c8e931463dc1329f76c03c250d3277cb391346908ede44767ddd8d007172d313ceb6791d2dbbc3cfaf484) (.leaf 0xedffeb4f6a5d8e782105f43da6bb368ee43b14
  0x4c9988edf4d4d9d0d78c7b233f76304ad6e1dcf6241f5f41bb242d688ef4f5b00a7c88fbf2c36fdbf2d))))) (.two (.two (.leaf
  0x6794d0f74f1faae9aec503adcf7ac004295837af3f6ec7ddac73e0275021f314903d1db9eefc8f0ce75016cccf3b 0xfa26bb67c8c53d8abef7c69f6656ff2e14e210a05bb5e80acd58) (.three
  (.three (.two (.leaf 0x6e42fa4b0ec04d779fac5cf0437f462e70b47519ffbb3341a76cc 0x386b856fb7df3a81f74308e292d89ec2983a67ed3) (.leaf 0x269537e0b
  0x29bd08978780a243e8697628b076481e3d3f9b4f992b84a26e1)) (.leaf 0x7496133053 0x1b4d2fc2e8abce6f1eeb7dadd097d9412c087418cff9d5886aba38) (.leaf
  0x5dd90a722395cb6570a94e1228dd4687d677c05fdceff3ad8a0a4da13d3b2d0b95e9bf21dac540270b4cebde9640ce446f8070a78e00d7306ce1d9b558f5cee100f12f8803871ab7f82d7c72e3dd6e87f0dc5a9018eea6ea6
  0x736e677f2d0f426bd708b0f1de77467e247539b9551e0fbcbd1a26131e57fc012d24dc2b8a33107fc5f81903e2255797a68f241cd8381732f8af3c4375cd68914a4b8188b4299d00523231d93802adb7561517a492e39e943366398cf632f0d2aa71bbc29b848fb235c7ade7202a6288bf258cf8d2c8d0b615ceb2))
  (.three (.leaf 0x1c75bfd 0x9270e7640e86a667e07) (.leaf 0xa04619ae31ff57f6e3b2ca 0x1c82f382245104fa4326b305a98fc12d) (.leaf 0x33141577135
  0xaa5b5e30c1523d34243c3f370a3eea96a0e11984)) (.three (.two (.leaf 0x1eb3f9b8bc711392f244095a5f72ecedeaa341d4d51a2b45c55901
  0x52de61981167a498df37b74456e0d4a90795f0750ea5f4815fa3e252cc41fdaaeecc8) (.three (.three (.leaf 0x37d6b6dda63 0x87e4f5d7a3c4fd6a0e6f2f0ce2aeb4b41084c99) (.leaf
  0x74c0374ff2 0x63dc0ab3d1f69a7583132737cd5d749be49d4906577) (.leaf 0x3c3cec5056e5cf602e2aa6bec3ebd54d
  0x9513cf88d874bcff1d41d8c86e18b8061b231b9dc8aaced957171d1fbf01b0a90baae5ce4)) (.leaf 0x23c6d8500d4b8e73597f4cd5f4f09d
  0x23cbfcd4af0d802754969247f7f98fe2b0d7642aaf9d7bb60bb0a93e87bd9bc8578a5716c4d) (.leaf 0x3b85014795d360c06f9d49703fa3b5bc
  0x25e1c5c6644999b2932cbed70ba8ff928d1c2ca7565c6d559532b3611c34adabf))) (.leaf
  0xcf224ac4ab8c3fcbc5b5f906f68cca2144cddfa10c4ef2f0290c79aad5ca1e1a82b42e1fc21954c9baac3261124e1b2a52685b692a7436
  0x15accb2273573023ba3115735b16bf8f56c0323cdf0991b6712e4225d678364be5de3198275de5815feeeb35ddcc2d8662d5e201712562cbe1f3570b06000927d85e182) (.three (.leaf
  0x4b508069ae5ff7481f7d29d16ef336cd63fcc94b6bbb94dae3dd787622996eb17cad16f9d6782 0xa002f5a7970f4f9f7b425d099419716730c418532e49781a6858effd2e80bd9ca19d9f23aef)
  (.leaf 0x3305a46902ee13ccebe 0x5fa9a32097b224) (.leaf 0xead6f1633a5f9ed5b29d6fce9dbf 0xc4ec8ecad6dca836536d502ecba802940e7))))) (.three (.three (.three (.leaf
  0x7632bfec78 0x94f297a821b2cd0e61b1e3d948b3553f134831b3572e16e5154d3b8ff8ab92bcc31f3c67c) (.three (.leaf 0x74c0374ff2
  0x63dc0ab3d1f69a7583132737cd5d749be49d4906577) (.leaf 0x1a0d5123558215d29ee3f605888b3f4812b825770149bdd2e26bd394059
  0x987be45521f1e9f6ebe0521a381868f8d1b4c8393ca3cefa2510f814ba4f45fd8b6ef8c36e6318fe1cc4df6bb7532) (.leaf
  0x34db89b3c9a17abaaef5afcd0dc48917e6470f46ff9d5b92f33eb03527f7
  0x1fbb0ad492f79e2b096f1cd49434c131e6a6821755e7192f0d4d16ce1589d4f749aa98c235c524134da6c3020a1cfbbd7d8ab180)) (.leaf
  0x1074783c922fb2d4894e43bbd85775fb87175ee0f3f488ea405fc 0x2cdfee77a65f86940eda36d2f990c5c4d93)) (.leaf
  0x98ab541dd09f48a2be13eb92c49b84deb69cc98adc395628d2771a983c96accb3eee229e7dd21fdc2ed31
  0x7dc1932349bbc933c7671a1d2835564c95395437171a9723436696a1e2e1e7059ecefcab11209e3ee4d9dba7aa7a71901502890e66be21419dec762c1606ddf9e78aa0d7863570da14fcf8e)
  (.leaf 0xb15f5f4db33cf567f85b81aa3c71d3d584e701cfe7603a42486e36885e1c78c9cd 0x9d70587dd88f7f4c3065dc4e990e898e25a)) (.leaf 0xaf06196980be471a5c39bd8eac
  0x2e38b82668b4e837511a71caa) (.three (.leaf 0x7496133053 0x1b4d2fc2e8abce6f1eeb7dadd097d9412c087418cff9d5886aba38) (.three (.leaf
  0xf3ee82ce238c517e4b9729136b780e4b2e2ae3d4df0
  0x8bc928b67e150d603a669d278e9db1d5df7d209e6d6d09d6e28baa7dca44b06809fe06d38cdf4d4e9dbd2fd399b9e5bf8bc6f78c8daa61d1ee0d504286e22390aa97aa1cf) (.leaf 0x545ade2b25
  0xe5ace4e0e974a560093bd8e27a5e80ac58ada25684e2e9ffd5fb1104) (.three (.leaf 0x234d9d5657dec4d088a45848f8f4c1a0ac3
  0xc03140b13a071c010140b4f96f4b2ba74d16b66734b22527a1cfa327407c96c53f553f4662405349bb22b20da4c99337648f552a86a9) (.leaf 0xf72c3c1a2c853b481c37ad2036396379942
  0x4838e47175727a8beedf3bc42ec452eb25caacab7ce52d88ca8edceebbace3ef3c74fc84e1d8a4986e0c3328) (.leaf 0x2344c 0x87f1e13274eb45))) (.leaf
  0x38f540a680c726eff948f48ee7a781d3b1eb9081a3ed66daff5867d9c73936340bc1c67bd2419b1f2a1ac3126beca41fb0ce115f013fcc2bae0b7240c
  0xca5d9d8b059044f0ea48c287dcf160c0dfa0f4e5cf649dc4c58ab18a3ebcc3d7d847de0b0062264ce49c28a469bab83a3afc76d0a144068de62d2a9bea1e628923eca5f9d18ae0df6fcc08e6244d74ff13ab7cf396fa75b500140216edee60c983f2dcf0)))))))

theorem acceptedS : checkS rootS 0 1 = true := by decide +kernel

/-! ## The relative theorem -/

/-- Local form: `QS P B` at a (2;1,4) parent `B = 10 + 144 k` from `QS P c` at the seven-class parents
`c < 24583 B` and at the (2;1,4) parents `c < B`. -/
theorem local_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (prof : ∀ c, 0 < c → inS c = true → c < 24583*(10+144*k) → QS P c)
    (own : ∀ c, 0 < c → c % 144 = 10 → c < 10+144*k → QS P c) : QS P (10+144*k) :=
  checkS_sound hp rootS 0 1 k acceptedS (by decide) (Nat.mod_one k) ⟨prof, own⟩

/-- Row (2;1,4) from the seven rows (2;1,3) (2;2,4) (2;3,5) (3;0,3) (3;1,3) (3;1,4) (3;2,5). -/
theorem relative {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ c, 0 < c → (c%144 = 46 ∨ c%288 = 244 ∨ c%576 = 568 ∨ c%144 = 91 ∨ c%288 = 118 ∨
      c%288 = 82 ∨ c%576 = 460) → (P c ↔ P (9*c-1))) :
    ∀ k, P (10+144*k) ↔ P (9*(10+144*k)-1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    apply local_step hp k
    · intro c pc hc _
      apply h c pc
      simp only [inS, Bool.or_eq_true, beq_iff_eq] at hc
      omega
    · intro c _ hc hlt
      obtain ⟨j, rfl⟩ : ∃ j, c = 10 + 144*j := ⟨c/144, by omega⟩
      exact ih j (by omega)

#print axioms relative

end CollatzConjecture.TriplingProfile214Seven
