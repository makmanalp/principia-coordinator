import Mathlib
import Collatz.Community.Ledger.TriplingClockTwoNineReduction

/-! # Profile (2;1,4) from the eight other M9 profiles: the certificate checker

Write `Q P c` for `P c ↔ P (9 c - 1)`. The target parents are `B = 10 + 144 k`; one shortcut step sends `B`
to `u = 5 + 72 k` and three send `9 B - 1` to `v = 101 + 1458 k`, so `Q P B` is the (2;1,4) comparison
`P u ↔ P v` (`target_iff`).

A certificate is a residue tree over `k` (`Cert`). Each leaf, at the class `k ≡ a (mod s)`, carries a tier and
the indices (into a word table `look`) of two packed words in the letters of `TriplingTowerForkRoute` (D H O I G R). At `k = a` both starts reach 1 by
plain iteration (`toOne`). For `k = a + s + s t` the words take `u` and `v` to one affine form; every gate `c`
they use is accepted by `gateOK`:

* every value of `c` lies in the eight other M9 profile classes `inU` or in the target class `10 mod 144`;
* `c < K B` with `K = 17261`;
* if some value of `c` is a target parent, every target parameter it can have lies in a tree leaf of a smaller
  tier, or of a tier at most the leaf's and then `c < B` (`maxTier` bounds the tiers on a whole coset).

`check_sound`: an accepted tree gives `Q P B` at every target parent from `Q P` at the profile-class helpers below
`K B` and at the target helpers smaller in the order (tier, parent). Credit: certificate and Python/JavaScript
verifiers by the author of `Collatz_Profile_214_Certificate.zip` (A reduction of Collatz profile (2; 1, 4)). -/

namespace CollatzConjecture.TriplingProfile214
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- The comparison at a parent. -/
def Q (P : ℕ → Prop) (c : ℕ) : Prop := P c ↔ P (9*c-1)

/-- The helper bound of the certificate. -/
def K : ℕ := 17261

/-! ## The target comparison -/

theorem target_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    Q P (10+144*k) ↔ (P (5+72*k) ↔ P (101+1458*k)) := by
  have e0 : Even (10+144*k) := ⟨5+72*k, by ring⟩
  have s0 : shortcutStep (10+144*k) = 5+72*k := by rw [shortcutStep, if_pos e0]; omega
  have o1 : ¬Even (89+1296*k) := by rw [Nat.not_even_iff_odd]; exact ⟨44+648*k, by ring⟩
  have s1 : shortcutStep (89+1296*k) = 134+1944*k := by rw [shortcutStep, if_neg o1]; omega
  have e2 : Even (134+1944*k) := ⟨67+972*k, by ring⟩
  have s2 : shortcutStep (134+1944*k) = 67+972*k := by rw [shortcutStep, if_pos e2]; omega
  have o3 : ¬Even (67+972*k) := by rw [Nat.not_even_iff_odd]; exact ⟨33+486*k, by ring⟩
  have s3 : shortcutStep (67+972*k) = 101+1458*k := by rw [shortcutStep, if_neg o3]; omega
  have hb : P (10+144*k) ↔ P (5+72*k) := s0 ▸ hp _
  have hv : P (9*(10+144*k)-1) ↔ P (101+1458*k) := by
    rw [show 9*(10+144*k)-1 = 89+1296*k by omega]
    exact (s1 ▸ hp _).trans ((s2 ▸ hp _).trans (s3 ▸ hp _))
  unfold Q
  rw [hb, hv]

/-! ## Base cases: plain iteration to 1 -/

def stepN (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3*n+1)/2

theorem stepN_eq (n : ℕ) : stepN n = shortcutStep n := by
  unfold stepN shortcutStep
  by_cases h : n % 2 = 0
  · rw [if_pos h, if_pos (Nat.even_iff.mpr h)]
  · rw [if_neg h, if_neg (fun e => h (Nat.even_iff.mp e))]

def toOne : ℕ → ℕ → Bool
  | 0, n => n == 1
  | f+1, n => n == 1 || toOne f (stepN n)

theorem toOne_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ f n, toOne f n = true → (P n ↔ P 1)
  | 0, n, h => by
    have : n = 1 := by simpa [toOne] using h
    rw [this]
  | f+1, n, h => by
    simp only [toOne, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · rw [h]
    · exact (stepN_eq n ▸ hp n).trans (toOne_sound hp f _ h)

/-! ## Packed words -/

/-- Base-7 digits, least significant first; the digit `d + 1` stands for the letter `d`. -/
def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n = 0 then [] else (n % 7 - 1) :: unpack f (n / 7)

/-! ## The residue tree and its tiers -/

inductive Cert where
  | leaf (tier l r : ℕ)
  | two (x y : Cert)
  | three (x y z : Cert)

/-- Compact data constructors: a leaf packs tier + 8 (left word index) + 32768 (right word index). -/
def L (n : ℕ) : Cert := .leaf (n % 8) (n / 8 % 4096) (n / 32768)
abbrev T (x y : Cert) : Cert := .two x y
abbrev H (x y z : Cert) : Cert := .three x y z

/-- The tier of the leaf containing `k`, in a node of stride `s` that contains `k`. -/
def tierAt : Cert → ℕ → ℕ → ℕ
  | .leaf t _ _, _, _ => t
  | .two x y, s, k => if (k / s) % 2 = 0 then tierAt x (2*s) k else tierAt y (2*s) k
  | .three x y z, s, k =>
      if (k / s) % 3 = 0 then tierAt x (3*s) k
      else if (k / s) % 3 = 1 then tierAt y (3*s) k else tierAt z (3*s) k

/-- The largest tier of a leaf of the node `a mod s` that meets the coset `y mod e`. -/
def maxTier : Cert → ℕ → ℕ → ℕ → ℕ → ℕ
  | .leaf t _ _, a, s, y, e => if a % Nat.gcd s e = y % Nat.gcd s e then t else 0
  | .two x z, a, s, y, e =>
      if a % Nat.gcd s e = y % Nat.gcd s e then
        max (maxTier x a (2*s) y e) (maxTier z (a+s) (2*s) y e) else 0
  | .three x z w, a, s, y, e =>
      if a % Nat.gcd s e = y % Nat.gcd s e then
        max (max (maxTier x a (3*s) y e) (maxTier z (a+s) (3*s) y e)) (maxTier w (a+2*s) (3*s) y e)
      else 0

private theorem meets {a s y e k : ℕ} (hk : k % s = a) (hy : k % e = y % e) :
    a % Nat.gcd s e = y % Nat.gcd s e := by
  have h1 : k % Nat.gcd s e = a % Nat.gcd s e := by
    rw [← hk, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left s e)]
  have h2 : k % Nat.gcd s e = y % Nat.gcd s e := by
    rw [← Nat.mod_mod_of_dvd k (Nat.gcd_dvd_right s e), hy, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right s e)]
  rw [← h1, h2]

/-- Children of a node: `k mod p s` from `k mod s` and the digit `(k / s) mod p`. -/
private theorem child {k s a p : ℕ} (hk : k % s = a) :
    k % (p*s) = a + s * ((k / s) % p) := by
  rw [Nat.mul_comm p s, Nat.mod_mul, hk]

theorem maxTier_sound : ∀ (t : Cert) (a s y e k : ℕ), k % s = a → k % e = y % e →
    tierAt t s k ≤ maxTier t a s y e
  | .leaf ℓ _ _, a, s, y, e, k, hk, hy => by
    simp [tierAt, maxTier, meets hk hy]
  | .two x z, a, s, y, e, k, hk, hy => by
    have c := child (p := 2) hk
    simp only [tierAt, maxTier, if_pos (meets hk hy)]
    split_ifs with h
    · exact (maxTier_sound x a (2*s) y e k (by rw [c, h]; simp) hy).trans (le_max_left _ _)
    · have h1 : (k / s) % 2 = 1 := by omega
      exact (maxTier_sound z (a+s) (2*s) y e k (by rw [c, h1]; ring) hy).trans (le_max_right _ _)
  | .three x z w, a, s, y, e, k, hk, hy => by
    have c := child (p := 3) hk
    simp only [tierAt, maxTier, if_pos (meets hk hy)]
    split_ifs with h h'
    · exact (maxTier_sound x a (3*s) y e k (by rw [c, h]; simp) hy).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · exact (maxTier_sound z (a+s) (3*s) y e k (by rw [c, h']; ring) hy).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · have h2 : (k / s) % 3 = 2 := by omega
      exact (maxTier_sound w (a+2*s) (3*s) y e k (by rw [c, h2]; ring) hy).trans (le_max_right _ _)

/-! ## Gates -/

/-- The parents of the eight other M9 profiles: (2;1,3) (2;2,4) (2;2,5) (2;3,5) (3;0,3) (3;1,3) (3;1,4) (3;2,5). -/
def inU (n : ℕ) : Bool :=
  n%144 == 46 || n%288 == 244 || n%288 == 28 || n%576 == 568 ||
  n%144 == 91 || n%288 == 118 || n%288 == 82 || n%576 == 460

def inUF (n : ℕ) : Bool := inU n || n%144 == 10

theorem inUF_mod (n : ℕ) : inUF (n % 576) = inUF n := by
  simp only [inUF, inU, Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576),
    Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod]

/-- Every value of `a + s t` lies in the eight classes or the target class. -/
def resOK (a s : ℕ) : Bool :=
  (List.range (576 / Nat.gcd s 576)).all fun i => inUF (a + Nat.gcd s 576 * i)

theorem resOK_sound {a s : ℕ} (h : resOK a s = true) (t : ℕ) : inUF (a + s*t) = true := by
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
  rw [← inUF_mod] at hi ⊢
  rw [key, show a + (576*(s'*t/m') + g*(s'*t%m')) = (a + g*(s'*t%m')) + 576*(s'*t/m') by ring,
    Nat.add_mul_mod_self_left]
  exact hi

/-- The first parameter `j < 144 / gcd s 144` with `a + s j ≡ 10 (mod 144)`. -/
def firstF (a s : ℕ) : Option ℕ :=
  (List.range (144 / Nat.gcd s 144)).find? fun j => (a + s*j) % 144 == 10

private theorem mod_144_period (a s t : ℕ) :
    (a + s*t) % 144 = (a + s*(t % (144 / Nat.gcd s 144))) % 144 := by
  have gpos : 0 < Nat.gcd s 144 := Nat.gcd_pos_of_pos_right _ (by decide)
  obtain ⟨s', hs⟩ := Nat.gcd_dvd_left s 144
  obtain ⟨m', hm⟩ := Nat.gcd_dvd_right s 144
  set g := Nat.gcd s 144 with hg
  have hm' : 144 / g = m' := by
    conv_lhs => rw [hm]
    exact Nat.mul_div_cancel_left _ gpos
  rw [hm']
  have key : s*t = s*(t % m') + 144 * (s' * (t / m')) := by
    conv_lhs => rw [← Nat.div_add_mod t m']
    conv_rhs => rw [hm]
    rw [Nat.mul_add, hs]; ring
  rw [key, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

theorem firstF_none {a s : ℕ} (h : firstF a s = none) (t : ℕ) : (a + s*t) % 144 ≠ 10 := by
  intro ht
  have gpos : 0 < Nat.gcd s 144 := Nat.gcd_pos_of_pos_right _ (by decide)
  have mpos : 0 < 144 / Nat.gcd s 144 := Nat.div_pos (Nat.gcd_le_right _ (by decide)) gpos
  have := List.find?_eq_none.mp h (t % (144 / Nat.gcd s 144)) (List.mem_range.mpr (Nat.mod_lt _ mpos))
  rw [mod_144_period] at ht
  simp [ht] at this

/-- Two target values of one affine form have target parameters in one coset of `s / gcd s 144`. -/
theorem coset {a s j t : ℕ} (hj : (a + s*j) % 144 = 10) (ht : (a + s*t) % 144 = 10) :
    (a + s*t) / 144 % (s / Nat.gcd s 144) = (a + s*j) / 144 % (s / Nat.gcd s 144) := by
  set g := Nat.gcd s 144 with hg
  have gpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by decide)
  obtain ⟨s', hs⟩ := Nat.gcd_dvd_left s 144
  obtain ⟨m', hm⟩ := Nat.gcd_dvd_right s 144
  rw [← hg] at hs hm
  have hs' : s / g = s' := by rw [hs, Nat.mul_div_cancel_left _ gpos]
  have cop : Nat.Coprime s' m' := by
    have := Nat.coprime_div_gcd_div_gcd (m := s) (n := 144) gpos
    rwa [← hg, hs', show 144 / g = m' by rw [hm, Nat.mul_div_cancel_left _ gpos]] at this
  rw [hs']
  set x := (a + s*t) / 144
  set y := (a + s*j) / 144
  have ex : a + s*t = 144*x + 10 := by have := Nat.div_add_mod (a + s*t) 144; omega
  have ey : a + s*j = 144*y + 10 := by have := Nat.div_add_mod (a + s*j) 144; omega
  -- 144 (x - y) = s (t - j) over ℤ, so m' (x - y) = s' (t - j) and s' ∣ x - y
  have key : (m' : ℤ) * ((x : ℤ) - y) = (s' : ℤ) * ((t : ℤ) - j) := by
    have e : (144 : ℤ) * ((x : ℤ) - y) = (s : ℤ) * ((t : ℤ) - j) := by
      have ex' : ((a : ℤ) + s*t) = 144*x + 10 := by exact_mod_cast ex
      have ey' : ((a : ℤ) + s*j) = 144*y + 10 := by exact_mod_cast ey
      linear_combination ex'.symm - ey'.symm
    have gz : (g : ℤ) ≠ 0 := by exact_mod_cast gpos.ne'
    apply mul_left_cancel₀ gz
    have hs'' : (s : ℤ) = g * s' := by exact_mod_cast hs
    have hm'' : (144 : ℤ) = g * m' := by exact_mod_cast hm
    rw [← mul_assoc, ← hm'', e, hs'', mul_assoc]
  have dvd : (s' : ℤ) ∣ (x : ℤ) - y := by
    have h2 : (s' : ℤ) ∣ (m' : ℤ) * ((x : ℤ) - y) := ⟨(t : ℤ) - j, key⟩
    have h1 : IsCoprime (s' : ℤ) (m' : ℤ) := Nat.isCoprime_iff_coprime.mpr cop
    exact h1.dvd_of_dvd_mul_left h2
  have h : x ≡ y [MOD s'] := Nat.modEq_iff_dvd.mpr (by rw [← neg_sub]; exact dvd_neg.mpr dvd)
  exact h

/-- A gate: profile-class or target values only, below `K B`, and every possible target parameter earlier. -/
def fOK (root : Cert) (ℓ pa ps a s : ℕ) : Bool :=
  match firstF a s with
  | none => true
  | some j =>
    let m := maxTier root 0 1 ((a + s*j) / 144) (s / Nat.gcd s 144)
    decide (m < ℓ) || (decide (m ≤ ℓ) && decide (a < pa) && decide (s ≤ ps))

def gateOK (root : Cert) (ℓ pa ps : ℕ) (x : Form) : Bool :=
  resOK x.1 x.2 && decide (x.1 < K*pa) && decide (x.2 ≤ K*ps) && fOK root ℓ pa ps x.1 x.2

/-- What a leaf of tier `ℓ` at the target parent `B` may use. -/
structure Hyps (P : ℕ → Prop) (root : Cert) (ℓ B : ℕ) : Prop where
  prof : ∀ c, 0 < c → c % 9 = 1 → inU c = true → c < K*B → Q P c
  target : ∀ c, 0 < c → c % 144 = 10 → c < K*B →
    (tierAt root 1 (c/144) < ℓ ∨ (tierAt root 1 (c/144) ≤ ℓ ∧ c < B)) → Q P c

theorem gate_sound {P : ℕ → Prop} {root : Cert} {ℓ pa ps t : ℕ} (H : Hyps P root ℓ (pa + ps*t))
    (x : Form) (pos : 0 < value x t) (adm : value x t % 9 = 1) (ok : gateOK root ℓ pa ps x = true) :
    Q P (value x t) := by
  obtain ⟨a, s⟩ := x
  simp only [gateOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨res, ka⟩, ks⟩, f⟩ := ok
  change 0 < a + s*t at pos
  change (a + s*t) % 9 = 1 at adm
  change Q P (a + s*t)
  have bound : a + s*t < K*(pa + ps*t) := by
    have : s*t ≤ K*ps*t := Nat.mul_le_mul_right t ks
    nlinarith
  by_cases hF : (a + s*t) % 144 = 10
  · apply H.target _ pos hF bound
    unfold fOK at f
    cases hj : firstF a s with
    | none => exact absurd hF (firstF_none hj t)
    | some j =>
      rw [hj] at f
      have hjm : (a + s*j) % 144 = 10 := by
        have := List.find?_some hj
        simpa using this
      have le := maxTier_sound root 0 1 ((a + s*j) / 144) (s / Nat.gcd s 144) ((a + s*t) / 144)
        (Nat.mod_one _) (coset hjm hF)
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at f
      rcases f with f | ⟨⟨f1, f2⟩, f3⟩
      · exact Or.inl (le.trans_lt f)
      · refine Or.inr ⟨le.trans f1, ?_⟩
        have : s*t ≤ ps*t := Nat.mul_le_mul_right t f3
        omega
  · have hu : inU (a + s*t) = true := by
      have := resOK_sound res t
      simpa [inUF, hF] using this
    exact H.prof _ pos adm hu bound

/-! ## Leaves and the tree -/

def leafOK (root : Cert) (look : ℕ → ℕ) (ℓ a s l r : ℕ) : Bool :=
  toOne 400 (5+72*a) && toOne 400 (101+1458*a) &&
  (match follow (gateOK root ℓ (10+144*(a+s)) (144*s)) (5+72*(a+s), 72*s) (unpack 64 (look l)),
         follow (gateOK root ℓ (10+144*(a+s)) (144*s)) (101+1458*(a+s), 1458*s) (unpack 64 (look r)) with
   | some x, some y => decide (x = y)
   | _, _ => false)

def check (root : Cert) (look : ℕ → ℕ) : Cert → ℕ → ℕ → Bool
  | .leaf ℓ l r, a, s => leafOK root look ℓ a s l r
  | .two x y, a, s => check root look x a (2*s) && check root look y (a+s) (2*s)
  | .three x y z, a, s =>
      check root look x a (3*s) && check root look y (a+s) (3*s) && check root look z (a+2*s) (3*s)

theorem leaf_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {root : Cert} {look : ℕ → ℕ} {ℓ a s l r k : ℕ}
    (h : leafOK root look ℓ a s l r = true) (spos : 0 < s) (hk : k % s = a)
    (H : Hyps P root ℓ (10+144*k)) : Q P (10+144*k) := by
  rw [target_iff hp]
  simp only [leafOK, Bool.and_eq_true] at h
  obtain ⟨⟨b1, b2⟩, w⟩ := h
  have ak : a ≤ k := hk ▸ Nat.mod_le k s
  have ek : k = a + s*(k/s) := by have := Nat.div_add_mod k s; rw [hk] at this; linarith
  rcases Nat.eq_zero_or_pos (k/s) with q0 | qpos
  · rw [q0, Nat.mul_zero, Nat.add_zero] at ek
    rw [ek]
    exact (toOne_sound hp _ _ b1).trans (toOne_sound hp _ _ b2).symm
  · set t := k/s - 1
    have hq : k/s = t+1 := by simp only [t]; omega
    have ekt : k = a + s + s*t := by
      calc k = a + s*(k/s) := ek
        _ = a + s + s*t := by rw [hq]; ring
    have Ht : Hyps P root ℓ (10+144*(a+s) + 144*s*t) := by
      have e : 10+144*(a+s) + 144*s*t = 10+144*k := by rw [ekt]; ring
      rw [e]; exact H
    have gate : ∀ c : Form, 0 < value c t → value c t % 9 = 1 →
        gateOK root ℓ (10+144*(a+s)) (144*s) c = true → (P (value c t) ↔ P (9*value c t-1)) :=
      fun c pc ac ok => gate_sound Ht c pc ac ok
    split at w
    · rename_i x y hx hy
      have ex : x = y := of_decide_eq_true w
      have lu := walk_label hp gate _ _ _ hx
      have lv := walk_label hp gate _ _ _ hy
      have vu : value (5+72*(a+s), 72*s) t = 5+72*k := by
        simp only [value]; rw [ekt]; ring
      have vv : value (101+1458*(a+s), 1458*s) t = 101+1458*k := by
        simp only [value]; rw [ekt]; ring
      rw [vu] at lu
      rw [vv, ← ex] at lv
      exact lu.trans lv.symm
    · exact absurd w (by simp)

/-- An accepted subtree gives the comparison at every target parent of its class. -/
theorem check_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (root : Cert) (look : ℕ → ℕ) :
    ∀ (c : Cert) (a s k : ℕ), check root look c a s = true → 0 < s → k % s = a →
      Hyps P root (tierAt c s k) (10+144*k) → Q P (10+144*k)
  | .leaf ℓ l r, a, s, k, h, spos, hk, H => leaf_sound hp h spos hk H
  | .two x y, a, s, k, h, spos, hk, H => by
    simp only [check, Bool.and_eq_true] at h
    have c := child (p := 2) hk
    simp only [tierAt] at H
    split_ifs at H with e
    · exact check_sound hp root look x a (2*s) k h.1 (by omega) (by rw [c, e]; simp) H
    · have e1 : (k / s) % 2 = 1 := by omega
      exact check_sound hp root look y (a+s) (2*s) k h.2 (by omega) (by rw [c, e1]; ring) H
  | .three x y z, a, s, k, h, spos, hk, H => by
    simp only [check, Bool.and_eq_true] at h
    have c := child (p := 3) hk
    simp only [tierAt] at H
    split_ifs at H with e e'
    · exact check_sound hp root look x a (3*s) k h.1.1 (by omega) (by rw [c, e]; simp) H
    · exact check_sound hp root look y (a+s) (3*s) k h.1.2 (by omega) (by rw [c, e']; ring) H
    · have e2 : (k / s) % 3 = 2 := by omega
      exact check_sound hp root look z (a+2*s) (3*s) k h.2 (by omega) (by rw [c, e2]; ring) H

theorem two {root x y : Cert} {look : ℕ → ℕ} {a s : ℕ} (hx : check root look x a (2*s) = true)
    (hy : check root look y (a+s) (2*s) = true) : check root look (.two x y) a s = true := by
  simp only [check, Bool.and_eq_true]; exact ⟨hx, hy⟩

theorem three {root x y z : Cert} {look : ℕ → ℕ} {a s : ℕ} (hx : check root look x a (3*s) = true)
    (hy : check root look y (a+s) (3*s) = true) (hz : check root look z (a+2*s) (3*s) = true) :
    check root look (.three x y z) a s = true := by
  simp only [check, Bool.and_eq_true]; exact ⟨⟨hx, hy⟩, hz⟩

#print axioms check_sound

end CollatzConjecture.TriplingProfile214
