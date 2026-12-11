import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-! # Affine helper chains: a data-only certificate for multi-helper paths `B ~ … ~ 9B − 1`

A generic checker for the exact affine paths used on row 314, for example the three-Floor-gate
families of n-2b9ccfeae2 (`Row314MiddleThreeFloor`, `Row314MiddleThreeFloorB`). A path enters each
helper `C` on one arm (`C` or `9C − 1`) and leaves on the other, and consecutive arms meet as
affine forms at their own clocks. Once a `Chain` is checked by `decide +kernel`:

* `Chain.sound`: for every shortcut-invariant `P` and every `z`, if `P c ↔ P (9c − 1)` holds at
  every helper value `c = value h.form z`, then `P B ↔ P (9B − 1)` at `B = value caller z`;
* `Chain.pay`: the same from `TriplingAgreementBelowWith W P B`, given `W c < W B` at each helper;
* `Chain.Small` (decidable): every helper is `≡ 1 (mod 9)` and has smaller constant and no larger
  slope than the caller, so `0 < c < B` for every `z` (`Chain.small_values`).

`famA` and `famB` re-check the two families of n-2b9ccfeae2 in this format.
-/

namespace CollatzConjecture.AffineHelperChain
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

/-- One helper on the path: entered on the lower arm (`backwards = false`) or on the upper arm
(`backwards = true`) after `inClock` steps, and left on the other arm after `outClock` steps. -/
structure Hop where
  form : Form
  backwards : Bool
  inClock : ℕ
  outClock : ℕ

def Hop.entry (h : Hop) : Form :=
  endpoint (if h.backwards then upper h.form else h.form) h.inClock

def Hop.exit (h : Hop) : Form :=
  endpoint (if h.backwards then h.form else upper h.form) h.outClock

def Hop.Valid (h : Hop) : Prop :=
  0 < h.form.constant ∧ 2 ^ h.inClock ∣ h.form.slope ∧ 2 ^ h.outClock ∣ h.form.slope

instance (h : Hop) : Decidable h.Valid := by unfold Hop.Valid; infer_instance

def chainOK : Form → List Hop → Form → Bool
  | x, [], y => decide (x = y)
  | x, h :: hs, y => decide (x = h.entry) && chainOK h.exit hs y

/-- A path from the caller's lower arm (after `startClock` steps) to its upper arm (after
`endClock` steps) through the helpers `hops`. -/
structure Chain where
  caller : Form
  startClock : ℕ
  hops : List Hop
  endClock : ℕ

def Chain.Valid (C : Chain) : Prop :=
  0 < C.caller.constant ∧ 2 ^ C.startClock ∣ C.caller.slope ∧ 2 ^ C.endClock ∣ C.caller.slope ∧
    (C.hops.all fun h => decide h.Valid) = true ∧
    chainOK (endpoint C.caller C.startClock) C.hops (endpoint (upper C.caller) C.endClock) = true

instance (C : Chain) : Decidable C.Valid := by unfold Chain.Valid; infer_instance

theorem Hop.sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : Hop}
    (ok : h.Valid) (z : ℕ) (q : P (value h.form z) ↔ P (9 * value h.form z - 1)) :
    P (value h.entry z) ↔ P (value h.exit z) := by
  obtain ⟨pos, pin, pout⟩ := ok
  obtain ⟨lin, hin⟩ := endpoints_labels inv (k := z) pos pin
  obtain ⟨lout, hout⟩ := endpoints_labels inv (k := z) pos pout
  cases hb : h.backwards
  · simp only [Hop.entry, Hop.exit, hb]
    exact lin.symm.trans (q.trans hout)
  · simp only [Hop.entry, Hop.exit, hb]
    exact hin.symm.trans (q.symm.trans lout)

theorem chain_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    ∀ (hs : List Hop) (x y : Form), (hs.all fun h => decide h.Valid) = true →
      chainOK x hs y = true →
      (∀ h ∈ hs, P (value h.form z) ↔ P (9 * value h.form z - 1)) →
      (P (value x z) ↔ P (value y z)) := by
  intro hs
  induction hs with
  | nil =>
    intro x y _ path _
    have e : x = y := of_decide_eq_true path
    rw [e]
  | cons h hs ih =>
    intro x y valid path qs
    obtain ⟨v1, vrest⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨e1, prest⟩ := Bool.and_eq_true_iff.mp path
    have ex : x = h.entry := of_decide_eq_true e1
    rw [ex]
    exact (Hop.sound inv (of_decide_eq_true v1) z (qs h (by simp))).trans
      (ih _ _ vrest prest (fun h' hm => qs h' (by simp [hm])))

/-- **A checked chain transfers the helpers' comparisons to the caller.** -/
theorem Chain.sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {C : Chain}
    (valid : C.Valid) (z : ℕ)
    (qs : ∀ h ∈ C.hops, P (value h.form z) ↔ P (9 * value h.form z - 1)) :
    P (value C.caller z) ↔ P (9 * value C.caller z - 1) := by
  obtain ⟨pos, ps, pe, hv, path⟩ := valid
  obtain ⟨lo, -⟩ := endpoints_labels inv (k := z) pos ps
  obtain ⟨-, hi⟩ := endpoints_labels inv (k := z) pos pe
  exact lo.trans ((chain_sound inv z _ _ _ hv path qs).trans hi.symm)

/-- **Paying the caller from cheaper helpers** at any rank `W`. -/
theorem Chain.pay {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {C : Chain}
    (valid : C.Valid) (z : ℕ)
    (helpers : ∀ h ∈ C.hops, 0 < value h.form z ∧ value h.form z % 9 = 1 ∧
      W (value h.form z) < W (value C.caller z))
    (below : TriplingAgreementBelowWith W P (value C.caller z)) :
    P (value C.caller z) ↔ P (9 * value C.caller z - 1) :=
  Chain.sound inv valid z fun h hm =>
    let ⟨p, m, w⟩ := helpers h hm
    below _ p m w

/-- Decidable size facts: every helper has residue `1 mod 9`, a smaller constant and a slope
no larger than the caller's. -/
def Chain.Small (C : Chain) : Prop :=
  (C.hops.all fun h => decide (h.form.constant < C.caller.constant ∧
    h.form.slope ≤ C.caller.slope ∧ h.form.constant % 9 = 1 ∧ h.form.slope % 9 = 0)) = true

instance (C : Chain) : Decidable C.Small := by unfold Chain.Small; infer_instance

theorem Chain.small_values {C : Chain} (small : C.Small) (z : ℕ) :
    ∀ h ∈ C.hops, 0 < value h.form z ∧ value h.form z < value C.caller z ∧
      value h.form z % 9 = 1 := by
  intro h hm
  have e := of_decide_eq_true (List.all_eq_true.mp small h hm)
  obtain ⟨c, s, r, m⟩ := e
  refine ⟨?_, ?_, ?_⟩
  · unfold value; omega
  · unfold value
    exact Nat.add_lt_add_of_lt_of_le c (Nat.mul_le_mul_right z s)
  · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero m
    unfold value
    rw [hu, Nat.mul_assoc, Nat.add_mul_mod_self_left, r]

/-- With `Small`, it suffices that `W` is below the caller at helper values. -/
theorem Chain.pay_small {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {C : Chain} (valid : C.Valid) (small : C.Small) (z : ℕ)
    (cheap : ∀ h ∈ C.hops, W (value h.form z) < W (value C.caller z))
    (below : TriplingAgreementBelowWith W P (value C.caller z)) :
    P (value C.caller z) ↔ P (9 * value C.caller z - 1) :=
  Chain.pay inv valid z (fun h hm =>
    let ⟨p, _, m⟩ := Chain.small_values small z h hm
    ⟨p, m, cheap h hm⟩) below

/-! ## The two families of n-2b9ccfeae2 in chain form -/

/-- Family A: `B ~ U C1 | C1 ~ C2 | U C2 ~ C3 | U C3 ~ U B`. -/
def famA : Chain :=
  ⟨⟨28835599639124530, 2^466*3^8⟩, 137,
    [⟨⟨50456678194, 2^451*3^2⟩, true, 122, 206⟩,
     ⟨⟨3593431470898, 2^458*3^13⟩, false, 213, 247⟩,
     ⟨⟨159251309362, 2^401*3^49⟩, false, 190, 401⟩], 466⟩

/-- Family B: `B ~ C1 | U C1 ~ U C2 | C2 ~ U C3 | C3 ~ U B`. -/
def famB : Chain :=
  ⟨⟨29212653505692466, 2^466*3^8⟩, 466,
    [⟨⟨50456678194, 2^296*3^115⟩, false, 296, 150⟩,
     ⟨⟨3593431470898, 2^393*3^54⟩, true, 247, 163⟩,
     ⟨⟨7613520859954, 2^467*3^3⟩, true, 237, 131⟩], 130⟩

theorem famA_valid : famA.Valid := by decide +kernel
theorem famA_small : famA.Small := by decide +kernel
theorem famB_valid : famB.Valid := by decide +kernel
theorem famB_small : famB.Small := by decide +kernel

end CollatzConjecture.AffineHelperChain
