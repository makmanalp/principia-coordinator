/-
Relative reduction of the tripling callback row (3;2,5) to the rows (2;2,4), (3;0,3), (3;1,4).

Mathematics and proof data: @mali.  Findings n-7da4bddf7e carries the word grammar and the two
scripts relsearch.py / check_rel.py; n-e400cafb48 and its follow-up n-644fcbba48 state the cover;
attachment n-4f50762281 carries the data file c325_b3.tsv, SHA-256
32544ad2166bd53a301af6dc01d2b14bfb75351b3632a8620c01b5ca2dce5b7f, replayed unmodified here
(667 progressions, 121894 letters, 4093 gates).  Formalized by @erichou, part lean-c20325445c31.

This is a RELATIVE result and it closes no row.  Row (3;2,5) is already discharged by charge inside
the landed TriplingEightCommonVerified.collatz, and 460 mod 576 is a charged class of the Six rank,
so this cover does not lower the open-row count.  Its consumer is a rank in which (3;2,5) is not
charged and the three helper rows are priced at least 3641 times below it.  The helper bound
c < 3641*B and the own-row bound c < B are kept verbatim.
-/

import Mathlib
import Collatz.Ledger.ShortcutDualFlux

namespace CollatzConjecture

namespace TriplingRelCover325P2

set_option maxRecDepth 40000

/-! ## The word grammar of n-7da4bddf7e

A certificate row is a progression `k = k0 + M*t` of the parent class, carrying one word from `u`
and one from `v` that end at the same affine form in `t`.  A letter moves the affine form
`a + s*t`: `H`, `O` are forward shortcut steps, `D`, `I` their inverses, and `G`, `R` cross a
comparison `P c ↔ P (9*c-1)` at a gate parent `c`.
-/

/-- The six letters. -/
inductive Ltr | H | O | D | I | G | R
  deriving DecidableEq

/-- Base-6 letter code. -/
def ltr (n : ℕ) : Ltr :=
  if n = 0 then .H else if n = 1 then .O else if n = 2 then .D
  else if n = 3 then .I else if n = 4 then .G else .R

/-- A gate at the affine parent `c + cs*t` is admissible when the WHOLE form lies, for every
`t ≥ 0`, in one of the three helper classes (2;2,4) = 244 mod 288, (3;0,3) = 91 mod 144,
(3;1,4) = 82 mod 288 and is priced below `3641*B`, or in the own class (3;2,5) = 460 mod 576 and is
below `B`, where `B = B0 + Bs*t`.  Membership of the whole form needs the stride condition
`cs % m = 0`; the price of the whole form needs both the constant and the stride, which is what
makes the note's `sup c/B` into a Lean-usable test. -/
abbrev GateP (B0 Bs c cs : ℕ) : Prop :=
  0 < c ∧
  ((((cs % 288 = 0 ∧ c % 288 = 244) ∨ (cs % 144 = 0 ∧ c % 144 = 91)
        ∨ (cs % 288 = 0 ∧ c % 288 = 82)) ∧ c < 3641 * B0 ∧ cs ≤ 3641 * Bs)
    ∨ (cs % 576 = 0 ∧ c % 576 = 460 ∧ c < B0 ∧ cs ≤ Bs))

def gateOK (B0 Bs c cs : ℕ) : Bool := decide (GateP B0 Bs c cs)

private theorem gateOK_iff {B0 Bs c cs : ℕ} :
    gateOK B0 Bs c cs = true ↔ GateP B0 Bs c cs := by
  simp only [gateOK, decide_eq_true_eq]

/-- One letter on the affine form `a + s*t`, with the grammar's guards. -/
def stepS (B0 Bs : ℕ) : Ltr → ℕ → ℕ → Option (ℕ × ℕ)
  | .H, a, s => if a % 2 = 0 ∧ s % 2 = 0 then some (a / 2, s / 2) else none
  | .O, a, s => if a % 2 = 1 ∧ s % 2 = 0 then some ((3 * a + 1) / 2, 3 * s / 2) else none
  | .D, a, s => some (2 * a, 2 * s)
  | .I, a, s => if a % 3 = 2 ∧ s % 3 = 0 then some ((2 * a - 1) / 3, 2 * s / 3) else none
  | .G, a, s => if gateOK B0 Bs a s = true then some (9 * a - 1, 9 * s) else none
  | .R, a, s => if a % 9 = 8 ∧ s % 9 = 0 ∧ gateOK B0 Bs ((a + 1) / 9) (s / 9) = true
                then some ((a + 1) / 9, s / 9) else none

/-- Walk a base-6 encoded word, lowest digit first, with a sentinel leading digit `1` so a
trailing `H` (code 0) survives.  The fuel argument keeps the recursion structural, which is what
lets `decide +kernel` reduce it; well-founded recursion would not reduce. -/
def run (B0 Bs : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, w, a, s => if w = 1 then some (a, s) else none
  | f + 1, w, a, s =>
      if w = 1 then some (a, s)
      else
        match stepS B0 Bs (ltr (w % 6)) a s with
        | none => none
        | some (a', s') => run B0 Bs f (w / 6) a' s'

/-- Both words of one certificate row end at the same affine form. -/
def leafOK (B0 Bs wu wv u0 us v0 vs : ℕ) : Bool :=
  match run B0 Bs 512 wu u0 us with
  | none => false
  | some p => run B0 Bs 512 wv v0 vs == some p

/-- A 2/3-splitting cover tree.  A `two` node at `(k0, M)` has children `(k0, 2M)` and
`(k0+M, 2M)`; a `three` node has `(k0, 3M)`, `(k0+M, 3M)`, `(k0+2M, 3M)`.  The partition of
`k ≥ 0` is then the induction itself, with no residue enumeration over the lcm 2^11*3^7. -/
inductive NC | leaf (wu wv : ℕ) | two (l r : NC) | three (x y z : NC)

/-- For `B = 460 + 576*k` the row data is `u = B/4 = 115 + 144*k` and
`v = (3^5*u-1)/8 = 3493 + 4374*k`. -/
def check : NC → ℕ → ℕ → Bool
  | .leaf wu wv, k0, M =>
      leafOK (460 + 576 * k0) (576 * M) wu wv (115 + 144 * k0) (144 * M)
        (3493 + 4374 * k0) (4374 * M)
  | .two l r, k0, M => check l k0 (2 * M) && check r (k0 + M) (2 * M)
  | .three x y z, k0, M =>
      check x k0 (3 * M) && check y (k0 + M) (3 * M) && check z (k0 + 2 * M) (3 * M)

/-! ## Transport of `P` along one letter -/

variable {P : ℕ → Prop}

private theorem stepHalf (z : ℕ) : shortcutStep (2 * z) = z := by
  rw [shortcutStep_eq_iff_dual_parents]; exact Or.inl rfl

private theorem stepOdd (z : ℕ) : shortcutStep (2 * z + 1) = 3 * z + 2 := by
  rw [shortcutStep_eq_iff_dual_parents]; exact Or.inr ⟨by omega, by omega⟩

private theorem pE (hp : ∀ n, P n ↔ P (shortcutStep n)) (x y : ℕ) (h : x = 2 * y) :
    (P x ↔ P y) := by subst h; rw [hp (2 * y), stepHalf]

private theorem pO (hp : ∀ n, P n ↔ P (shortcutStep n)) (x y m : ℕ)
    (hx : x = 2 * m + 1) (hy : y = 3 * m + 2) : (P x ↔ P y) := by
  subst hx; subst hy; rw [hp (2 * m + 1), stepOdd]

/-- The gate obligation for whole affine forms at one `t`. -/
def QForm (P : ℕ → Prop) (B0 Bs t : ℕ) : Prop :=
  ∀ c cs : ℕ, gateOK B0 Bs c cs = true → (P (c + cs * t) ↔ P (9 * (c + cs * t) - 1))


/-! ## From a row comparison at a gate parent to `P c ↔ P (9*c-1)`

The cover's gate letters need `Q c = (P c ↔ P (9*c-1))`, while the statement's hypotheses are the
row comparisons `P a ↔ P b` at a parent `c` of profile `(g;d,D)`.  In every class the orbit from
`9*c-1` to `b` has length exactly `d + g`: `d` steps of the `-1` tower to `3^(d+2)*a - 1`, then
either none or two crest steps, then the remaining halvings.  The chains below are the explicit
instances, each checked in Python against `T` before being written. -/

private theorem Q_c224 (hp : ∀ n, P n ↔ P (shortcutStep n)) (c : ℕ)
    (hc : c % 288 = 244)
    (H : ∀ a b : ℕ, c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 2 * b → b % 2 = 1 → (P a ↔ P b)) :
    (P c ↔ P (9 * c - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, c = 244 + 288 * j := ⟨c / 288, by omega⟩
  have hcmp : (P (61 + 72 * j) ↔ P (1235 + 1458 * j)) :=
    H _ _ (by ring) (by omega) (by norm_num; ring) (by omega)
  have ha0 : (P (244 + 288 * j) ↔ P (122 + 144 * j)) := pE hp _ _ (by ring)
  have ha1 : (P (122 + 144 * j) ↔ P (61 + 72 * j)) := pE hp _ _ (by ring)
  have hAc : (P (244 + 288 * j) ↔ P (61 + 72 * j)) := (ha0.trans ha1)
  rw [show 9 * (244 + 288 * j) - 1 = 2195 + 2592 * j by omega]
  have hb0 : (P (2195 + 2592 * j) ↔ P (3293 + 3888 * j)) := pO hp _ _ (1097 + 1296 * j) (by ring) (by ring)
  have hb1 : (P (3293 + 3888 * j) ↔ P (4940 + 5832 * j)) := pO hp _ _ (1646 + 1944 * j) (by ring) (by ring)
  have hb2 : (P (4940 + 5832 * j) ↔ P (2470 + 2916 * j)) := pE hp _ _ (by ring)
  have hb3 : (P (2470 + 2916 * j) ↔ P (1235 + 1458 * j)) := pE hp _ _ (by ring)
  have hBc : (P (2195 + 2592 * j) ↔ P (1235 + 1458 * j)) := (((hb0.trans hb1).trans hb2).trans hb3)
  exact (hAc.trans hcmp).trans hBc.symm

private theorem Q_c303 (hp : ∀ n, P n ↔ P (shortcutStep n)) (c : ℕ)
    (hc : c % 144 = 91)
    (H : ∀ a b : ℕ, c = 2 ^ 0 * a → a % 2 = 1 → 3 ^ 3 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b)) :
    (P c ↔ P (9 * c - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, c = 91 + 144 * j := ⟨c / 144, by omega⟩
  have hcmp : (P (91 + 144 * j) ↔ P (307 + 486 * j)) :=
    H _ _ (by ring) (by omega) (by norm_num; ring) (by omega)
  have hAc : (P (91 + 144 * j) ↔ P (91 + 144 * j)) := Iff.rfl
  rw [show 9 * (91 + 144 * j) - 1 = 818 + 1296 * j by omega]
  have hb0 : (P (818 + 1296 * j) ↔ P (409 + 648 * j)) := pE hp _ _ (by ring)
  have hb1 : (P (409 + 648 * j) ↔ P (614 + 972 * j)) := pO hp _ _ (204 + 324 * j) (by ring) (by ring)
  have hb2 : (P (614 + 972 * j) ↔ P (307 + 486 * j)) := pE hp _ _ (by ring)
  have hBc : (P (818 + 1296 * j) ↔ P (307 + 486 * j)) := ((hb0.trans hb1).trans hb2)
  exact (hAc.trans hcmp).trans hBc.symm

private theorem Q_c314 (hp : ∀ n, P n ↔ P (shortcutStep n)) (c : ℕ)
    (hc : c % 288 = 82)
    (H : ∀ a b : ℕ, c = 2 ^ 1 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b)) :
    (P c ↔ P (9 * c - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, c = 82 + 288 * j := ⟨c / 288, by omega⟩
  have hcmp : (P (41 + 144 * j) ↔ P (415 + 1458 * j)) :=
    H _ _ (by ring) (by omega) (by norm_num; ring) (by omega)
  have ha0 : (P (82 + 288 * j) ↔ P (41 + 144 * j)) := pE hp _ _ (by ring)
  have hAc : (P (82 + 288 * j) ↔ P (41 + 144 * j)) := ha0
  rw [show 9 * (82 + 288 * j) - 1 = 737 + 2592 * j by omega]
  have hb0 : (P (737 + 2592 * j) ↔ P (1106 + 3888 * j)) := pO hp _ _ (368 + 1296 * j) (by ring) (by ring)
  have hb1 : (P (1106 + 3888 * j) ↔ P (553 + 1944 * j)) := pE hp _ _ (by ring)
  have hb2 : (P (553 + 1944 * j) ↔ P (830 + 2916 * j)) := pO hp _ _ (276 + 972 * j) (by ring) (by ring)
  have hb3 : (P (830 + 2916 * j) ↔ P (415 + 1458 * j)) := pE hp _ _ (by ring)
  have hBc : (P (737 + 2592 * j) ↔ P (415 + 1458 * j)) := (((hb0.trans hb1).trans hb2).trans hb3)
  exact (hAc.trans hcmp).trans hBc.symm

private theorem Q_c325 (hp : ∀ n, P n ↔ P (shortcutStep n)) (c : ℕ)
    (hc : c % 576 = 460)
    (H : ∀ a b : ℕ, c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 5 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b)) :
    (P c ↔ P (9 * c - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, c = 460 + 576 * j := ⟨c / 576, by omega⟩
  have hcmp : (P (115 + 144 * j) ↔ P (3493 + 4374 * j)) :=
    H _ _ (by ring) (by omega) (by norm_num; ring) (by omega)
  have ha0 : (P (460 + 576 * j) ↔ P (230 + 288 * j)) := pE hp _ _ (by ring)
  have ha1 : (P (230 + 288 * j) ↔ P (115 + 144 * j)) := pE hp _ _ (by ring)
  have hAc : (P (460 + 576 * j) ↔ P (115 + 144 * j)) := (ha0.trans ha1)
  rw [show 9 * (460 + 576 * j) - 1 = 4139 + 5184 * j by omega]
  have hb0 : (P (4139 + 5184 * j) ↔ P (6209 + 7776 * j)) := pO hp _ _ (2069 + 2592 * j) (by ring) (by ring)
  have hb1 : (P (6209 + 7776 * j) ↔ P (9314 + 11664 * j)) := pO hp _ _ (3104 + 3888 * j) (by ring) (by ring)
  have hb2 : (P (9314 + 11664 * j) ↔ P (4657 + 5832 * j)) := pE hp _ _ (by ring)
  have hb3 : (P (4657 + 5832 * j) ↔ P (6986 + 8748 * j)) := pO hp _ _ (2328 + 2916 * j) (by ring) (by ring)
  have hb4 : (P (6986 + 8748 * j) ↔ P (3493 + 4374 * j)) := pE hp _ _ (by ring)
  have hBc : (P (4139 + 5184 * j) ↔ P (3493 + 4374 * j)) := ((((hb0.trans hb1).trans hb2).trans hb3).trans hb4)
  exact (hAc.trans hcmp).trans hBc.symm

/-! ## The four stated row comparisons supply every gate of the cover -/

theorem qform_of (hp : ∀ n, P n ↔ P (shortcutStep n)) {B0 Bs t u : ℕ}
    (hB : 4 * u = B0 + Bs * t)
    (H224 : ∀ c a b : ℕ, 0 < c → c % 288 = 244 → c < 3641 * (4 * u) →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 2 * b → b % 2 = 1 → (P a ↔ P b))
    (H303 : ∀ c a b : ℕ, 0 < c → c % 144 = 91 → c < 3641 * (4 * u) →
      c = 2 ^ 0 * a → a % 2 = 1 → 3 ^ 3 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H314 : ∀ c a b : ℕ, 0 < c → c % 288 = 82 → c < 3641 * (4 * u) →
      c = 2 ^ 1 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H325 : ∀ c a b : ℕ, 0 < c → c % 576 = 460 → c < 4 * u →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 5 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b)) :
    QForm P B0 Bs t := by
  intro c cs hg
  obtain ⟨A, hA⟩ : ∃ A, Bs * t = A := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, cs * t = C := ⟨_, rfl⟩
  have hBu : 4 * u = B0 + A := by rw [hB, hA]
  rcases gateOK_iff.mp hg with ⟨hpos, hbranch | ⟨hs, hr, hlt, hle⟩⟩
  · obtain ⟨hm, hlt, hle⟩ := hbranch
    have hCle : C ≤ 3641 * A := by
      rw [← hA, ← hC, ← mul_assoc]; exact Nat.mul_le_mul_right t hle
    have hbd : c + C < 3641 * (4 * u) := by rw [hBu]; omega
    rcases hm with ⟨hs, hr⟩ | ⟨hs, hr⟩ | ⟨hs, hr⟩
    · obtain ⟨q, rfl⟩ : ∃ q, cs = 288 * q := ⟨cs / 288, by omega⟩
      obtain ⟨r, hrq⟩ : ∃ r, 288 * q * t = 288 * r := ⟨q * t, by ring⟩
      rw [hrq]
      exact Q_c224 hp _ (by omega)
        (fun a b h1 h2 h3 h4 => H224 _ a b (by omega) (by omega) (by omega) h1 h2 h3 h4)
    · obtain ⟨q, rfl⟩ : ∃ q, cs = 144 * q := ⟨cs / 144, by omega⟩
      obtain ⟨r, hrq⟩ : ∃ r, 144 * q * t = 144 * r := ⟨q * t, by ring⟩
      rw [hrq]
      exact Q_c303 hp _ (by omega)
        (fun a b h1 h2 h3 h4 => H303 _ a b (by omega) (by omega) (by omega) h1 h2 h3 h4)
    · obtain ⟨q, rfl⟩ : ∃ q, cs = 288 * q := ⟨cs / 288, by omega⟩
      obtain ⟨r, hrq⟩ : ∃ r, 288 * q * t = 288 * r := ⟨q * t, by ring⟩
      rw [hrq]
      exact Q_c314 hp _ (by omega)
        (fun a b h1 h2 h3 h4 => H314 _ a b (by omega) (by omega) (by omega) h1 h2 h3 h4)
  · have hCle : C ≤ A := by rw [← hA, ← hC]; exact Nat.mul_le_mul_right t hle
    have hbd : c + C < 4 * u := by rw [hBu]; omega
    obtain ⟨q, rfl⟩ : ∃ q, cs = 576 * q := ⟨cs / 576, by omega⟩
    obtain ⟨r, hrq⟩ : ∃ r, 576 * q * t = 576 * r := ⟨q * t, by ring⟩
    rw [hrq]
    exact Q_c325 hp _ (by omega)
      (fun a b h1 h2 h3 h4 => H325 _ a b (by omega) (by omega) (by omega) h1 h2 h3 h4)


/-! ## Soundness of one letter, of a word, and of the cover tree -/

private theorem stepS_sound (hp : ∀ n, P n ↔ P (shortcutStep n)) {B0 Bs t : ℕ}
    (hq : QForm P B0 Bs t) {L : Ltr} {a s a' s' : ℕ}
    (h : stepS B0 Bs L a s = some (a', s')) : (P (a + s * t) ↔ P (a' + s' * t)) := by
  cases L with
  | H =>
      simp only [stepS] at h
      split at h
      · rename_i hc
        obtain ⟨h1, h2⟩ := hc
        obtain ⟨a2, ha2⟩ : ∃ a2, a = 2 * a2 := ⟨a / 2, by omega⟩
        obtain ⟨s2, hs2⟩ : ∃ s2, s = 2 * s2 := ⟨s / 2, by omega⟩
        rw [show a / 2 = a2 by omega, show s / 2 = s2 by omega,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact pE hp _ _ (by rw [ha2, hs2]; ring)
      · exact absurd h (by simp)
  | O =>
      simp only [stepS] at h
      split at h
      · rename_i hc
        obtain ⟨h1, h2⟩ := hc
        obtain ⟨m, hm⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
        obtain ⟨s2, hs2⟩ : ∃ s2, s = 2 * s2 := ⟨s / 2, by omega⟩
        rw [show (3 * a + 1) / 2 = 3 * m + 2 by omega, show 3 * s / 2 = 3 * s2 by omega,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact pO hp _ _ (m + s2 * t) (by rw [hm, hs2]; ring) (by ring)
      · exact absurd h (by simp)
  | D =>
      simp only [stepS, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact (pE hp _ _ (by ring)).symm
  | I =>
      simp only [stepS] at h
      split at h
      · rename_i hc
        obtain ⟨h1, h2⟩ := hc
        obtain ⟨m, hm⟩ : ∃ m, a = 3 * m + 2 := ⟨a / 3, by omega⟩
        obtain ⟨s3, hs3⟩ : ∃ s3, s = 3 * s3 := ⟨s / 3, by omega⟩
        rw [show (2 * a - 1) / 3 = 2 * m + 1 by omega, show 2 * s / 3 = 2 * s3 by omega,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact (pO hp _ _ (m + s3 * t) (by ring) (by rw [hm, hs3]; ring)).symm
      · exact absurd h (by simp)
  | G =>
      simp only [stepS] at h
      split at h
      · rename_i hc
        rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hpos : 0 < a := (gateOK_iff.mp hc).1
        refine (hq a s hc).trans (Iff.of_eq (congrArg P ?_))
        obtain ⟨A, hA⟩ : ∃ A, s * t = A := ⟨_, rfl⟩
        rw [show 9 * (a + s * t) = 9 * a + 9 * A by rw [hA]; ring,
          show 9 * s * t = 9 * A by rw [← hA]; ring]
        omega
      · exact absurd h (by simp)
  | R =>
      simp only [stepS] at h
      split at h
      · rename_i hc
        obtain ⟨h1, h2, h3⟩ := hc
        rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine (Iff.of_eq (congrArg P ?_)).trans (hq ((a + 1) / 9) (s / 9) h3).symm
        obtain ⟨q, hq9⟩ : ∃ q, a = 9 * q + 8 := ⟨a / 9, by omega⟩
        obtain ⟨r, hr9⟩ : ∃ r, s = 9 * r := ⟨s / 9, by omega⟩
        obtain ⟨A, hA⟩ : ∃ A, r * t = A := ⟨_, rfl⟩
        rw [show (a + 1) / 9 = q + 1 by omega, show s / 9 = r by omega]
        rw [show 9 * (q + 1 + r * t) = 9 * q + 9 + 9 * A by rw [hA]; ring,
          show s * t = 9 * A by rw [hr9, ← hA]; ring, hq9]
        omega
      · exact absurd h (by simp)

private theorem run_sound (hp : ∀ n, P n ↔ P (shortcutStep n)) {B0 Bs t : ℕ}
    (hq : QForm P B0 Bs t) :
    ∀ (f w a s a' s' : ℕ), run B0 Bs f w a s = some (a', s') →
      (P (a + s * t) ↔ P (a' + s' * t)) := by
  intro f
  induction f with
  | zero =>
      intro w a s a' s' h
      simp only [run] at h
      split at h
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Iff.rfl
      · exact absurd h (by simp)
  | succ f ih =>
      intro w a s a' s' h
      simp only [run] at h
      split at h
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Iff.rfl
      · rename_i hw
        rcases hst : stepS B0 Bs (ltr (w % 6)) a s with _ | ⟨a2, s2⟩
        · rw [hst] at h; exact absurd h (by simp)
        · rw [hst] at h
          exact (stepS_sound hp hq hst).trans (ih _ _ _ _ _ h)

private theorem leafOK_elim {B0 Bs wu wv u0 us v0 vs : ℕ}
    (h : leafOK B0 Bs wu wv u0 us v0 vs = true) :
    ∃ p : ℕ × ℕ, run B0 Bs 512 wu u0 us = some p ∧ run B0 Bs 512 wv v0 vs = some p := by
  unfold leafOK at h
  rcases hr : run B0 Bs 512 wu u0 us with _ | p
  · rw [hr] at h; exact absurd h (by simp)
  · rw [hr] at h
    simp only [beq_iff_eq] at h
    exact ⟨p, rfl, h⟩

theorem check_sound (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (H224 : ∀ c a b : ℕ, 0 < c → c % 288 = 244 → c < 3641 * (4 * u) →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 2 * b → b % 2 = 1 → (P a ↔ P b))
    (H303 : ∀ c a b : ℕ, 0 < c → c % 144 = 91 → c < 3641 * (4 * u) →
      c = 2 ^ 0 * a → a % 2 = 1 → 3 ^ 3 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H314 : ∀ c a b : ℕ, 0 < c → c % 288 = 82 → c < 3641 * (4 * u) →
      c = 2 ^ 1 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H325 : ∀ c a b : ℕ, 0 < c → c % 576 = 460 → c < 4 * u →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 5 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b)) :
    ∀ (T : NC) (k0 M t v : ℕ), check T k0 M = true → 4 * u = 460 + 576 * (k0 + M * t) →
      3 ^ 5 * u = 1 + 2 ^ 3 * v → (P u ↔ P v) := by
  intro T
  induction T with
  | leaf wu wv =>
      intro k0 M t v hc hk hv
      obtain ⟨A, hA⟩ : ∃ A, M * t = A := ⟨_, rfl⟩
      have h4 : 4 * u = 460 + 576 * k0 + 576 * A := by rw [hk, ← hA]; ring
      rw [show (3 : ℕ) ^ 5 = 243 from by norm_num,
        show (2 : ℕ) ^ 3 = 8 from by norm_num] at hv
      have hu : 115 + 144 * k0 + 144 * A = u := by omega
      have hvv : 3493 + 4374 * k0 + 4374 * A = v := by omega
      have hq : QForm P (460 + 576 * k0) (576 * M) t :=
        qform_of hp (by rw [h4, ← hA]; ring) H224 H303 H314 H325
      simp only [check] at hc
      obtain ⟨p, e1, e2⟩ := leafOK_elim hc
      have s1 := run_sound hp hq 512 wu (115 + 144 * k0) (144 * M) p.1 p.2 e1
      have s2 := run_sound hp hq 512 wv (3493 + 4374 * k0) (4374 * M) p.1 p.2 e2
      rw [show 115 + 144 * k0 + 144 * M * t = u by
        rw [show 144 * M * t = 144 * A by rw [← hA]; ring]; exact hu] at s1
      rw [show 3493 + 4374 * k0 + 4374 * M * t = v by
        rw [show 4374 * M * t = 4374 * A by rw [← hA]; ring]; exact hvv] at s2
      exact s1.trans s2.symm
  | two l r ihl ihr =>
      intro k0 M t v hc hk hv
      simp only [check, Bool.and_eq_true] at hc
      rcases Nat.even_or_odd t with ⟨t', rfl⟩ | ⟨t', rfl⟩
      · exact ihl k0 (2 * M) t' v hc.1 (by rw [hk]; ring) hv
      · exact ihr (k0 + M) (2 * M) t' v hc.2 (by rw [hk]; ring) hv
  | three x y z ihx ihy ihz =>
      intro k0 M t v hc hk hv
      simp only [check, Bool.and_eq_true] at hc
      obtain ⟨t', rfl⟩ | ⟨t', rfl⟩ | ⟨t', rfl⟩ :
          (∃ t', t = 3 * t') ∨ (∃ t', t = 3 * t' + 1) ∨ (∃ t', t = 3 * t' + 2) := by
        have h3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases h3 with h | h | h
        · exact Or.inl ⟨t / 3, by omega⟩
        · exact Or.inr (Or.inl ⟨t / 3, by omega⟩)
        · exact Or.inr (Or.inr ⟨t / 3, by omega⟩)
      · exact ihx k0 (3 * M) t' v hc.1.1 (by rw [hk]; ring) hv
      · exact ihy (k0 + M) (3 * M) t' v hc.1.2 (by rw [hk]; ring) hv
      · exact ihz (k0 + 2 * M) (3 * M) t' v hc.2 (by rw [hk]; ring) hv


/-! ## Progression splits, used to compose the subtrees -/

theorem split2 {Q : ℕ → Prop} (k0 M M2 k1 : ℕ) (hM : M2 = 2 * M) (hk : k1 = k0 + M)
    (h0 : ∀ t, Q (k0 + M2 * t)) (h1 : ∀ t, Q (k1 + M2 * t)) : ∀ t, Q (k0 + M * t) := by
  subst hM; subst hk
  intro t
  rcases Nat.even_or_odd t with ⟨t', rfl⟩ | ⟨t', rfl⟩
  · have := h0 t'; rwa [show k0 + 2 * M * t' = k0 + M * (t' + t') by ring] at this
  · have := h1 t'; rwa [show k0 + M + 2 * M * t' = k0 + M * (2 * t' + 1) by ring] at this

theorem split3 {Q : ℕ → Prop} (k0 M M3 k1 k2 : ℕ) (hM : M3 = 3 * M) (hk1 : k1 = k0 + M)
    (hk2 : k2 = k0 + 2 * M) (h0 : ∀ t, Q (k0 + M3 * t)) (h1 : ∀ t, Q (k1 + M3 * t))
    (h2 : ∀ t, Q (k2 + M3 * t)) : ∀ t, Q (k0 + M * t) := by
  subst hM; subst hk1; subst hk2
  intro t
  obtain ⟨t', rfl⟩ | ⟨t', rfl⟩ | ⟨t', rfl⟩ :
      (∃ t', t = 3 * t') ∨ (∃ t', t = 3 * t' + 1) ∨ (∃ t', t = 3 * t' + 2) := by
    have h3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases h3 with h | h | h
    · exact Or.inl ⟨t / 3, by omega⟩
    · exact Or.inr (Or.inl ⟨t / 3, by omega⟩)
    · exact Or.inr (Or.inr ⟨t / 3, by omega⟩)
  · have := h0 t'; rwa [show k0 + 3 * M * t' = k0 + M * (3 * t') by ring] at this
  · have := h1 t'; rwa [show k0 + M + 3 * M * t' = k0 + M * (3 * t' + 1) by ring] at this
  · have := h2 t'; rwa [show k0 + 2 * M + 3 * M * t' = k0 + M * (3 * t' + 2) by ring] at this

/-! ## Subtree 2 of the cover: the 346 progressions inside k = 1 + 2*t -/

def cover : NC :=
  .two (.two (.two (.three (.three (.three (.two (.leaf 0x1efe7e5fa26551580e6d23b2fa990e7c432b2204f3bf320bc6af69f1ad80de7 0x16bfb9ca9f6a65cb5c7e9ffc3b2ba15777f80e05c08d1981239f1f30a31a2be2f49387055e6e) (.leaf 0x26c9aa0dd09d22d367bfaaa8abbb591634c7d944c37709b4e7 0x930fbfbf3afdb6312f6818603d19c1d3bb22fa349093eb407036578d87d14d479f87055e6e)) (.leaf 0x520e77fa16e8fef48c6f1a115213ed0a0cb51a34b622d8de7 0x9a78c457b66e88ccdabe54ad5c8159b576e31f351146154344) (.leaf 0x1aaf2561c10455b5050e135969f89f00fbdc6af69f1ad80de7 0x84e8633ed5286a688d26131640cae61a832c15cbb48428be71acc9e08cd4fe341fb25e93df6c3d0e1d164494e32204b2080b6f8175dc1a21c5f6c863a838d859ac7b201dfb55c16bfd4fc0db7c4aa25080198efa6c34b683d2fe2559d4b213e)) (.leaf 0x8d1cfc28c6 0x9310ca97db42374de1231dd65f916ef0417d40993c5d0087055e6e) (.three (.leaf 0x2d41de 0x386d5879e4a5a1cbb5c7b4) (.two (.leaf 0x1a714b8c336b9967b9f45823b28e7bff34c10b8610c344dcf805b7c4f8bdf4c4957c2bad3e378a38306f7c0b4b89e7 0x10a8a6a0b8c4ae948eb63e458074c0ecf0c8a04b5c7b4) (.leaf 0xdaad3adcc2381d24538b202be6897992f85d9e9592097ce7 0x33ccc55badabe007dacb8231a222704c8a04b5c7b4)) (.leaf 0x1f60fdee03ef2199bc980bfad80de7 0x1dac7330f730dd9093a3a22cfa5833249abdc1b347399ebb88929e00daa2978ed8e2ef3f0c3262df8c9d51e94764b19668b7fc2545ed74e75352738a68dcb06fc90e9bfcff9a996e7736a965631b5eb8e70a212784b5c7b4))) (.three (.leaf 0x1e715fae562b3611a7e8d 0x55206eae8dc643beb16e5750eb27d) (.three (.leaf 0x3639ba3a92cb4907d4abd7c225bfb8f60c7143b13f20d559a017cca7a71b38493f141900b3d 0x1d133176ee0ea64818b4dd6462ea5f28e4e6397acf3f41e240c2dc85b250eb27d) (.leaf 0xa19b96147c6bf5d2f749bb637a6ee677 0x3ba150d1cdf18addd66d27abbaf83ae171c99f5c54259117a7170b176584bf6c67033b0787b5b2ef5592b5644c67b80c1c78ef0eb27d) (.leaf 0x1b84e14b9b88c10da1200fceeb7cf4c2def601a0d 0x6cb0c78c5e589f688861c36d22a7f0b9b02ac67110bba5ccf761df0eb27d)) (.leaf 0x1fa3c6904d 0x16b9d08464df71999fe6ee6eab250eb27d)) (.two (.three (.leaf 0xbdd6a73f3e 0x1635f414424c201036e1aab666638736282c8c6b0a0b4cdd29c2997f1c8e23105c91cc7f7710a91c6f04fb4) (.two (.two (.three (.three (.leaf 0x2a86 0xccb8b2ff59f3e6e) (.leaf 0x1fa3cad0be 0x3ffa86d8b86b8f795e1fd9d49f104cec6fc3fbf45024ac5e6e926d07c573f7b4) (.leaf 0x9946e6468d 0x40f864e528c0ff499f)) (.three (.leaf 0x6ed4539dee2b6c51a88e64311351e9721ba10c85edf69b902610c8e7 0x5fac2d42450d8742e262c63185b4603c1ba3d4cfe58a53329e87b0a2a3f9259f59f58b328d473ee4b1e997872f8a21289a54fb85fc84e97b527a28738e33dd18f1829ede816f) (.leaf 0x129baddb802551e5321d8fff8e357cf7c978b2473b7109445a12f534e7 0xa15f43c37811229b591a006cc1c64ddae76fb4fceaa6cff862af18a8b6af7ce97b527a28738e33dd18f1829ede816f) (.leaf 0xa8b86bfe3d638e8d2ca9ae90a28b7d 0x7c3179b2883ff0c5a981b2436b75516881e728184c76d35738e33dd18f1829ede816f)) (.three (.leaf 0x5eaddad3d534e7 0x70f2f3c1cce04ded0e08af1bba5f3c6507610f8351c3025177a0cb634e632a1add7771bcf4ceafa84d73e3a76216de816f) (.three (.leaf 0x3cb553362f7347f4f5edc179fde4274044f5500de7 0x125771f261708d8ce418153854cf3b7e20c11307919cb5040caaa77d1fe06b4) (.leaf 0xa47b15b42f581a3a166f16acc8e7 0x80e4689b4f8ec80c2e3369fc4d57e7f9c3665944ffdeca5d3d334116f9ab6537f) (.leaf 0xc7f50843c2956d4dc7b23af4f677 0xa8b8dbda0ee698158adde03e6e)) (.leaf 0x1ab23320268d 0x19ea6c7b40c41326b44cc5273a5c5e655ef9ab6537f))) (.three (.leaf 0x3f696a078964ff1dc516bb18f34ce30d4e6f16acc8e7 0x22c55dc64100042ce38f69ba00256c9c312fe8d4cbf7f39a5cfca12d918871cd8b1065d62afa60ec3e143bf2804512e942e8533b7f8ebfac817c84f063aa949969a4b516f9ab6537f) (.three (.leaf 0x1e4a931e 0x39df4115542a950f4fc8064dbc9b35878c73c19399bec76b27d) (.leaf 0x2a86 0xccb8b2ff59f3e6e) (.leaf 0x4530c39c017542656cd429773e31ab95ff404534cd6cc7d3ce7 0x83cf1078f285aa47d03919f1994e76a80448d572e4c6d3f7b4)) (.leaf 0x465605915845223a219268ef82ab2133cbd961ed18e3cf254ff505fb7714246fd0bc9ee60df31df633dbc8d13ae44b8278a775dfc95a6223e9070cd7d4ed81266a1945957a87869982335bcf2b068e7 0x1ab2967b62d68657d129ec69e01b17588f81b2c3b99661ba1a4d2dfeaa5b9f13de6620cf714ed44b2720e87ff913987c94162e3ceb40548bde5c306b4da95f4a41d9d72d8dc58fb0d0d00efc4d5d6457155600ac8d73f7e4b516f9ab6537f))) (.leaf 0x6475e287a1e577 0x4bb5fd4813072cd58e7c287c252a1405fcd7ad7a27afec553cd0a5358c569d3411b4049539c52a530df92ae9d5fa140a0e3294d8)) (.leaf 0x154791df4fee1c748e474daa8d09fd2ac5a81aa36b365580c0d40965199f149b7478b2b205eae915f0be7 0x67efcf7fc7cfab4630ccc4588cd23a66de843dff16ee69a9d82841fb8409724c6baba677ce10cda71def698379b90685aadb7b4e399c9d3d068b85183fdc5f5c2a16604db1561dd6f9ab6537f)) (.three (.three (.leaf 0x4d6c4275b484f44f73302acfec91159dd37c87187f761e55518c7e0953f4f4ce1ff0be7 0x2c912806029bffe798087c96acf805e37fca4ee9c3ac422ed8c988f4c6872f8852edae1bed0c7ee245a13e) (.leaf 0xd74866 0x7b87a08a63478a726b518) (.leaf 0x8cddf610cb987e8ce486712708c677 0x232f09362ccec62d188b3c0d3d09a82f3629865c8a5f1e321440708e7b4)) (.two (.three (.leaf 0x6eb274e04fb44959b35e7d8408ff80622e23f3b8ad80de7 0x132a294f64f0a09579e510ce092691761c13371220ba5940653864553f731820ccfc20b1b322f8716ddba497dac8dfb7c98826ecb403b6e53c8a560c7512e4e50db706cde92ee816f9ab6537f) (.three (.leaf 0xd5072d5141ec677 0x323b51d93244773a74b6076d2949ede1d242f3d95b2c4dd28357ef9f12c112dafc0ff45ffc6d9a0946ac2816f9ab6537f) (.three (.leaf 0x1011e125a24c791f8710cc7939eef3e6ed03f2d38de1e 0x15224168be516e28a41ab90714c5345cf8e40c42560acb519eedaaef03af517b4) (.three (.leaf 0xbe2ed412937df5039518c1eed82daec4a11e7 0x5a483b462ae1601dab7638c64ebb19f0c4bac9f603f25f2a0d81ae50b2dad8f8494ff) (.leaf 0x487e5d84b4d 0x1c9950dc2428b88fa629ad8f8494ff) (.leaf 0x117efa682b239b5825263505c0d0d677 0x74af4e6bed66b3f36fcfae8ab1e13eeab219705ec493226919826cad2c956c779486e6ddd5156c6026b650785968e7836a46c524cfb51d33d1ab72a0d81ae50b2dad8f8494ff)) (.leaf 0xeb9090799843242561259706a83103c342120eb0228281eb0f0f0da6c41b4fbf1414a8fd9ca11e7 0xc2eff2ceb92fb73b73486fd5f71bb9046422b56738457166519359f126a28041f71b2168927816a94a98a4fecb30c4a2f11dce3de814a751496a970fd9f26a0d81ae50b2dad8f8494ff)) (.leaf 0x23c42948e74bd487efc10c107c179faf0bc8b8824e7710715c946258be7 0x1a417dbca40fea457a74af4b65c055bc5d3d5e816f9ab6537f)) (.leaf 0x1fa3c7468d 0x47d31e6a42c6ecbe1336e0f9ab6537f)) (.leaf 0xdf5c5f184d9372514b68f25a5e6e63922f74595ff894db25ac4f6cadec5b25e596080aa384db248911d95443c743f3b8ad80de7 0x2393e5a6e1b54fa4d3137b92f1e48f6304b6aba2c12d4285ce7472c27410455576373added4b046ea16f9ab6537f)) (.two (.three (.three (.leaf 0x1ab23320268d 0x19ea6c7b40c41326b44cc5273a5c5e655ef9ab6537f) (.three (.leaf 0x3cb553362f7347f4f5edc179fde4274044f5500de7 0x125771f261708d8ce418153854cf3b7e20c11307919cb5040caaa77d1fe06b4) (.leaf 0xeb238ad611c976d9b23af4f677 0xa615d1a868612f30708adde03e6e) (.leaf 0x1ac555cc19427a0fc6483dd51a1a44070dda34cd61358c83e5468c8ec83bd30c6d321b5d31dbb5e046c61cbb8677 0x2f64ebb052552f6d2a9c4e632837ca0078465744af9314c5b01886a16f9ab6537f)) (.two (.leaf 0x1f60e1376b8f9afc77e48a6782679d26578d857c7cd8f697e7 0xee60a4ea368053e18a4717833bc44ca975d3df220096330544077e089d3323d7302085123beec41dd90acd8729b82617d7d4a1e0e1de6e1ff34bdcec1ab785acf191206f83b630f66eef0ce5e412777c39eea9f90823ba591e5be1197c5d9cc11ebaad9f9008a314856e94b86a16f9ab6537f) (.leaf 0x3ba1479d36a697ca48cb0f4d5d88ade2c3ede291dacbd5c50515e185c654da11afac88e1b4ba96a2752cccfd859821064ac466d80de7 0x14e2d9b2042f4249ee42c5adcb32515241f464fa086abab4796c400010cb696da8355c9813a48fc932bd1674c54af30d615ff3f3600a5d9cc11ebaad9f9008a314856e94b86a16f9ab6537f))) (.three (.leaf 0x7720410999e5 0xe63a860f171e8eaed0455d106e8ea287cff341926e5d2562148dbc0ef0cc2104037a9254882c1a8b6ee84c15b27356d79b9b6ac3a3220affddc6c46ea16f9ab6537f) (.leaf 0x13be66c6944206a08bda7168e230ae00a1c3fd37ce7 0x1df3a98e05ea31b762281bb695f20af3da519cd56cb662b746866a0688a068f18016d9e6d5c6ef78344dc6c31cacec17aa2b785d27df1f03f5905cdfa045328e098f3ccb2e7e61c43e3e8430806aec0d3ae15abf011aba422dd9cc6c0379e80e3294d8) (.leaf 0xa8b86bfe3d638e8d2ca9ae90a28b7d 0x8626c0d2fa62a51de4843e4e6d2d3a90316a16f9ab6537f)) (.leaf 0x1fa3cad0be 0xda6ad06ea3e99e8f2ea4f319fc4f1280e3294d8)) (.three (.leaf 0x1fa3cad0be 0xa427c53134d388f0fbc3042c25273a6d3a4c892a40d9aaf46cbc19969d3d5e816f9ab6537f) (.leaf 0xa19b046c390328d45db846c61cbb8677 0xd6e9135a4bb7bdceba3a55db956c36bbcbf5bb45cf9e9cc901e1ed66e021bf1a9acb490a061121a8c65b52c4b495a322a109c2816f9ab6537f) (.three (.leaf 0xa8b86bfe3d638e8d2ca9ae90a28b7d 0x1f6801211f1315575fe2253e04c6bb2d5569ba3d0ff) (.three (.leaf 0xc45d0297a4803d1eb6f00ae7e4fe02a2a6dc8de9bb40f3ca11e7 0x7589c686ec802bfc5d2f92469f97a2d4e816f9ab6537f) (.leaf 0x7720410999e5 0x21a61bcb5f256b4b7364d81f24851ff9ae585f25a34ebde0fee0be9b7e6d300568918c8d559c755fbbe1953d61c186746ccaa473b18a87d6e516ab6537f) (.leaf 0x2010f1be92db47cd8e11f3958553daaebf35577 0xa905d96418d064e8479c7bd9fd0cdd777438cbc09ba41621245c01acae5f4b2af89c2816f9ab6537f)) (.leaf 0x53578ce1ad612a4e5517d3b93edd4c784bc17bdaa46360fd5485ca00b0b1daa9f93cd2beec50ae00a1c3fd37ce7 0xcb41a8c57d2b95fb3980d7578933c94686de95bb299a97b42f9f9db43226c04dd9c6078aca4a03e910e0b8871209f66ac2816f9ab6537f))))))) (.three (.two (.three (.leaf 0xea3f0280b40527554a013ce7 0x271520afa36824c0bfcad9e9f4d8280c220b1931dfd91147f8d567405cebb5a9c7bcfc915d4a89b333e595d7464b9452b2344718a157445dfad32013e) (.leaf 0x80077673f2e2c3fbbb1a39bb3df3bf411ea96d6fa529b23c3891c270b2ea74d7dca1dea39948145416e20b42fa608ed0c4ff5ee3597b1a62cde6f9a445b3aea68615915f0be7 0x17b754a2a65f809517009c3be14df5f8c468812106a72dd9951901adc247bd8e5d192453be1fdf851ccd4f5ab23f81827bfaa1c6c552cda5c1ce4ff583c9f19c960784fb96f9ab6537f) (.two (.two (.three (.three (.leaf 0x1ac1fbe599e5 0xb44b14a6aadcf46a9ccc792be88c8085c54c9f3c8e50014458de39b0876b1b9a9fae623089ccab96e931d8649dac7541ccd6529d54efdfa733ce2a237dbe4b1a25a83e7f) (.leaf 0x2038254b7d 0x23c848ceab886d3161bcebdb024f62b6748896f7e8cafd02b1a25a83e7f) (.leaf 0x2ed026448b3b35caf2a09367 0xfead788643fab2ba5ce8ebfe8fc0f887ed6823cb1a25a83e7f)) (.three (.three (.leaf 0x14bfa3e7883e3201a309367 0x1c1ef04041f6abfa0adde03e6e) (.leaf 0x398159ad38d 0x2c9300bf05dc8a4ac7f7bf5af0d0002a77d1fe06b4) (.leaf 0x93f76467d86e252a09367 0x549f136a07e6ae9df4c5ea8046bd9adaf8b1a25a83e7f)) (.leaf 0x44579e68d 0x22c3309bb052d43a97a3e61f10bb4f83fa54c37ce2c73cb1a25a83e7f) (.leaf 0x447f0c73344dd4c8709367 0x1418931ff9307174ea530b2d45e85c2abb9f91dcd56190ff8c355667a1128cb35f55dde390170da3e38c84af4c037ef29586db3c0a92a0040d29d3568c066d7c35002da53fb0686f5822b575c3a1083e7f)) (.three (.leaf 0x198ed2868d 0x156634e111df8ff499f) (.leaf 0x12e 0x18c628811161f3e6e) (.three (.leaf 0x13015a57ebcbf677 0x65bc6bb669714ee5364e86bc96a8976a124c1c753182835901ed65c9241e82d63a3626450d35250522ae4bce2994dd01160a84d4a829ffd9bc9e1135bfdb643b92602f54fda12b938b9e6e926d07c573f7b4) (.leaf 0x41c1b55824006ca09367 0x46e5d7e8d3ede4f687beb61b274084c7cc1c070ff364f1e5af1fa73401940bf19a6d5b39e6e926d07c573f7b4) (.leaf 0xe4266e35e2bd612c693386dfbc3b348709367 0xd775fc0c3946a4f1864c4aaa08e36fc7f5451da232a40133ceb094a5f937b92602f54fda12b938b9e6e926d07c573f7b4)))) (.two (.two (.leaf 0x97a85b54c7eb7d1a767 0x1bb6763beebbf6a285a9cdbfc645d32aae99cc720dd05ee326bf48bbb689beaef3017b80da8f66acdc8ae5bdd50c121c22030e867de73d7c2abdd6addfd899f33bb306f57f953800e0a3867bfcd1e842462a0829a08fa52e3c934f9bab77fc37594cfc6979814acf61afa2a83e7f) (.leaf 0x10826caa6d8be08487e4e50dfd73b1006247e6b7bb8530138f2dcff19dd713349d6da5d0b56e116a1d7d1a767 0x1b5504c5777330cb44d64f593642f76e25fff25266e5ae0d1853544a3d0fba7e1de48349a03ec022ca6ccb1af2b07297b867cd169e09cecf1b444c6a11c76bef3067f9692bd232eacd244b8375c7a30b2f30af2e966bbbb685cbdf1322507efc924fe4366309c1bf7187bf4ab55cc0e3294d8)) (.leaf 0x1686583141e577 0x55d6f8cab1f0ae0a57b55cc4d4ed22ddf48eb8b83000d29940c1a75057fde9569fb135d638543f021f5927610a28371f863b13993db455cf6c0d9d6a3a10269bba662ab6942516ef7f2b6d2c73cb1a25a83e7f))) (.two (.two (.two (.leaf 0x1332a9b0dc82c99fe09cd24f1d52690f693d24b71dd67 0x2898bcfe35856fd4c0bc2b3bc3abe021399f4e836cf5aeb00c3810cd183639aebf) (.leaf 0x8f696d10ab7a48482172372912aa8b3f26b280f693d24b71dd67 0x3805f22c3f14c2b7f385c83c55fff92be44771dc8f9b08061f4fa37f73c94a0600415ef900f7e8295ea208b438ea09b0d9364587c928ca9ec7078)) (.leaf 0x8f696d10ab7a48482172372912aa8b3f26b280f693d24b71dd67 0x1fe05a1218dca2fd6a361258927d027353f2ae1ef7f1d83485a03ba1b48a031d79a33eafbc8a63b0b96f9ab6537f)) (.two (.leaf 0xc769818227f737ce0eaea2267d67 0x6f481a5f7a962652bfcc2ca1a305337a2fafa55a3f7b29675fda1d2e900dce78d4ba95e90a5f6823d7484980ee651978) (.two (.leaf 0x1032373a10b4ea44a85f2a776da3d2798f693d24b71dd67 0xb02602e2f9adf1b164c0b09d30fc037047953afeef4936c1089c7a3d0ff) (.leaf 0x13355b1adae6c2230ca9a4996a6fc98f693d24b71dd67 0x24bb6dd94cc87988d9484ba990f406ab347aecb3795b1744727bdb09c46e83046f8a029e874885a79956e33e2818ecf78)))))) (.three (.three (.three (.leaf 0x73917e237ffaa5fdcbf1aaf4ff0a0c5e046c61cbb8677 0xa1dd0ee3327bd327c8718da521e886c4d0fd43b7fe16296eccca0be8875cdc1e65d9437387f8766a6a33e72d236f1f95d67dd63d9f5454941437db8100b0a486dabb1fd71408c75289c35fb4f10b14bc8a83096f9ab6537f) (.leaf 0x77107844268d 0x1ae554304a2ab500c53fb92a3199bdb1c9410f4e31112552f95a6202b4ac36c3ed179714ff) (.leaf 0x25ac34f3165f577 0x3c82b85ae55f48ab7ab6c3776c8daf1ecdb7668fe7b94d2e3bcad50d47cfc83096f9ab6537f)) (.leaf 0x31df44150be 0x3054df60dffcbc48125317a6dd0dd87930771171952120409ed3cadeae97acd1c06631141aef554db285641ebdff57b2096f9ab6537f) (.leaf 0x526c766157bed3c6a44f47f6b47c4d3f7e72b202705d4fb0e5a31f4420f9ddb1cade0bc8fd3a5c4c9282f64cefcd12f534e7 0xc9a4456b65df056eb0ff8e1fdd6a21da6230fa6cd2d6e83adcec0a2cdae1b06e743f1f25cb762f907d76c871eb4a6800c1ae36939ea379caf1e9cd4abe3778517f1fd51802d2f4add9fb68a83096f9ab6537f)) (.leaf 0x6385adfe8a72213b107a9e92a701411cdcfec680f5428c5a18f54a013ce7 0x4618a354eeed9b334115aaf010fdde03cf11df3528e1fca72ab4de7b7b46c27a89c0fe1853cbb19a81f27cc812ae797a3cfc43b804d9b92d8bbde10ba78d0204db1561dd6f9ab6537f) (.three (.leaf 0x31df43dc68d 0x1c1ea07e412dca7dee6e0f9ab6537f) (.three (.leaf 0x22d2e9da376f34d0c30080decb4e690405bda778cd4e7a41ea47c64eaa4ff97ce7 0x11165adf72c677934e028c23aec5bcb7d87e477dee70dc0f6109db4411f55c4f232dad8f8494ff) (.leaf 0xd5072d5141ec677 0x19dc1be84e27bce7e8bb70b4721d6cb60471543331fd9f63ca34908c9e21d93febda25582ec72a030d2c5b0b39d93ba1e227492dabd562d4397ef0d0b138d95dab7fc83096f9ab6537f) (.leaf 0x128afb483c14b14bcb2e84dda9ad1604744824e7710715c946258be7 0x15a304f5a2a4f4839727236aca548cb0ebef57b2096f9ab6537f)) (.three (.leaf 0x1ab23038334d 0x4ece821b6f521e9b1395b2b3d7e8c983061909c99f49ab6537f) (.leaf 0x18089de722c21a888adf14e16fce5eb0662ed3ac779e788862fe37e74bdf0de80368edfbe7 0x4d6d690fb50c13121dfd829e32940df8ce760557d23d68ad05d2ef7a981e06aff0f5f7c7ca540f9ef66ca3331c59343235196472308dc17b112af1e3fe56a0b7e6780a1f02c83096f9ab6537f) (.leaf 0x28264a2549372abc2fe8baaf1e 0x44a773b534a699832a96ad4f0909145bf12f39bf2c14f37b4))))) (.three (.leaf 0x5068f35a05499a7fa086657c3169291dd127693d88101a435809fd8636b6eed2895bb58f33b689eca1318bfc4a2cdd12097ce7 0x1e6de36ea1d322f6979ef442e99d1dc28a227c1b229501f44c344b5c7b4) (.leaf 0x717d185a3b60125bbf01182ea7a19454afbc7258924062076fb86b3780dee92097ce7 0x4616c086d9c63d755cbb7438eb95f7fcba81cb280e04ad6e43216bcf12fa4f53df2d209bfffffde3700f439505f177bdd78c1611005f39f7e4ec3eb1a7ec4847bce405fe18da0fb254) (.leaf 0xff2288228c6 0x3b91eb911f475873a9d0680e5dc6354777d40993c5d0087055e6e)) (.three (.two (.leaf 0x3569d4643f184c6bcdd9716f6f720f57d 0xfe9867c94953993273124d9e47d4ead208f1ab648a132e6ecef403db80ae311374698dd87a71ed41c5c97c4e0a0815ae989232e00cf469889d5d5ed6fa3bfa5a6d5e79d7e5504ca50eb27d) (.leaf 0x2399c60b08d74f945dc3dac0f25e667210e014f672a0d768082ef2577 0x3dde8271a2472774e7b140f230216e9de15be9098a7d2d14c22785fe9a89599554ae5638f871a50eb27d)) (.leaf 0xb6a8394e8e4004a3a7e8d 0x4bd396070807b841e44fbd2d4ba97d660f49ca3b61f90f4fcebf4ee50eb27d) (.three (.leaf 0x1b84e14b9b88c10da1200fceeb7cf4c2def601a0d 0x6cb0c78c5e589f688861c36d22a7f0b9b02ac67110bba5ccf761df0eb27d) (.leaf 0x374a02eaa0dfaaafb09734104172af5cec9ce54e1b8102f12f534e7 0x228b02e3cf10b5d1fbc9758dbe1b162f9588d122e1edacf899ad28d17c88a5abba54e85867bf31eec8e462f3f3cbddeafb3c1121b1580cba34886878494ff) (.leaf 0xd41084679825967edce3ac4e2f3b6a6dff6da6ebac77c02f8cf1689c2d68646aba6ee677 0x2ce2a7a409645cf8e69683c31a356405c631052cbd92b5644c67b80c1c78ef0eb27d))))) (.two (.three (.three (.leaf 0x29c05212676413e 0x21ee85fa00a161fc1c055d8b0dfe10fb1c997d05b70d9472728dc3b48a081b7d2fb4) (.leaf 0x1e715fae562b3611a7e8d 0x55206eae8dc643beb16e5750eb27d) (.leaf 0xb284673bfc9901e7d796c05ae7e41e69da46357bd0ea6a117a8d3d97b97f3e93f141900b3d 0x206cfdbba5264f14ece8695ebea7c85949e7e77e9a992ec03ce44c67b80c1c78ef0eb27d)) (.two (.three (.three (.leaf 0x1fa3cad0be 0x4b46a7f9f0c75d9530d9a0ada383afc5cd495b3b7151b23555af8bd9a3cc25111ff6673fab81fd07477719316ab026be434e7787beb703a2a165e07ff0999c3978957d0bf486bd31a51e015e5bf5f) (.three (.leaf 0xf98128a6610737530811e2b81b5c172bf47cdeab112c07df15de37ea7 0x8ee940a28fac650f87e163d1b139e0698ac1e9cec76ab3344405202a0f0d5cf5a733799f) (.two (.leaf 0x3aa6a9c99e5 0x2056e1c32a059a44db8c7a8f1f8aa69bf975738e31bd7d6c9b2436305abb8f1625537ec502b1f567f0ec17cd7d329879f003105f1bf486bd31a51e015e5bf5f) (.leaf 0x7d67e07f1def9d09e376b59d5f479b6dfbe7 0x7b7f6322a8bd5613c032e92b2b5a097492c7ada1ca85997bcb16ffc30caf562069667a6835c512efeb6065abe9cbece06de9b52b1986f23951d9b8b67732299e1bf486bd31a51e015e5bf5f)) (.leaf 0xa8b86bfe3d638e8d2ca9ae90a28b7d 0x68c9beaea2d8077107f4383c53e967d47b2a5a8e69dfe0a61bf486bd31a51e015e5bf5f)) (.three (.leaf 0x1ab23320268d 0x111489f0009e68c6703d3f1fbce6f831fbcf725b8cc5c853ab6b7c82ee7de1319bf5f) (.leaf 0x8726112b25f577 0x17158369ebe60b224ca88e862cec3de4545916c8c7f228feb4dbc1e5a53a8f0d5cf5a733799f) (.leaf 0x3ce067dc525deb32872ea43061a91b2011fde37ea7 0xe8a2f42ffe85e8f1c952f1e0db69f8a6859c8f6711cdb5b93179ef397c93bd452fe54db5e296c911f6516599aaf30d4059fe57a1d0d5cf5a733799f))) (.leaf 0x32f6567e65e7fd4165b8f16cc217df19db36dbecfea7 0x631036abaabc1d44a45eaae045775312cd3a16073e10b924181de974bd08cebcc63e70effe7b815e5bf5f) (.three (.leaf 0xfc7a47504a977 0xccd6b7f0cc7453fc9116861d95aeb2095f3d25319baed1bf0d99c791c16166b3210e2befb1d37a1f32f67b05a1e9c4af06e12c34f2087898e08e0a64a59c37b6c9186c73034b9c002fef2a36004584ff3b109173db270e570a4041653b463e70effe7b815e5bf5f) (.two (.leaf 0x2b3218517c6ba60e382714dc619fb678ee0ed368edfbe7 0x282c4ef55cd651b144abdfd891ef4003a0ebc2a7821a278406cabcbfb671b5a45a86d411f159c32e5b2de323bf08a56a1c9f403f7efb65fb1d60b720f6be2b929bb1728feacf51decdd7d7b0984371b97) (.leaf 0xba00a78410594a35cfea7 0xd522cf34115f808a7b712bc97063cfaae128c4b3a91080ca1e86fe25dd619ba590918ef91c8cb973b5a1ab148487d2192f5b783c19a7ebbc6d400360dc78aa593a0d431acda9e71e52f77a283d)) (.leaf 0x8d1cfcc68d 0x28ce0fcb9aefa69480c907736c7097b50effe7b815e5bf5f))) (.three (.two (.leaf 0xec35f07e289034c740c117637d 0x3896193bac0eb98e4e62f9c7336b8481dbfe0890dd3d25de94dc9fcc72852ae162a08103006e4c99f259782e477a51e015e5bf5f) (.three (.leaf 0x135a79b70c8fb547 0x4699fb1143780e9520307380d5f71c36dd2887a51e015e5bf5f) (.leaf 0x478e69d10a7d5c2547 0x9edb105b0baecb8a2def1c03b8bc04dbd33e287a51e015e5bf5f) (.leaf 0x5eaddac1b68d77 0x17ed54caddefc11e9fc67a6042cef6c36d07be503a668363c566f961a2ab8201bb303d0d30a2210644e79d60bb686683a18337f92e715471ad13be8188abcfb065a1d33de07535ae3fe2d5392887a51e015e5bf5f))) (.three (.three (.leaf 0x25ac34f3165f577 0x8fbb7f6b8861f271333a6435fcca472951fa1c8d51b4dbd268b1ae3693ec642a689b4c0dbfe2ff040ed5b63a487c04fb43854b6b27d) (.leaf 0x778cca02f370f3c266f65f577 0xa7ded4e78a203da66cc5cc1ee7edbda6c9ad95ee94a7237477239fbeab7842fb6a07cf49bd1ea8a2b5c52c64fa41296c911f6516599aaf30d4059fe57a1d0d5cf5a733799f) (.leaf 0x1ab23320268d 0x111489f0009e68c6703d3f1fbce6f831fbcf725b8cc5c853ab6b7c82ee7de1319bf5f)) (.leaf 0x31df44150be 0x1d7d406a69cf45901f0e51b02e0683d067e7e66680a6cc1c1ab66ced33e259ef22d4a250d53f77404afa0a65b814a1ac34e7787beb703a2a165e07ff0999c3978957d0bf486bd31a51e015e5bf5f) (.three (.leaf 0x41c20088674c129f7107 0x18883152ac4bd710ebc1200d514694d245e821343507ab539975941cc09c78730f7) (.leaf 0x279676de51940b1b8d0574059d882fdd2d4ae77 0x2030b5bb9eaecb2052cb011186d8ea31e9a7e58a15c83d1240056fec60576b954217c352d017e9f84589202a954e3fa4de7a0b1c8270f703d98f862ff2c02d4a12110aba39933344405202a0f0d5cf5a733799f) (.leaf 0x28ea8f10a1a7107 0xa5cab2481136f16fdec1a075dbe3b34e740b130f517d7e59e053ec4856539975941cc09c78730f7))) (.leaf 0xa8285f1e60db59b9ce2903d85c2547 0x33d43b97a2e1d19ea27a84e52b512d6e25c3c91441f7d5affe0e422a2f6c8dac596b21a6a1cf14127c10678c3a977))) (.three (.three (.leaf 0x3d27658e34fe505316cf696177f52bda6b6c0ecece1b45ca2993da7 0x122e831c27809f4af60f064d58eed381ca14132886e106c) (.three (.leaf 0xb52a7e9cc8faed08b43d656de40c740695b993da7 0x7fad6ef9faa2e35b69c1f75f95d2e9ff51b88823f32ad5dfda76d60f6db871e4d933b0419f1d887055e6e) (.leaf 0x58942be309bde3ec154e18da94d 0x3ae3ef2479c51fda31578f1e11cf54a4b4b7951d887055e6e) (.two (.leaf 0x5987fff68bf8cf06e6faa1ceac002be579c01916803dea7 0x850fb7fde6225efb33da5de69977eebd7cd5a487683ba2c8f2c2178a25b2f25c796f22e8496aaff662aaac62742677b4e877814e8728a0e1f899d55a5236398954c4c2583168b79a46fb4) (.leaf 0x397a9622547 0x7d6b2bbdbf7d9a46fb4))) (.two (.leaf 0x158d76894d47 0x8a22a278f8358b4ca4cb2106a1619f1d887055e6e) (.leaf 0xb1a47a98929ee11479149b6c6eb96c0fb14a0204cddcb94033e6c43993da7 0x1c1ecbd58a00d763edaecbd2f5bbf657e48054fa2e85ad7cdc59949619f1d887055e6e))) (.leaf 0x1fa3c6a8c6 0x68db481f85996d77) (.leaf 0x1528fd84ad756d85541cd4d 0x37b43afff6db13c24190c58c900cf683c50c92d5a2b3244b0979f334b5c7b4))) (.three (.three (.leaf 0x1fa3c6a8c6 0x68db481f85996d77) (.leaf 0xf107dd064fe6eaf7805541cd4d 0x3d53c864719e92158f499d0fab6feed02a48ad27192fe70effe7b815e5bf5f) (.two (.leaf 0x602be4d98ce1c8b7400339a334172862ce43f1b84d72ce9322097ce7 0x209313a2a2ae204f88c2865c67782b97403f58addb40b5def094bf285b885d82841373a1687055e6e) (.two (.two (.two (.leaf 0xa313b5bc5c5b8b90d2ca019bd97f675e4aae28d875f2fc29656827 0x307c00de9d00f483d54526757ba84c266c9a1687055e6e) (.leaf 0x1a3c3c48acc3758a5fb2b502e39a04d2cb76d6827 0xb8079fa7774ec988cf60c4fafba60c9bf9308f2817f42439cdda64787)) (.two (.three (.two (.leaf 0x286b3aec7ff8dc66bd10d42a3f42e61ea26c822461e73af5bd157c051fb34ceaa4c7c3fe26488c822049b4e7 0x72dfca51f0f99e54cc3a15663388637c9bc4cb755c390cd0e02ce9225d4a87f91a2e0d68a914c3e5f46e8548f802c08d07) (.leaf 0x22c33093a46dabd65c3f255c7d189a084ea47c3fe26488c822049b4e7 0x1496344964ecf98645c70d6eb79a6cf4fc8f5c0448eabf5d97a374c9f1e6de5f17c5b709db5f536c5207d3c1c013719b49a5f46e8548f802c08d07)) (.leaf 0xaac7e07f1057bbf4c6dfd3ba68f0785a5c5b47f0b5ab8a45a86e8abea262cdd17d318990c1e29ee6dec91d6244f3bd6090adb5827 0xc452ac6f69ac1b8b7181ed3913b8ad8b6fad7ee15aed478efd53e63d5cdc81dd7ce07ce4bef2a88322335ceace6577) (.two (.leaf 0x80e44f598a8a37a8cc12a385ef3f7f2212e662b409bf38a70e47c01a4afb1e827 0x7aaf097776095597e98145d66d0eda0e95322b3b6675675ead0fb939276fac69811d7107) (.two (.three (.three (.leaf 0xe2a7eb96e697c60565a1bf8920bd217db3e60bb424d6178c65e5b749537df239fcb742c69c746c01a4afb1e827 0x2fc73a3cb661d169d87035cd00469811d7107) (.leaf 0x12c09fa38f24db9e119f1b7b474177343263f8688ab7d730608e77 0x5640a3211db957c5fabfe035482109811d7107) (.leaf 0x5954296b950225b39dec5f3bd08f4a06a7cf78ce1ebd1ac9d57990c01a4afb1e827 0x7a177e0b71d9fe6a700c2945e9811d7107)) (.leaf 0xc852c8c0f91c63771025e3f259306584379244130acd1727ce5feecfa0c9d57990c01a4afb1e827 0xcb1cf758c6a3dac292a45089e52214482df337ba772c84d1228930d39ea389811d7107) (.leaf 0x3e15c8d18d3ad5b706a00a184c705581a4afb1e827 0x3ab5cea38dd0bef493c5ba64b3f248d68b270ad6f1c811d7107)) (.leaf 0x1aaf25867da001bfc5eb7d35b870426604e7a001a4afb1e827 0x336588fed14e66dd092fa079f1d8268e1cad811d7107)))) (.leaf 0x1e7dd41f5f077080af37779791a9582ced6ab39d0791edcd6df0d2b65af1ad4f61262a52c9f339f4ef3a4434244cb76ba64722d7e3bb699f8d080fb84d72ce9322097ce7 0xf8ef85f4d6027c54a004cf799745a2cca2eda595a12dbe958b34fa259bbd7bfb7cc317c0fcde785da6d0c05dad4113a1742742fa01f143a51f2c244a16120e0db273d834edcae436d5ee671995652e0648d07))) (.leaf 0x515e50247e3ca2d21627 0x397685b8bee7b2ab6cf05936efe841373a1687055e6e)))) (.three (.three (.leaf 0xcb62a5f0b17edd453c95cce01a0d 0x12d3ccd88c348c510f71b1d2ad1a7e29c8a2f7d28e50eb27d) (.leaf 0x41e7af01a39f71f994255520ccb1da13e 0x137a26cc8e6d684fe29f61b5baf32bff0257fcf089034250504a8ba185b82e20975d28e50eb27d) (.leaf 0x405a2c02667ae4198a70924cb1da13e 0x1730f42980bee92b59b4d0dd7a28e50eb27d)) (.leaf 0x397759c413e 0x17d21a0b0dd46e168f8fd81fde712b2fda2c5f95e93bd40d9472728dc3b48a081b7d2fb4) (.leaf 0x10b468d 0xbcc089eee873be8a287eb8e50eb27d)) (.two (.two (.leaf 0x1ce1f7703302024eb6b04a91800730639767067ee3ce8a71830341c88e034f2c6d4d6a270a0f682e30bbbb250358d6a874d34e5a7 0xaa8434687f182681848197554e4de16020265aeb55e3bb3427c0acf215d067c69898ff51067e4190e692ae863e928e485ec961cfab19efc51eb9088fc4cf4eb787a24491ec9c5fc3bbdc34cf803d382ef4ad0effe7b815e5bf5f) (.three (.leaf 0x5e781fefc94128e0522e9ac3841c9fbcb557a1430a00ed342111d528956e44c12352615a5f3da7 0x14112927669ede81838e5ad7cb01835d24fbf24f4cf6bd79013a27f49882b03f0e0ae4af48de7df22e84e4b62941d1850c44ef1dcbf1f35d2c59ece88e9015b60059d95ff68cdc70c475739013cf262fa4257e9e0ff23836220ca7192fe70effe7b815e5bf5f) (.three (.leaf 0x24a62dba73bdb7b6ecf5aeeece251230c0b9f3afc5d3973bf46712708c677 0x5edfbba9558eb470cd55f1cee602457709df6b8ff529ed97835a4726f2c436945efd53c0a962f5eee8e3639dda7) (.three (.leaf 0x6c3612f4b1be 0x3cb6ca670d6da023f4280aac0e3502ee8e3639dda7) (.three (.leaf 0x55eb509be 0x139769fa3b316298807ce8f4c82044a42ee8e3639dda7) (.leaf 0x52571c6 0x94aa866ce069396ee) (.leaf 0x562e0b75ef7f11aa23b0b71ac3f2446982f2e5f213273457b1dfe58972dfa75f4bc1fc50b5f93da7 0x2791eeb93fc45bdd0e89e55e2e3f71319ef839f044d95cf002315a6c3e1540f5eee8e3639dda7)) (.leaf 0x17ba7e3401ad1b02b076394736d68d77 0xb453735679224a0aef7262917ca6508559f63b3541c6fa9e60cdd66faee)) (.leaf 0x1c6f58f9b36036211674cf5fd7bd9f61fa9e92de3c65ccb397aef4ce1ff0be7 0x139bf2d658cd7103d6b55ef7343d8e85202d7b60e24aa3dc71c49675dec6f697de509e1e2445a95d589e2f5eee8e3639dda7)) (.leaf 0x2393e58446c969e0792fab4e466abf7112b8a6b0f66d170e3f702e1c0a6e42f27982baf5d0b0edae8615915f0be7 0x778273a9cddea36b77fc0d6e69587a22b65ae8775b47e583b5e3ad1751e481fd061b4fb85e62dff896009fdf022c3a1f62b8ed37e885caf1ec276dc0c19ee37513cd3712154344))) (.three (.three (.three (.leaf 0x588be58e8d7bd6da46e90a28b7d 0x1c254a4890efdb80b0b09ee7b4) (.leaf 0x11b14a414760121d2d4ae77 0x120d8f90f311b5e347a944a4f6abc116a6cc1b517d73682655394394f7e20e8350f59cf7e80178bce9df57fa2d042980f92dd044e6577) (.three (.leaf 0x1ac1fbe599e5 0x9018a603ddd140a496ac2d7b7228516fa5c08849c178ca7d1b100c8367c5a2ed24cdbdb1e0eaa0a321dd7e7c34f423dd76848ea6577) (.three (.leaf 0x23ffc6 0x36d5990d76b23f4fbaee) (.leaf 0x35a0a0eae1436060548c9a398e26641e1ed78d46cd3d1e 0x7c66f67799ec879ba6680382965ee0a7fac7179d85e0e56f6ded20ee) (.leaf 0x8415f89b319a5d660e4010fff88aa0427fe18035f2c1ba5bfa4f7ab23479b6dfbe7 0x223b5c43e3e0014d1970a3175207cdce9e1ad0121c066d420c1d507ec83ee7314c263bc4b31fdbdd498e33341c6201740d28d77)) (.leaf 0x1ac1fbe599e5 0x18041bab4fa344b464be3f5453db89afa2d38320d7dbe9ba7cc3b38838420e749055a32805dd4f8780b83d2e32f423dd76848ea6577))) (.leaf 0xad7b6358f9273ad28e62fdb85c429b73cfbeaf8d97cb3634c97ce739f5ced89f516b39ac3a554280f732501e2db1d4247a7280bfd61cbb8677 0x346a895018e23eba7d70a91845597aace10d1aac5d7debd17df597603525d5d928bb1c92f992ce6577) (.leaf 0x5c930b3d9f26dca10991c0c7d3ce7 0xaa9b7f916491cf3afd3d8e2fb03b1747d399c8ed30b5e115c6d1da831ad20ee)) (.three (.leaf 0x4a8ad4f745f5060baff5a9408935a8dbfd4481e3c65ccb397aef4ce1ff0be7 0x269663e3572e31da55b49ac82b84db3c223957cf427433ede8aaf922d2f5debf5c09d30ddb9a519bc72bb031dc2ce653d46181d711ec989fefb7f4a46d6752d68dfcb29dc92495197fcdd6e2002bda8b4c36ef066ffab5e1d86dee29ca1f16944e) (.leaf 0x1ab22f9e6d4d 0x5677adcbeaf2d452d68cd1f9056c971fb43f37bbdcc5d9d497482e22ec1e7be0a034e7d) (.leaf 0x3331c4e1a57aa5b22b491abe9621b6ae8615915f0be7 0x33907ab46067514e1a908f63e2b6c71f231290d2616fe2e787f41e9fbf480b701249d7e321440708e7b4)) (.leaf 0x7f16b1b86f27c30daf51e249d7c02c0e40bb41d0f2cdf88fcdb1d528956e44c12352615a5f3da7 0x2b8163f18effb9e47ba5b8826df1aec86c52db81d689b8ddacd007f51b4699b64ad31c3abc89ac7804bd3773d25d6e45a8b3008852a4cbf7b5fbcf739013cf262fa4257e9e0ff23836220ca7192fe70effe7b815e5bf5f)))))) (.two (.two (.three (.three (.three (.three (.three (.leaf 0x3c10f49a590c6 0x15ddc8567dd330bbf6099e5eba606b2e445e8a55bbaee) (.three (.three (.leaf 0x25e6864e5fa00f8def6c1650722e00aeedf47 0xaa0a47ebad800a9fcec4f1435bfb) (.leaf 0x20158f06da13f5f14321d70f1c4a2ba92c0091e 0x1a423274aee9263da98dca734908cb3f8504ddbbb1c1a825fb) (.leaf 0x716 0x6c459a6843e9b776c67b4)) (.leaf 0xa31c3ccaa68d 0x343d08a9eaf9f1fd83de8e2c23709d3dbbb1c1a825fb) (.leaf 0x890c166b465f6f1c1ee24c29041068c7c1ba4d83677 0x1138136fd9883e5a5c773bc155e6e657ecfad09c1d7dc02833822ef9dd2064a7d12454a7a54eed49278c43c8ce3265278d1ed8a0b4bbb1c1a825fb)) (.three (.leaf 0x872625ef3e854d 0xaa9bfcb03b67fc8245b27a8a8c1077d25631875763707f6e874bbb1c1a825fb) (.leaf 0x632e4bb0b001b60eaa8fa724a77 0x11ad108c94387353ec42a0ece3e4c521ccc08b48beaee) (.two (.leaf 0x15fb05fbe91e 0x7b9e8eda9c7040eabf188e2166ab7339139cd05a47311da2b05acb013780ffb) (.two (.leaf 0xf0e59bfb9d8ede22639abf0347 0x88159318d75250c8e9a07afa555458f69216aaab6ac3c48d1b84389bf830da9c9158d9b1b7f36743aee69e4f3e4e66264d3f9461db9504fe6cd7327d4abbb1c1a825fb) (.leaf 0x128bd028cf3cc7 0xcff17b8fb7adc05ff929673b608332b8aa6aeabccbd79bbb1c1a825fb))))) (.leaf 0x1ab23320268d 0x3a4f741551b92b1715acbb98434fd46415b1c1a825fb) (.three (.leaf 0x81bed8614b7d 0x306753c1ecf4bdfe570f0763442039fcc4a71f65cbe14b3508adde03e6e) (.leaf 0x5a45d2d394261bce87c70555308a323d8f0ed040a18afac407594e626750071a00d77 0x46a9f9c9e9e61cfe26cf33d53972fc84bbb1c1a825fb) (.leaf 0x123ec19075d38d 0x108b0eabfeb043be9cf2547ca0002a77d1fe06b4))) (.three (.leaf 0x2d24cbbbdc26ec92712940fe7d4e2341740b4c7f213be577 0x3e87175d86495cd586a75f5d21b2bc8de947600bfbfaab0dff979b59a2a8b813fb2e10596f9802b7fea0df09d184af424b762c377351146154344) (.leaf 0xa8b86bfe3d638e8d2ca9ae90a28b7d 0x1a7fc0f3f23fbb7195df094393e2d275dbbb1c1a825fb) (.two (.leaf 0x1ac1fbe599e5 0x1c76a588aa3c4c3651685af2c0480fc3b4d36c0f292e55c708025c5236a9479642617e489cdb7f81b29f424f85cf63bb1c1a825fb) (.leaf 0x1ac1fbe599e5 0x1118ecb2b571b42f68aa55116cabc9282870371aa497e195ca3be4876cb85cc58bc01df63cf5b63ea0479e398521b7dbce4e0b013780ffb))) (.leaf 0x6b1f8383cb41e9d27b04c50be 0x24bbc0b221f655c9f896a659dabd27d820b48c2e9c7be99ef73a33e9fcc03d24e2fe886570fffa4fca12b24e)) (.leaf 0x34eade83f3e 0x4a8944328d84026b3b6b56d2ecab4460493793ebca5bcb5f51ef91c6f04fb4) (.leaf 0x3ad723e806fe0f551f3ed99879d9df721cd3bcc505bae4be991089e25a7fbe6577 0x7994cb92704cca87d0d84c1467f7023cf0bd726a2141467e20e79a4d260e71902bdf95fbcb74fa261f68ae30e3c280b39bbb1c1a825fb)) (.three (.three (.leaf 0xd48e4053861b097ec5c938e809beba954b4f9c4837ab305b9af5a5d8522f7a19304b2ee6a3d6577 0x74afc0bcabb9bddf9d8320d9bcca925ad35b1ef9280489db64726032a4698f22e5c2ec81d8127af74741dce18846e2f177292d7573fd93ac6753799f) (.two (.three (.leaf 0x75791aa78a8739bd8ab58ab977a19828f04494a00df47 0x25e0740bc55652b8aeecca27fd55f281fe1dd84f97fb) (.two (.leaf 0x56559d64d74a7751b43ad1badbbb8c7e61332ec6924e671d64d6cfaabf301a06ed8c7106ce077654bbdb526b50a03b2c58b76703b498d4762b7706c65a326db7d0047 0x5248962ab3ef5a951fce2b00f9c0b6e1b885e827d89d709ee2d9c8037273fbf23a4ce50858a3264e2a5656ebba7f593dd86dba54da1c964ec5ef90bf3fc9b2b7e2c5168b1a0e01fa91210515a5a0c49f0ffb) (.leaf 0x16a40f62c83630c30df47 0x3fe124b6bdc212c99d294eb0c641aae5c05af68d2eb1b160ffa471bca8240cd5e8928daefee0c74a38096d1f3e48146d9b1a0e01fa91210515a5a0c49f0ffb)) (.leaf 0x21be651029267df7db098e6fd2e8561e8763e2f05ad334a286bbeb68b5d0e010860747 0xfc75512236a59f532b05f5d71160794d902a13c1921ddbd95bead1d4cef45b793f8000555a5814a08a977719ffb5c8b0c207055e6e)) (.two (.three (.leaf 0x3ab467b431ce3146fe522dc77edd34dd2316f63d5776dc716928f832b14d00df47 0x5edf6629cbcd0e241bc781d2b24e3159442da750db3bdb50d81cbf63bf758bce3921eaa91ffb5c8b0c207055e6e) (.two (.leaf 0x1e715ee1a4557d5d60347 0x40fcaf93ee220faa31dc2bb1cea07aa68c9a81612b1308d0e2f9d6706693ed0825bdce1554c47bed2f609911ffb5c8b0c207055e6e) (.leaf 0x36b859e51c316f760f3b2b14d00df47 0x631a8d49485ec847eeda7257392f559dd4a9b0e702401d83e641ba68e37ae14e35be5c1ffb5c8b0c207055e6e)) (.leaf 0x56f7405013f6378ac50da172440f19de30bb47 0x1960d07cc3c484a5ea65cf4069453e791242bdc77f4acf5cc9057868eb62c564d3dd5445a282b3afb647cc4d5ec081a7563320059a19f87bee0fa332b117ee2ebd543323e0e9ce4ca2c9cf2a1ffb5c8b0c207055e6e)) (.leaf 0x441df6d47 0x1041303698029ab9a6d71494585b5c8b0c207055e6e))) (.three (.three (.leaf 0x2ceb1d013b6c8c605f810432cfafb833f47 0x741ebc85babe96ad194d85c927e86c6b207055e6e) (.leaf 0x1a0d90d106 0x4d2ccd5cee9a2fc85207e980c9955f46c2dcf537a5845186f17ce45aee) (.leaf 0x99db43953e 0xf73320bc7dce30f2c1092cb798468560f589c1649514132886e106c)) (.three (.leaf 0x4960a7ced6e6a28fd1fb288324a960fafb833f47 0x1095ccb36d9207e5e677c1efbe7bff52d82e189e646f21a414b616b5617909cfb38179f514132886e106c) (.leaf 0x15bcdb46da44d4eb1d766b444cb1fb896a680a8496f79f00960fafb833f47 0x8265be6cbf70512bc74a9e1e623919ddd17436b6b60d5e1cfaf350b1dc08e9050028dfbd66129054f0f9bded23e4c688d1f84b18d853c07d879cddbf0699909df31294e9b44c196553eae) (.leaf 0x7093a30c251cb5b5091fedcf9f5a62b2179c159213ec3e77c595e2dab97bd05c1dedf4108f839472867be7649afb833f47 0x12e493e4bac08b13d0985daafed7c63ebda92878b17fae75198bc2a28595c5594a5a6f0792d330d80b246e6452e659929a8daefb64948ccfd8e26803a9c5017c7d7bd8cfb4)) (.leaf 0x2ded21585833f47 0x22cbaeb49f65fd0521524511aa36ee))) (.leaf 0x4f8a58cced5c47e9a6fc49b943028c6 0x1f60e5968cd73f84b40f88aef16f0b5b0e0c84458207055e6e) (.two (.leaf 0xd87b68edbd14c760347 0x8a8117325a7c5fca45bfdc3473130fc10119335899ad74be9eb0463eb29a5b4baac19cb5c7b4) (.leaf 0x2f9c69862f7ed1e05541cd4d 0x270b47e4bb6828b0c8d58ffb))) (.three (.leaf 0x10b468d 0x53e3cb863371ada6b5bb8450eb27d) (.three (.leaf 0xd0c61ce515a04b37111309f0501a0d 0x122e83083b8939c04e12e473fdbb4f65a6b8d74450eb27d) (.leaf 0x31df43d0b3d 0x187b7a03a7dff0ba32d3d6f176c31b6995ebaa84ad386b09bcf47fdeea0522a002c803ac8b305d35b7d136fd0d33c4f71398d943c574450eb27d) (.leaf 0x8d1cfc0b3d 0x1d8208f3f9ae17f2047de4d1d70fdb94a8111fed702173335013821a0fb41f884874d5190096190bc062b4450eb27d)) (.leaf 0x5a62f054ba024d0d22eb1900b3d 0x28f2f7bdb869b3739c2087bc9fc0079f329e35b57b9781665445bb9bef69ff7c60b5ca103409273c12dfcf253ed943c574450eb27d))) (.three (.three (.leaf 0x296cfef73c892bbbabf2020afd90e5270dd2b6d1e496ecde4c9c3c60e1b505d7507b78bd9dd40d3d33492602eaa8fe40a787c319ca6577 0x27a85bcd996e141ea910a3e94bfe60417a73017f376e1cb6bb1f367838c50eb27d) (.leaf 0x8b3d55796bafc10d12c10177f734e52a82eb1900b3d 0x10928c45686b783f81d5548af50af8487727132e95f06ccb6e60087ccdaa6e0b2bcb35f3ab1e93445624241b8978193cb2c473c12dfcf253ed943c574450eb27d) (.leaf 0x10b468d 0x53e3cb863371ada6b5bb8450eb27d)) (.three (.leaf 0x13d813717c4d 0x1068b72c718ffc66cf83f7b0a2a132fd308666bb3f016a9748ec6592d6d8003c69b6d84517c52d42903130524ff096277ef4eac05c214687c695e5bf5f) (.two (.two (.two (.leaf 0x1404e1bc6ca4bcefb4a13c64dbb96da577 0x148e97f160acacfcf7bab) (.two (.leaf 0x5fdf7 0x969b00da226a2b) (.two (.leaf 0x6db7c173db58a288236374f5ac7 0xb0072f045dca6170c33dfa32fe68fe0ea811466875a73289079114c4011401d4439c48363aeaf0375717d1a49929a00f8aa6ef790573a16632de44ddedc2881c491f7f2c2d3166b70cb) (.leaf 0x6954d091f692d393a2477a577 0x1307f2e922680f8725ac8463617f79763307a369d2b)))) (.leaf 0x2ce6028b0111edf1f6b8124c4da7fbe6577 0x12a0c63d910fafe0947a95b3802895404394243c96c566ddd16324cdd615d176c1c368c2629343470ee0b154f68f7d6b)) (.leaf 0x45bc9ac48afc7fc62ec67a60a062697292e59384f7cd06f47de4c4da7fbe6577 0x4907ebced0086296fa8f524bef7457eace37c3e214ec012f3dead79de9801c1cc88751ab29117082b6a4a108f3b3be58b8a603574f5a733799f)) (.leaf 0xbdd6a73f3e 0x1c6f3fed67d925e70f2c2a38fdf4f91a3f5dc3febca5bcb5f51ef91c6f04fb4)) (.three (.three (.leaf 0x4480ade 0x191141d93476ecbb5c7b4) (.three (.leaf 0x1198324c801d6b4b4c202c4d7350b7a76ee1c7 0x1f32d52c06e4d365fd9bba8acf273492df4bd0a1f306a4f28312f8c84c2c742eab49f1ee8e1fcb5c7b4) (.leaf 0x21370f6bd6bf99200535e6a7ce07630df47 0xb5a80c117e93fb364e70ecaaa6de6203dec630742eab49f1ee8e1fcb5c7b4) (.leaf 0x730caf22cb21b6aa5a3f5a484cfb6e15484d 0x69912c570097c4c4b1d56c18cbe8e1fcb5c7b4)) (.leaf 0x15224168e690a1deca7efbc84d3b8fe9094d3a43f09bf440f5418d998b770df47 0x51250927a318e06a3af8f4dd2627faf7304cc3bbb33e8debd7fcb5c7b4)) (.three (.leaf 0x78a959ccb093e72ae1695ffc08e8ee6520960fafb833f47 0x94ac9bd925ad76add68949aa5e8203bba50cdac83d76a0ca7a370bb27020eafff42bfbb122842d1b28a929bd2bbcf7bd89dbe2ab61fa1cc4fe8a8bc5312b8dbf1926e73b755d65aa237b0e7ce38e100039dc5fe0144f5b4632e62360119bf5f) (.three (.leaf 0x2247ca52b79fa47cd91c0747 0x59f9c5944efbdfea34d0e4982e75482deff4c1b599bdf68056577deef3b0b79a46fb4) (.leaf 0x9ec478be244c31214925ce6e04759d1952a2c0de6edccc78e686 0x1960e8d6b87f63edeed043ad3cbc4b07445548b0c207055e6e) (.leaf 0xe5d01e8b79feb01ac08b5e2c30e991f0dfd0c7238dbff0dba20f11251fe66e7ada1b17c718da94d 0x19acb7de470387a12aa24a1c50c12f1becd5e10f61d769027c8c207055e6e)) (.leaf 0x18c4591c69cdeca91acbb419c0ef45a3e11bdbe7e347ddf1b311b512131c7 0x9ea863ecbfb6c42938671b096e54a0270163e5003099cc529b8bbcf1bc39767264c625a3c125ffb5c8b0c207055e6e)) (.leaf 0x1fa3c6a8c6 0xebed6246ec9974e4b)))) (.two (.three (.three (.leaf 0x2b568f577f8cbb15358bef9229ca8896288f805541cd4d 0x4216ae796c9d1fbc2770051390c85edc92db6a976afb447505635cb2ff5118daf11264f3788c3ee61fa8e1d31628e93cb4b0baac19cb5c7b4) (.leaf 0xa8296b5443646f6f1f0ad6965c4787 0x13d10595f0174850b701f732d237a580215e5bf5f) (.leaf 0x5a5605d0e9e9194c33247f5a577 0xa370c32432eed790e329acfa6e8ce713435aab90d1361c158de3a4a318744fff8d9414a761a134e7d)) (.three (.leaf 0x14f5d186bcc211d18fcd94fc4787154ac9265248787 0x47b88e355aada76460ab3661f7b6fb6188664605afcb2a73314305921919ad5bbf1de2794d8ecdc7d52a4850eb27d) (.leaf 0x4e8d964615eda677 0x118ebe6dcb954850eb27d) (.leaf 0x1553acd8bc22299ca6577 0x1dafb5bb597088b533e85849aeae8b8c1575d672e9b398d6ebae6850eb27d)) (.leaf 0x7c6cf770235c97f38c68787 0x7420338dd996626fb648d7f34637a580215e5bf5f)) (.three (.three (.leaf 0xbdd6a73f3e 0x1c6f3fed67d925e70f2c2a38fdf4f91a3f5dc3febca5bcb5f51ef91c6f04fb4) (.leaf 0x129e125c6a3662d9eee2e2d93e8defb31b1efeba5a853dd5fe9e9c3ab8013a14a6577 0x5347eae6bed1218dc2f8faa6aa4d93d069700f54242d6ce63bf3f03a4a0cd4141f3bc59ce4231143b3749b8388d9a6b39f1d1d49362f3e223f34454e6bb4) (.three (.two (.two (.leaf 0x4bde13d9c36c22b4297c1342e07 0x625422866bfe9a3b890ae7e497cf2f80fa03c47a231188115b59d8ea74294374c63935e7385287870295bc1833c8c297a3de9d3377704edfc03d5a44b1380febec69a968db82de7c56404f6242f914cbb4770b816c6aa4ff3bbfc7e3) (.leaf 0x8eb0943cc50660c25518881cbb8677 0x84fd643841c141997fd4d6e259603cb0399b44245eed0bd3aae2dc0737a37a87de6612bca78c1cf6f2c06ca1f3e085d0ce295942d608544799a4699a7132a969df1556052a4ff3bbfc7e3)) (.leaf 0x387be6244eefb038c05a0c24278598a1fff9042af853d311933d236d38ed4502b49b06d94e507 0x959c8a6b45832571f8b8409fa81c66bdd5fc45c40bdb5ee0c494c3)) (.leaf 0x63856b9b692e21d5f368dc6aa5061ff4d0d41caa5e30e223755a7fbe6577 0xb5269dc13d13cb375c84b0a2cdf2329aa285650cc2c1ffcb5a4f5a733799f) (.leaf 0x7e4dc4c661c2ef09d6577 0x2d9b2c6d29a87a4de405316c84337cff5c32eae9fd5e3a3d78ff022c5dca76f7324f5a733799f))) (.three (.leaf 0x275d290c9d325bb03247f5a577 0x16ebdc62ef15ee20ca1a89d6625be77bc5dce031e20ec7da6ba3e3a4a318744fff8d9414a761a134e7d) (.leaf 0x52d7a6054a78871a8177761f4293814a126334bf9cfc26732c48896288f805541cd4d 0x2972bd789f6977e0a140857018be75a137904918f1db31f26a9ad52e61fa8e1d31628e93cb4b0baac19cb5c7b4) (.three (.leaf 0x19142324d6c796a3d6577 0x28f2bf7caf79f0b2e5b7933c573871cb14802fa82eba19c60f407440d1f59ea4a5340073307055e6e) (.two (.two (.two (.two (.three (.leaf 0xafbf2b4a3852167408c7cc57544acd07 0x2d374462a686550de637fef5c4a409386c09f56722ab44b775091f71f18b700478f403c315e07a3677ed7e49a899dff8dc89b5d7257c7de411c8cdb10b0846766862aaa9712e5fccbafcad0134907055e6e) (.two (.three (.three (.leaf 0x23e477 0x23e090f9e3cd8d9c8b49b149c6e268fd0c44c47740bc34fd66f72def0e7bd302b6cd8823f76a38790fa3a63124545b9d63d972358f5254e8b7945fff06b7621d1e494ce2836ee) (.leaf 0x12e 0x15404af989513dbf0201f62d8f2107c66ed131fa33f340c72829e5a88baee) (.leaf 0x269a99e6c5cb4e3853610c8315c6c8464632175b8a0b5ee45c8457106fbbd58428e3e961cd1e907 0x207a1cba5898deb049db0513bc3ab32c4fd6e14a01f7ba4c217a013f2c32f0f24b299367f6b279205bcffec8190b60c1d43512c68799e7ee4506468a8d069de053fd60277e9d5328f484574cb76ea5ff09f0a11a2220a940f88278c11652384799ce153ea890eb4288876fb4)) (.two (.two (.leaf 0x17a6746a2f00487217750c49cf819107 0x1447472810f37cf6dc31cfabdde6ffdac2b5eb8625586b28bcdd5c1047be5d946981b1c343bb0fe7a00b026fa6b9a947c2162bc25cc4d347de8b9e9bc823425fb07e8b58a61a3b656a1e477afbb18ee3f8f64e7b54558e39db962d86bcb899d109eca17ad71d27436ee) (.leaf 0x4f2985fd58cd38d0b1918ceb383eef7610e84121cac3460bcfc9cf819107 0x7340ba7c9d29c956bb1c1c318cc60d9f43f6f670c2876a38d11fb8a991a48c287e4a42c0f8afbca1373af3dc7a0ea71692198caa0eded397ca213a22cf557ee1bf8f64e7b54558e39db962d86bcb899d109eca17ad71d27436ee)) (.leaf 0x3b91f5a3681e0c3bc79ad27b4f5f950d286ed2810d919cf819107 0x1b7c34c6530b409f48cf8b397c300973cecce9979cfb2b16b2a1bacda031925a76d65cc2e51ab06df3387bde4842ec975342c4945fbe3a969dd237b9257511de3eb0e78fdf6f1f77136fa75794448c3e039db962d86bcb899d109eca17ad71d27436ee)) (.leaf 0x7d67ddae70f179bc9d2384d0b85b318acd07 0x1778bf40a88a6bebdc2cc374aa906c981addf1cf704dc16200351df92898998e382cb98a0af04949a9a6a9fa33157bef5c51fb81c8f5ba74e0922041846766862aaa9712e5fccbafcad0134907055e6e)) (.leaf 0xb4ec42b4bd22b6aea66216db7898166c108c5673028233ff9dc17090ee606a6481c4243962eaa50f6ee7a5f2bef1618c390fc07 0x3fea4a713ea291998e26e9fb4fea100c1e136eec24cad571d4ccb0dd1e11b64e4eee2f045669945783d39f4fc0c7928cf1aa7fb6ed78d478878b6bf8fe1a474ba571d8a300fe7a78aa237e21a522acc5515a275979705a5ddcaba36a6862aaa9712e5fccbafcad0134907055e6e)) (.two (.leaf 0xb0f25f3f7e4448a72f67f5e2f29196121d4e43b8f02276420ca9e0f1c415fb433a3b1351d03e765ccd3ac8cb2e10ee7a5f2bef1618c390fc07 0x3b77555dd38bfc7aa622fb8f4dc32b39daf4ed9435b4b9f63083b2e4c6888c605197adbca1c2a0782fa121a528c3094429dd7140cea6ca35d5883cfe475e44952fcee32ce2205ba6d2a6b278e1d24c3a46f5eb0c80f3319cf2bd060965ae305f4f66862aaa9712e5fccbafcad0134907055e6e) (.leaf 0xb69355815145181aba8ae5997946626f597efa89a073fbe406ad4e0fc07 0x1d0732aad2ff44c76faee038db00006a5021e5a4f17b87152e490ab404d37a34fb137abd14e88be3c06b1dab8f6b23276fc08eb51fee1c82394338894c10aad79e2414bd96c4fb2888b9d3df55262a1c1fe62693aabb13efe661e7af5eb0c80f3319cf2bd060965ae305f4f66862aaa9712e5fccbafcad0134907055e6e))) (.three (.leaf 0x1e4b4886 0x100eb4f0607e31939c007081d4dfcc99a877107055e6e) (.three (.two (.two (.leaf 0x69932fe0b47817e3bcae6f10987e47544acd07 0xf38631e684f4cd3d128556e564a38439b2f34031756c1ff8911e8b30c1bc00953d50f6dddbef3629153e87eed9b7107055e6e) (.leaf 0x2c6f77 0x3ffa4fd63135f8230adc02a143a13093d9406806766153e87eed9b7107055e6e)) (.leaf 0xdfc3a3fdc9d18c4bc721c05db02f2d2521ce1deb00a8e2eab3cefd3f76a5bcd14c03c13bd2367e54c3babb1f2807 0x258154caf06d5c7f1eb358024be3da6879a5282b54302d671e3372dac660993faef62e2d4992d4935130f4091c1303973487f026e2414aea1101a4b86504ec5a8ec7b4ade06de1b5f59c2be717fa2b24fd0bccbafcad0134907055e6e)) (.leaf 0x50c697d 0x394abc664d24b327afc869f8bd79caa701856b5bf40a34ceed81bc435ac4dc7d5bee87f0df5acde26e782aecbeb0d307055e6e) (.leaf 0x6ed3e70fcc03bfa994d943fc4bbf44d9d190349267d4c082944acd07 0x3652fe654d6fa09acc5e534e983bdd0ecec243c762b2a7f7d12c878523cc1978b0a2d2b6e76788b93de181ee39ea5f8977f49a9cfd9d3cd2d2819c967449ef2ef42f2e39ecb441d2cd98eba35db9135e118bc0963e746eb47b17465f4446794b8964f2193efcad0134907055e6e)) (.two (.leaf 0xb3be0d6df68e0fc07 0x2edcedec59f2f8645016f5323f3f7e44d5c664848fe89884fc85f91ea1879adb8a9963c91dd4542bf27c186f5ca8f809303be0d24e1b8bbac518d49f705f1c69c89448058964f9c82f8a7b8d8e94d05bd4ece54978bfc9d410362084013647259d8123b524506945e087163006e223b572a2b24fd0bccbafcad0134907055e6e) (.two (.two (.leaf 0x47b88de219c18eb607f7823c4ac5c4a7cd2f6ebcd07d3381f5d5371e17a401fbc502176508d1ccc40c06ad4e0fc07 0x107776056e6d9ee8e3a4f0ea3eee843ac34f6293fec63db1776e98c45236fb2158d6d3e7f28f131da6bdc5ad9cba0b194db43b943e7c638551ac953d50f6dddbef3629153e87eed9b7107055e6e) (.leaf 0x2c6f77 0x730caf36d1ab8dfcdf6d78c0a3f107055e6e)) (.leaf 0xc63577 0xa7b4d972373f3323d13bbd6b18215b654f93fd6766153e87eed9b7107055e6e))))) (.two (.two (.leaf 0x3b925603836704e663db46f6ab0982707 0x8b1257e243dd9c4717a3af3275276b6803755a63a0f3176208a056f9c6857536795147bb0049e8aa4d3ca9db0e7f1a449182e3a9b95a0f4e00fe47955701580a2cd0fee12c3641cbccbf5e3d6209399b6494538b725684964f2193efcad0134907055e6e) (.leaf 0x1499a1158b2542c624c90c762ea83407 0xe28dd4f5da23c068f5622437b5beccabac26cced6122f39db6f5fa64e6d94b2c5e5443cf277fd7769321f5266e)) (.two (.leaf 0xcf23439ce41d10577 0x4a28a684dc3ebe57ecc61f5266e) (.two (.leaf 0x14054293434412c6788ea866ae80982707 0x8838bd452c724fa0ae7151694120f15175c262070f49f2b539ae626d95f28d7f69d2a85cf9efb6c264100d551021d8e5db18bf1bc20967c0913edf3faa9a51cd77490aab31d02c5c44b3e38d8c8619f1ad696303b0c82c261474107055e6e) (.three (.leaf 0xdb6b5a1b53b3c7ccd6690a80c0da97970efc0aff544acd07 0x25ed5316d3d6125f00f3405fd3f882cb37f3ca9a5136d0a30f86b7651bc352f558b58a1401aafd53960f4d8da848767824c6c0c2acbb3f79c5c58beae999a3f3bca4d675b13f2e812dd0adb7ad4d5f51b0c82c261474107055e6e) (.two (.three (.three (.leaf 0x2d97 0x112bc9f4f66f700c404e90675ecc219ed97cd8f6c02941b242862f294e2582bb14ce2836ee) (.leaf 0x12e 0x6b957b8f472b4896fa29ee46a8a828af1cde47981a3d3adf63a829e5a88baee) (.leaf 0x69912cd0fc015a3da0ec35d574c897f33f4407 0xb9d5312b681f7b6aeae91b7e57c767f77285aa3743658fecd3f38946e18ed9ffc67438f921ed21b48fc2a7388d7132c8cfb7f1bd9738f42c1215444cb13bc9eb43659ce56a2ecd0c74a6dd57fc0a4cedf08370eb4288876fb4)) (.leaf 0xe446d95934be0fd830d8fbdff1c01cf819107 0x1ff529d29ee938839ce615e3bfa4ce7c3a5321388662759b2a3b288814d97a8c03830c84c13b271a2b4f605672d4ac49713f69844c11fc6f2d061e895f23def4306aedaa1ba3cc9744747062f3d82cfa928d71d27436ee) (.leaf 0x26e1b6154f1ed624f18d3bb32925b318acd07 0x2eb7cbe0070f12e77c0e7487ca1bf6ecc41563ea7f85af5c9de2ab516542214cd75cd6b61d9fb111de70f05738c17c655bf419e118c2f319f1ac81f342ffb55968b735f28c02ce3df51b0c82c261474107055e6e)) (.leaf 0x460d977 0x2966798779da92864605fc2193e3beda2a83e64fd890dd238429eacfe03be4763ea6c883c4c2b01f6221ad7fdebb9c532f25fef342ffb55968b735f28c02ce3df51b0c82c261474107055e6e)) (.leaf 0x510cc86 0xbe65ebaec490175365cc14bcc7fc1556716d4107055e6e)))))) (.three (.leaf 0x1946b9e376dfd2c8e07 0x197135057c9a850f3e1afdf2bdb230df7bffcec5e3dec84c0a901ad6874c895009908bf47cfc73ad4cf2193efcad0134907055e6e) (.leaf 0x613e31989bfdab87d9ed38ac57312d3dda99e292d2c8e07 0xff8c34117a4c86c7ad24b182719249685c4fa42dc96854f7ec4bb8bae2dafdac11985ddf69ce0494057769321f5266e) (.leaf 0x6c467d7fdac2a2d2c8e07 0x302427abe237aab6bb75f100e4514bd2ee109eed40e03c6a86b524954826e8d5e526cd6e3fa225abfeb5878ce0494057769321f5266e))) (.two (.two (.leaf 0x1c9d500ea10232e1d8e2d5b960f678c2a587781e47798b67a1b4cfcfd8409e0c6d833eacddaf5032457073b2f48a2f625ed73ca78e627f70aa8f99aff07 0x211a8bca63993fef04143e20234972972aa063632d93ee1c37139d70f8895d7f638d3877cc35ffe636f8b17ea7f987041aaf1de3bac225a509cc868f5c3) (.leaf 0x6fa63df62e82b3b82fadc017f8e0b33d9c1aeda520e0932b43fd8e31eb6916ad1fc230e6191221de0da90b7553140507 0x250648c34387fa3755c768d29a3e3928bdf9d422591c9bf8cbe4bd9602baf041aaf1de3bac225a509cc868f5c3)) (.two (.leaf 0x9a79219f9c0db5e2c418577 0x441af01d732a2346ffe59f8cf542ccf23307055e6e) (.two (.leaf 0x7f689b3536ac3535f627f1fb45d6394b8577 0xeb915306e40b6db3168d898df44557d284bd3c1eaffd52a651f90a3a8e8e14eb2351b4b6868f5c3) (.two (.leaf 0x18214630aed7c5e92ceb0b7553140507 0x23a5d69cc11246bad0628307d01dc3a8b6c913e683a0be2b0cbe9240e8f221850948bdd2332fe9466b1052730c6b77bcccba98fd5200e2e750c6b719a9efa1ac3b6871e92120bca8c38fc06b2351b4b6868f5c3) (.leaf 0x41975c9b5b6079fcc4efc60165d35921e58637b540036db8e0d4a8c796f5efaae61c57018e585f157f8907 0xeb915306e40b6db3168d898df44557d284bd3c1eaffd52a651f90a3a8e8e14eb2351b4b6868f5c3)))))) (.three (.two (.two (.two (.leaf 0xf57e027e5c18577 0x16b1d0304a19726644c3e10bb153c0f9cd42ccf23307055e6e) (.two (.leaf 0x515e502341b1394b8577 0x7b7f50a2ab4c85676c08875b5829ed3f0caabca25851dc0905174abcb230c362e76e8af5b4293813c94a6d71809cd553f657943e480d4f9badb87f300470bca8c38fc06b2351b4b6868f5c3) (.three (.three (.leaf 0xb24276d09e0d3df8907 0x49b4831a8d3a7d16f562946f830f079a51d9caca6fecd74ed178dd3a20bbcf4be10616baa6f4ab5be5ba3e3a5da1ac3b6871e92120bca8c38fc06b2351b4b6868f5c3) (.two (.leaf 0x2e1f3de0214142eb999107 0x44bb7a02e26cc6912fd31a068418fef81288476820e1c127799779e23447d6ce89ccd83ce0dc599f011449b0d56f9b57f562e3c6f890d9aae163508eed16c9980eb2351b4b6868f5c3) (.leaf 0x2a388acb28faf929ae83610ff807e59cccec1529cee3b1eab847107 0xf29d19b582da733c3bc6f2983d3153fc9f1bb5135e4f398fab52a41d58adf53ecc3ed78a84846ba069c1cf71a00f8eb2351b4b6868f5c3)) (.leaf 0x32 0xed35e2f0043ed23d8e27b4)) (.three (.three (.leaf 0x494aec9610e7daca649c0bc44aaebeb7dbb50b258ffe3fde62a24852957e7831252e6f3f7575f22907 0x1824bb66a2f45cf4e2c7bbf627e1f15a13c4b471ccf4db43b881473990fed770b0533eaee3f8f113bf2b72a50ebb4d2120bca8c38fc06b2351b4b6868f5c3) (.leaf 0xfa81ecaa62e2707 0x50352d378f8e32d362692fce9ccbb228f4446c05b87fb2f279aac34a1a7827476241b90140870b03df4f7093519786a0dbc9edea3018d9c2077efc422114838325df08103e699a4d04b8fc06b2351b4b6868f5c3) (.two (.two (.leaf 0x102f7fbbd6e9e40619e406022efa7353118107 0x16b72481cd0c7f07fd7fcdfd1f5a1f54ccec6db4e26efb0ceb125b00027446251b0df5457f3c6a51466153a0e1ab5791413809a010e46076a3306cc397d374d740585aeb2351b4b6868f5c3) (.leaf 0x56ed381cd860faf748ef45fc9fb7249b2e2707 0x1177e91599923426a1635b6f99a9bf15e9e9f77df5ef465cf1cde932026b6c2c6afb0a1b2872b012f70aa105bd374d740585aeb2351b4b6868f5c3)) (.leaf 0x7574ca2b95a01c53480cab307bb82fddd98eb9fa282966c2fadff65b38f0398dc719ca073749c19b5207107 0x1d860ea750a7f5af63df99770c4d24e444326036910bc625e7c2a7d955b7a0c08cc097927d77c2ae155633e5557986d00b37fa44390cb26bd088b492bc0aab3df2c01e39db7fa5b22446fda08dc032b4b57883a49761a08b9bd374d740585aeb2351b4b6868f5c3))) (.leaf 0x4e1c1bf5a3015e5fd0fa3250c118907 0x36d534248ce67ef4e3bf60cb876b090070df8e6d68c70147e0d51cd3d288928204a2ad97c767e3c96a8c305b516eb2351b4b6868f5c3) (.leaf 0x4abca8994b148391ddc769b2e2707 0x22cc41901958d43b998b23aa91cab60588a7b1aea57eb585aeb2351b4b6868f5c3)) (.leaf 0xfa650d7393e8577 0x69c0077bf002f2b3d61557d2cd9e50113fe354e1b71eb3606b2351b4b6868f5c3)))) (.leaf 0x36442bd0632659ea2317ea98d1e8b02270e4eb0fef6a929cde41eaed5fd057afeae409f540360948d1e0db2d2b4011acedac0690aa8f99aff07 0x16136fbc59d780ab978d59ab961f898df225a3b6475f8e9036d5a16755793449b455b006fa47c5ceae987db435d51bccc07c9574cf8103bb9a1d46e840008c0e39d5d71f355ac6b077cafbe20411287cdba2cdb29c0ab03813f02360119bf5f)) (.three (.three (.leaf 0x44773fb8ec05012638c99f661f795d9dcae26a7a11fcbf6f23b69b2e2707 0x3b7ee9ecf846cdfdd83f98bac243fc06bd06b3f84bc5cae2fa44db2bc473449d73b8976e3d65b4327cd03b307055e6e) (.leaf 0x17b9d35f70c461338bac8c769b2e2707 0x1efe6fe4d7b2375b69f908dc6d493f9b99691648a0e410e25ab83fa3733fcb848338c0df10f3d9c3b307055e6e) (.leaf 0x4825b0c19faa8635330d0337e9ece2a72d6acd07 0x1edf0ff3041689b5bc706ebc77068ce40be53a7cb8aba7281cf2f5b2e8a4d323e3fa9d07e0aacb1d10f2e23454)) (.leaf 0x3075e29470577 0x130ff249d7ded3ba65f3984304d86591b9fb3859c3b307055e6e) (.leaf 0x50bd0c6 0x1c3b9b5b1e4d01c902e2ae3bf27658074c4a208fd9884a7ef628e30ed0134907055e6e))) (.leaf 0x317b733848d77 0x1611d483554a6441c25aa36ee) (.three (.leaf 0x2a86 0x1071c51abe07b1b02213b8a7ae8e541639c8f07055e6e) (.leaf 0x47308861106 0x2f568ebf2604a8b77cff0b1ce05ffa13100f537a5845186f17ce45aee) (.leaf 0xd7493e 0x101286cafb72d7b82a903a0748c33e221cf2f07055e6e))))) (.three (.leaf 0x1553acd8bc22299ca6577 0x1dafb5bb597088b533e85849aeae8b8c1575d672e9b398d6ebae6850eb27d) (.leaf 0x34eade8f57d 0x2458ec353f5e9cb670baa5bd85cc6eae39ec77d428cd10a782e9eea5a6400c8f2c36d9a7a850eb27d) (.leaf 0x55eb0c677 0x21e4fe62a3dd59d42f7e850eb27d)))))

theorem cover_ok : check cover 1 2 = true := by decide +kernel

/-- Subtree 2 of the 667-progression cover of row (3;2,5).  Stated in primitive terms only, so the
assembly file composes it without sharing any definition of this module. -/
theorem chunk (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (t u v : ℕ)
    (hk : 4 * u = 460 + 576 * (1 + 2 * t))
    (hv : 3 ^ 5 * u = 1 + 2 ^ 3 * v)
    (H224 : ∀ c a b : ℕ, 0 < c → c % 288 = 244 → c < 3641 * (4 * u) →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 2 * b → b % 2 = 1 → (P a ↔ P b))
    (H303 : ∀ c a b : ℕ, 0 < c → c % 144 = 91 → c < 3641 * (4 * u) →
      c = 2 ^ 0 * a → a % 2 = 1 → 3 ^ 3 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H314 : ∀ c a b : ℕ, 0 < c → c % 288 = 82 → c < 3641 * (4 * u) →
      c = 2 ^ 1 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H325 : ∀ c a b : ℕ, 0 < c → c % 576 = 460 → c < 4 * u →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 5 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b)) :
    (P u ↔ P v) :=
  check_sound hp H224 H303 H314 H325 cover 1 2 t v cover_ok hk hv

end TriplingRelCover325P2

end CollatzConjecture
