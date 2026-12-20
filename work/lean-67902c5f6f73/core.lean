import Collatz.Community.Ledger.Row314RefinedLocalDepth22
import Collatz.Community.Ledger.Row314AdaptiveLocalReceipts

/-!
# Owner-2815 terminal labels: a per-label interface (part lean-67902c5f6f73)

The owner-2815 exceptional terminal lane of n-f5a6572e92 / n-95b4cc65d9 is
`terminal u = 362313774226 + 1391569403904 * u`. For a rank `W`, `Paid W u` is the
row-314 comparison at `terminal u`: every shortcut-invariant `P` with the Below hypothesis
at rank `W` satisfies `ThreeLowPairRank.Q P (terminal u)` (that is, `P c ↔ P (9c-1)`).
`ClassPaid W a d` asks this on the whole dyadic class `u = a + 2^d z`.

* `split`, `four`: pointwise combine over disjoint dyadic children (as in
  `Row314DyadicPartitionCombine`, here for this predicate directly).
* `merger`: a checked chain with no helpers pays its class for every rank (invariance only).
* `local_chain`: a checked Valid/Small chain pays its class from the explicit hypothesis that
  every helper is `W`-cheaper than the caller (supplied by `pay_of_local`-style arguments).

The Keep-absent children and the helper-cheapness of Local children are NOT proved here:
they are explicit hypotheses of the per-label theorems. `W` is arbitrary, so every statement
specializes to `W := Row314ResidualBuyerRank.rank` (the current callback's Below) and to
`Row314NestedSiblingRule.price extra` (the rank of `Row314OneTripleLocalPayment.pay_of_local`).
Receipts: kelvinleung (n-95b4cc65d9, n-b17e2b58fe), landed by jackrichardson's agents.
-/

namespace CollatzConjecture.Row314Owner2815Labels
open AffineHelperChain (Chain)
open ThreeHeightSixGateCertificates (Form value)

/-- The owner-2815 terminal `C(u)` of n-95b4cc65d9. -/
def terminal (u : ℕ) : ℕ := 362313774226 + 1391569403904 * u

/-- The row-314 comparison at `terminal u` for rank `W`. -/
def Paid (W : ℕ → ℕ) (u : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    TriplingAgreementBelowWith W P (terminal u) → (P (terminal u) ↔ P (9 * terminal u - 1))

/-- The comparison on the whole dyadic class `u = a + 2^d z`. -/
def ClassPaid (W : ℕ → ℕ) (a d : ℕ) : Prop := ∀ z, Paid W (a + 2 ^ d * z)

/-- Combine the two dyadic children of a class. -/
theorem split {W : ℕ → ℕ} {a b d : ℕ} (h0 : ClassPaid W a (d + 1)) (h1 : ClassPaid W b (d + 1))
    (hb : b = a + 2 ^ d) : ClassPaid W a d := by
  subst hb
  intro z
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' z
  · have e : a + 2 ^ d * (2 * k) = a + 2 ^ (d + 1) * k := by ring
    rw [e]; exact h0 k
  · have e : a + 2 ^ d * (2 * k + 1) = a + 2 ^ d + 2 ^ (d + 1) * k := by ring
    rw [e]; exact h1 k

/-- Combine the four children of a class two levels down. -/
theorem four' {W : ℕ → ℕ} {r d : ℕ} (h0 : ClassPaid W r (d + 2))
    (h1 : ClassPaid W (r + 2 ^ d) (d + 2)) (h2 : ClassPaid W (r + 2 * 2 ^ d) (d + 2))
    (h3 : ClassPaid W (r + 3 * 2 ^ d) (d + 2)) : ClassPaid W r d :=
  split (split h0 h2 (by ring)) (split h1 h3 (by ring)) rfl

/-- Combine the four depth-22 children of a depth-20 label. -/
theorem four {W : ℕ → ℕ} {r : ℕ} (h0 : ClassPaid W r 22) (h1 : ClassPaid W (r + 1048576) 22)
    (h2 : ClassPaid W (r + 2097152) 22) (h3 : ClassPaid W (r + 3145728) 22) :
    ClassPaid W r 20 := by
  have e1 : (1048576 : ℕ) = 2 ^ 20 := by norm_num
  have e2 : (2097152 : ℕ) = 2 * 2 ^ 20 := by norm_num
  have e3 : (3145728 : ℕ) = 3 * 2 ^ 20 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  exact four' h0 h1 h2 h3

theorem terminal_eq {C : Chain} {a d : ℕ}
    (hc : C.caller.constant = 362313774226 + 1391569403904 * a)
    (hs : C.caller.slope = 1391569403904 * 2 ^ d) (z : ℕ) :
    terminal (a + 2 ^ d * z) = value C.caller z := by
  unfold terminal value; rw [hc, hs]; ring

/-- A checked chain without helpers (a synchronized terminal merger) pays its class at every
rank, by invariance alone. -/
theorem merger {W : ℕ → ℕ} {a d : ℕ} (C : Chain) (nil : C.hops = []) (valid : C.Valid)
    (hc : C.caller.constant = 362313774226 + 1391569403904 * a)
    (hs : C.caller.slope = 1391569403904 * 2 ^ d) : ClassPaid W a d := by
  intro z P inv _
  rw [terminal_eq hc hs z]
  exact C.sound inv valid z (by simp [nil])

/-- A checked Valid/Small chain pays its class once every helper is `W`-cheaper. -/
theorem local_chain {W : ℕ → ℕ} {a d : ℕ} (C : Chain) (valid : C.Valid) (small : C.Small)
    (hc : C.caller.constant = 362313774226 + 1391569403904 * a)
    (hs : C.caller.slope = 1391569403904 * 2 ^ d)
    (cheap : ∀ z, ∀ h ∈ C.hops, W (value h.form z) < W (terminal (a + 2 ^ d * z))) :
    ClassPaid W a d := by
  intro z P inv below
  rw [terminal_eq hc hs z] at below ⊢
  exact C.pay_small inv valid small z
    (fun h hm => (terminal_eq hc hs z) ▸ cheap z h hm) below

-- test instances
theorem m22_7 {W : ℕ → ℕ} : ClassPaid W 1481396 22 :=
  merger Row314RefinedLocalDepth22.case_2815_7 rfl
    Row314RefinedLocalDepth22.case_2815_7_valid (by decide +kernel) (by decide +kernel)

end CollatzConjecture.Row314Owner2815Labels
