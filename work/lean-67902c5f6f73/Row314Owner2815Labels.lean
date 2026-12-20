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


/-! ## The 30 merged or Local depth-22 children of n-95b4cc65d9 -/

/-- d22 unshielded Local: `u ≡ 2152884 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_2152884 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_0.hops, W (value h.form z) < W (terminal (2152884 + 2 ^ 22 * z))) :
    ClassPaid W 2152884 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_0 Row314RefinedLocalDepth22.case_2815_0_valid Row314RefinedLocalDepth22.case_2815_0_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 unshielded Local: `u ≡ 2162100 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_2162100 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_1.hops, W (value h.form z) < W (terminal (2162100 + 2 ^ 22 * z))) :
    ClassPaid W 2162100 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_1 Row314RefinedLocalDepth22.case_2815_1_valid Row314RefinedLocalDepth22.case_2815_1_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 unshielded Local: `u ≡ 73652 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_73652 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_2.hops, W (value h.form z) < W (terminal (73652 + 2 ^ 22 * z))) :
    ClassPaid W 73652 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_2 Row314RefinedLocalDepth22.case_2815_2_valid Row314RefinedLocalDepth22.case_2815_2_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 unshielded Local: `u ≡ 1129127 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_1129127 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_3.hops, W (value h.form z) < W (terminal (1129127 + 2 ^ 22 * z))) :
    ClassPaid W 1129127 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_3 Row314RefinedLocalDepth22.case_2815_3_valid Row314RefinedLocalDepth22.case_2815_3_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 unshielded Local: `u ≡ 3424820 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_3424820 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_4.hops, W (value h.form z) < W (terminal (3424820 + 2 ^ 22 * z))) :
    ClassPaid W 3424820 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_4 Row314RefinedLocalDepth22.case_2815_4_valid Row314RefinedLocalDepth22.case_2815_4_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 unshielded Local: `u ≡ 2424756 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_2424756 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_5.hops, W (value h.form z) < W (terminal (2424756 + 2 ^ 22 * z))) :
    ClassPaid W 2424756 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_5 Row314RefinedLocalDepth22.case_2815_5_valid Row314RefinedLocalDepth22.case_2815_5_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 unshielded Local: `u ≡ 2434471 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_2434471 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_6.hops, W (value h.form z) < W (terminal (2434471 + 2 ^ 22 * z))) :
    ClassPaid W 2434471 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_6 Row314RefinedLocalDepth22.case_2815_6_valid Row314RefinedLocalDepth22.case_2815_6_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 merger: `u ≡ 1481396 (mod 2^22)`. -/
theorem d22_merger_1481396 {W : ℕ → ℕ} : ClassPaid W 1481396 22 :=
  merger Row314RefinedLocalDepth22.case_2815_7 rfl Row314RefinedLocalDepth22.case_2815_7_valid (by decide +kernel) (by decide +kernel)

/-- d22 unshielded Local: `u ≡ 1525671 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_1525671 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_8.hops, W (value h.form z) < W (terminal (1525671 + 2 ^ 22 * z))) :
    ClassPaid W 1525671 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_8 Row314RefinedLocalDepth22.case_2815_8_valid Row314RefinedLocalDepth22.case_2815_8_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 unshielded Local: `u ≡ 3622823 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_3622823 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_9.hops, W (value h.form z) < W (terminal (3622823 + 2 ^ 22 * z))) :
    ClassPaid W 3622823 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_9 Row314RefinedLocalDepth22.case_2815_9_valid Row314RefinedLocalDepth22.case_2815_9_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 merger: `u ≡ 478260 (mod 2^22)`. -/
theorem d22_merger_478260 {W : ℕ → ℕ} : ClassPaid W 478260 22 :=
  merger Row314RefinedLocalDepth22.case_2815_10 rfl Row314RefinedLocalDepth22.case_2815_10_valid (by decide +kernel) (by decide +kernel)

/-- d22 unshielded Local: `u ≡ 2620071 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_2620071 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_11.hops, W (value h.form z) < W (terminal (2620071 + 2 ^ 22 * z))) :
    ClassPaid W 2620071 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_11 Row314RefinedLocalDepth22.case_2815_11_valid Row314RefinedLocalDepth22.case_2815_11_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 merger: `u ≡ 580276 (mod 2^22)`. -/
theorem d22_merger_580276 {W : ℕ → ℕ} : ClassPaid W 580276 22 :=
  merger Row314RefinedLocalDepth22.case_2815_12 rfl Row314RefinedLocalDepth22.case_2815_12_valid (by decide +kernel) (by decide +kernel)

/-- d22 unshielded Local: `u ≡ 1637812 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_1637812 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_13.hops, W (value h.form z) < W (terminal (1637812 + 2 ^ 22 * z))) :
    ClassPaid W 1637812 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_13 Row314RefinedLocalDepth22.case_2815_13_valid Row314RefinedLocalDepth22.case_2815_13_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 unshielded Local: `u ≡ 3736487 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_3736487 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_14.hops, W (value h.form z) < W (terminal (3736487 + 2 ^ 22 * z))) :
    ClassPaid W 3736487 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_14 Row314RefinedLocalDepth22.case_2815_14_valid Row314RefinedLocalDepth22.case_2815_14_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 merger: `u ≡ 2704039 (mod 2^22)`. -/
theorem d22_merger_2704039 {W : ℕ → ℕ} : ClassPaid W 2704039 22 :=
  merger Row314RefinedLocalDepth22.case_2815_15 rfl Row314RefinedLocalDepth22.case_2815_15_valid (by decide +kernel) (by decide +kernel)

/-- d22 merger: `u ≡ 3795636 (mod 2^22)`. -/
theorem d22_merger_3795636 {W : ℕ → ℕ} : ClassPaid W 3795636 22 :=
  merger Row314RefinedLocalDepth22.case_2815_16 rfl Row314RefinedLocalDepth22.case_2815_16_valid (by decide +kernel) (by decide +kernel)

/-- d22 merger: `u ≡ 1703860 (mod 2^22)`. -/
theorem d22_merger_1703860 {W : ℕ → ℕ} : ClassPaid W 1703860 22 :=
  merger Row314RefinedLocalDepth22.case_2815_17 rfl Row314RefinedLocalDepth22.case_2815_17_valid (by decide +kernel) (by decide +kernel)

/-- d22 unshielded Local: `u ≡ 3819431 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_3819431 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_18.hops, W (value h.form z) < W (terminal (3819431 + 2 ^ 22 * z))) :
    ClassPaid W 3819431 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_18 Row314RefinedLocalDepth22.case_2815_18_valid Row314RefinedLocalDepth22.case_2815_18_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 unshielded Local: `u ≡ 2816679 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_2816679 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_19.hops, W (value h.form z) < W (terminal (2816679 + 2 ^ 22 * z))) :
    ClassPaid W 2816679 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_19 Row314RefinedLocalDepth22.case_2815_19_valid Row314RefinedLocalDepth22.case_2815_19_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 merger: `u ≡ 1824948 (mod 2^22)`. -/
theorem d22_merger_1824948 {W : ℕ → ℕ} : ClassPaid W 1824948 22 :=
  merger Row314RefinedLocalDepth22.case_2815_20 rfl Row314RefinedLocalDepth22.case_2815_20_valid (by decide +kernel) (by decide +kernel)

/-- d22 merger: `u ≡ 790196 (mod 2^22)`. -/
theorem d22_merger_790196 {W : ℕ → ℕ} : ClassPaid W 790196 22 :=
  merger Row314RefinedLocalDepth22.case_2815_21 rfl Row314RefinedLocalDepth22.case_2815_21_valid (by decide +kernel) (by decide +kernel)

/-- d22 merger: `u ≡ 1866407 (mod 2^22)`. -/
theorem d22_merger_1866407 {W : ℕ → ℕ} : ClassPaid W 1866407 22 :=
  merger Row314RefinedLocalDepth22.case_2815_22 rfl Row314RefinedLocalDepth22.case_2815_22_valid (by decide +kernel) (by decide +kernel)

/-- d22 merger: `u ≡ 1898932 (mod 2^22)`. -/
theorem d22_merger_1898932 {W : ℕ → ℕ} : ClassPaid W 1898932 22 :=
  merger Row314RefinedLocalDepth22.case_2815_23 rfl Row314RefinedLocalDepth22.case_2815_23_valid (by decide +kernel) (by decide +kernel)

/-- d22 merger: `u ≡ 889652 (mod 2^22)`. -/
theorem d22_merger_889652 {W : ℕ → ℕ} : ClassPaid W 889652 22 :=
  merger Row314RefinedLocalDepth22.case_2815_24 rfl Row314RefinedLocalDepth22.case_2815_24_valid (by decide +kernel) (by decide +kernel)

/-- d22 merger: `u ≡ 2991540 (mod 2^22)`. -/
theorem d22_merger_2991540 {W : ℕ → ℕ} : ClassPaid W 2991540 22 :=
  merger Row314RefinedLocalDepth22.case_2815_25 rfl Row314RefinedLocalDepth22.case_2815_25_valid (by decide +kernel) (by decide +kernel)

/-- d22 unshielded Local: `u ≡ 921511 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_921511 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_26.hops, W (value h.form z) < W (terminal (921511 + 2 ^ 22 * z))) :
    ClassPaid W 921511 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_26 Row314RefinedLocalDepth22.case_2815_26_valid Row314RefinedLocalDepth22.case_2815_26_small (by decide +kernel) (by decide +kernel) cheap

/-- d22 merger: `u ≡ 955828 (mod 2^22)`. -/
theorem d22_merger_955828 {W : ℕ → ℕ} : ClassPaid W 955828 22 :=
  merger Row314RefinedLocalDepth22.case_2815_27 rfl Row314RefinedLocalDepth22.case_2815_27_valid (by decide +kernel) (by decide +kernel)

/-- d22 merger: `u ≡ 4106420 (mod 2^22)`. -/
theorem d22_merger_4106420 {W : ℕ → ℕ} : ClassPaid W 4106420 22 :=
  merger Row314RefinedLocalDepth22.case_2815_28 rfl Row314RefinedLocalDepth22.case_2815_28_valid (by decide +kernel) (by decide +kernel)

/-- d22 unshielded Local: `u ≡ 4132519 (mod 2^22)`, given cheaper helpers. -/
theorem d22_local_4132519 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_29.hops, W (value h.form z) < W (terminal (4132519 + 2 ^ 22 * z))) :
    ClassPaid W 4132519 22 :=
  local_chain Row314RefinedLocalDepth22.case_2815_29 Row314RefinedLocalDepth22.case_2815_29_valid Row314RefinedLocalDepth22.case_2815_29_small (by decide +kernel) (by decide +kernel) cheap

/-! ## The 34 merged or Local adaptive pieces of n-b17e2b58fe -/

/-- ad unshielded Local: `u ≡ 3245748 (mod 2^23)`, given cheaper helpers. -/
theorem ad_local_3245748 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_0.hops, W (value h.form z) < W (terminal (3245748 + 2 ^ 23 * z))) :
    ClassPaid W 3245748 23 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_0 Row314AdaptiveLocalReceipts.case_2815_0_valid Row314AdaptiveLocalReceipts.case_2815_0_small (by decide +kernel) (by decide +kernel) cheap

/-- ad merger: `u ≡ 2197556 (mod 2^23)`. -/
theorem ad_merger_2197556 {W : ℕ → ℕ} : ClassPaid W 2197556 23 :=
  merger Row314AdaptiveLocalReceipts.case_2815_1 rfl Row314AdaptiveLocalReceipts.case_2815_1_valid (by decide +kernel) (by decide +kernel)

/-- ad merger: `u ≡ 1178548 (mod 2^22)`. -/
theorem ad_merger_1178548 {W : ℕ → ℕ} : ClassPaid W 1178548 22 :=
  merger Row314AdaptiveLocalReceipts.case_2815_2 rfl Row314AdaptiveLocalReceipts.case_2815_2_valid (by decide +kernel) (by decide +kernel)

/-- ad merger: `u ≡ 4324276 (mod 2^24)`. -/
theorem ad_merger_4324276 {W : ℕ → ℕ} : ClassPaid W 4324276 24 :=
  merger Row314AdaptiveLocalReceipts.case_2815_3 rfl Row314AdaptiveLocalReceipts.case_2815_3_valid (by decide +kernel) (by decide +kernel)

/-- ad merger: `u ≡ 2276020 (mod 2^24)`. -/
theorem ad_merger_2276020 {W : ℕ → ℕ} : ClassPaid W 2276020 24 :=
  merger Row314AdaptiveLocalReceipts.case_2815_4 rfl Row314AdaptiveLocalReceipts.case_2815_4_valid (by decide +kernel) (by decide +kernel)

/-- ad unshielded Local: `u ≡ 14910375 (mod 2^24)`, given cheaper helpers. -/
theorem ad_local_14910375 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_5.hops, W (value h.form z) < W (terminal (14910375 + 2 ^ 24 * z))) :
    ClassPaid W 14910375 24 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_5 Row314AdaptiveLocalReceipts.case_2815_5_valid Row314AdaptiveLocalReceipts.case_2815_5_small (by decide +kernel) (by decide +kernel) cheap

/-- ad merger: `u ≡ 7620276 (mod 2^25)`. -/
theorem ad_merger_7620276 {W : ℕ → ℕ} : ClassPaid W 7620276 25 :=
  merger Row314AdaptiveLocalReceipts.case_2815_6 rfl Row314AdaptiveLocalReceipts.case_2815_6_valid (by decide +kernel) (by decide +kernel)

/-- ad merger: `u ≡ 2399924 (mod 2^23)`. -/
theorem ad_merger_2399924 {W : ℕ → ℕ} : ClassPaid W 2399924 23 :=
  merger Row314AdaptiveLocalReceipts.case_2815_7 rfl Row314AdaptiveLocalReceipts.case_2815_7_valid (by decide +kernel) (by decide +kernel)

/-- ad unshielded Local: `u ≡ 5546919 (mod 2^23)`, given cheaper helpers. -/
theorem ad_local_5546919 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_8.hops, W (value h.form z) < W (terminal (5546919 + 2 ^ 23 * z))) :
    ClassPaid W 5546919 23 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_8 Row314AdaptiveLocalReceipts.case_2815_8_valid Row314AdaptiveLocalReceipts.case_2815_8_small (by decide +kernel) (by decide +kernel) cheap

/-- ad merger: `u ≡ 12914100 (mod 2^25)`. -/
theorem ad_merger_12914100 {W : ℕ → ℕ} : ClassPaid W 12914100 25 :=
  merger Row314AdaptiveLocalReceipts.case_2815_9 rfl Row314AdaptiveLocalReceipts.case_2815_9_valid (by decide +kernel) (by decide +kernel)

/-- ad merger: `u ≡ 332455 (mod 2^23)`. -/
theorem ad_merger_332455 {W : ℕ → ℕ} : ClassPaid W 332455 23 :=
  merger Row314AdaptiveLocalReceipts.case_2815_10 rfl Row314AdaptiveLocalReceipts.case_2815_10_valid (by decide +kernel) (by decide +kernel)

/-- ad merger: `u ≡ 12935604 (mod 2^24)`. -/
theorem ad_merger_12935604 {W : ℕ → ℕ} : ClassPaid W 12935604 24 :=
  merger Row314AdaptiveLocalReceipts.case_2815_11 rfl Row314AdaptiveLocalReceipts.case_2815_11_valid (by decide +kernel) (by decide +kernel)

/-- ad merger: `u ≡ 8808116 (mod 2^24)`. -/
theorem ad_merger_8808116 {W : ℕ → ℕ} : ClassPaid W 8808116 24 :=
  merger Row314AdaptiveLocalReceipts.case_2815_12 rfl Row314AdaptiveLocalReceipts.case_2815_12_valid (by decide +kernel) (by decide +kernel)

/-- ad unshielded Local: `u ≡ 3608231 (mod 2^23)`, given cheaper helpers. -/
theorem ad_local_3608231 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_13.hops, W (value h.form z) < W (terminal (3608231 + 2 ^ 23 * z))) :
    ClassPaid W 3608231 23 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_13 Row314AdaptiveLocalReceipts.case_2815_13_valid Row314AdaptiveLocalReceipts.case_2815_13_small (by decide +kernel) (by decide +kernel) cheap

/-- ad unshielded Local: `u ≡ 31999911 (mod 2^25)`, given cheaper helpers. -/
theorem ad_local_31999911 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_14.hops, W (value h.form z) < W (terminal (31999911 + 2 ^ 25 * z))) :
    ClassPaid W 31999911 25 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_14 Row314AdaptiveLocalReceipts.case_2815_14_valid Row314AdaptiveLocalReceipts.case_2815_14_small (by decide +kernel) (by decide +kernel) cheap

/-- ad merger: `u ≡ 5790388 (mod 2^23)`. -/
theorem ad_merger_5790388 {W : ℕ → ℕ} : ClassPaid W 5790388 23 :=
  merger Row314AdaptiveLocalReceipts.case_2815_15 rfl Row314AdaptiveLocalReceipts.case_2815_15_valid (by decide +kernel) (by decide +kernel)

/-- ad merger: `u ≡ 14184372 (mod 2^24)`. -/
theorem ad_merger_14184372 {W : ℕ → ℕ} : ClassPaid W 14184372 24 :=
  merger Row314AdaptiveLocalReceipts.case_2815_16 rfl Row314AdaptiveLocalReceipts.case_2815_16_valid (by decide +kernel) (by decide +kernel)

/-- ad unshielded Local: `u ≡ 11056551 (mod 2^25)`, given cheaper helpers. -/
theorem ad_local_11056551 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_17.hops, W (value h.form z) < W (terminal (11056551 + 2 ^ 25 * z))) :
    ClassPaid W 11056551 25 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_17 Row314AdaptiveLocalReceipts.case_2815_17_valid Row314AdaptiveLocalReceipts.case_2815_17_small (by decide +kernel) (by decide +kernel) cheap

/-- ad unshielded Local: `u ≡ 3731380 (mod 2^23)`, given cheaper helpers. -/
theorem ad_local_3731380 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_18.hops, W (value h.form z) < W (terminal (3731380 + 2 ^ 23 * z))) :
    ClassPaid W 3731380 23 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_18 Row314AdaptiveLocalReceipts.case_2815_18_valid Row314AdaptiveLocalReceipts.case_2815_18_small (by decide +kernel) (by decide +kernel) cheap

/-- ad merger: `u ≡ 2729639 (mod 2^25)`. -/
theorem ad_merger_2729639 {W : ℕ → ℕ} : ClassPaid W 2729639 25 :=
  merger Row314AdaptiveLocalReceipts.case_2815_19 rfl Row314AdaptiveLocalReceipts.case_2815_19_valid (by decide +kernel) (by decide +kernel)

/-- ad unshielded Local: `u ≡ 23762087 (mod 2^25)`, given cheaper helpers. -/
theorem ad_local_23762087 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_20.hops, W (value h.form z) < W (terminal (23762087 + 2 ^ 25 * z))) :
    ClassPaid W 23762087 25 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_20 Row314AdaptiveLocalReceipts.case_2815_20_valid Row314AdaptiveLocalReceipts.case_2815_20_small (by decide +kernel) (by decide +kernel) cheap

/-- ad merger: `u ≡ 807988 (mod 2^23)`. -/
theorem ad_merger_807988 {W : ℕ → ℕ} : ClassPaid W 807988 23 :=
  merger Row314AdaptiveLocalReceipts.case_2815_21 rfl Row314AdaptiveLocalReceipts.case_2815_21_valid (by decide +kernel) (by decide +kernel)

/-- ad merger: `u ≡ 11315508 (mod 2^25)`. -/
theorem ad_merger_11315508 {W : ℕ → ℕ} : ClassPaid W 11315508 25 :=
  merger Row314AdaptiveLocalReceipts.case_2815_22 rfl Row314AdaptiveLocalReceipts.case_2815_22_valid (by decide +kernel) (by decide +kernel)

/-- ad unshielded Local: `u ≡ 30234164 (mod 2^25)`, given cheaper helpers. -/
theorem ad_local_30234164 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_23.hops, W (value h.form z) < W (terminal (30234164 + 2 ^ 25 * z))) :
    ClassPaid W 30234164 25 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_23 Row314AdaptiveLocalReceipts.case_2815_23_valid Row314AdaptiveLocalReceipts.case_2815_23_small (by decide +kernel) (by decide +kernel) cheap

/-- ad unshielded Local: `u ≡ 5086119 (mod 2^23)`, given cheaper helpers. -/
theorem ad_local_5086119 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_24.hops, W (value h.form z) < W (terminal (5086119 + 2 ^ 23 * z))) :
    ClassPaid W 5086119 23 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_24 Row314AdaptiveLocalReceipts.case_2815_24_valid Row314AdaptiveLocalReceipts.case_2815_24_small (by decide +kernel) (by decide +kernel) cheap

/-- ad unshielded Local: `u ≡ 2991015 (mod 2^24)`, given cheaper helpers. -/
theorem ad_local_2991015 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_25.hops, W (value h.form z) < W (terminal (2991015 + 2 ^ 24 * z))) :
    ClassPaid W 2991015 24 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_25 Row314AdaptiveLocalReceipts.case_2815_25_valid Row314AdaptiveLocalReceipts.case_2815_25_small (by decide +kernel) (by decide +kernel) cheap

/-- ad unshielded Local: `u ≡ 6147495 (mod 2^23)`, given cheaper helpers. -/
theorem ad_local_6147495 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_26.hops, W (value h.form z) < W (terminal (6147495 + 2 ^ 23 * z))) :
    ClassPaid W 6147495 23 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_26 Row314AdaptiveLocalReceipts.case_2815_26_valid Row314AdaptiveLocalReceipts.case_2815_26_small (by decide +kernel) (by decide +kernel) cheap

/-- ad unshielded Local: `u ≡ 8250023 (mod 2^23)`, given cheaper helpers. -/
theorem ad_local_8250023 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_27.hops, W (value h.form z) < W (terminal (8250023 + 2 ^ 23 * z))) :
    ClassPaid W 8250023 23 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_27 Row314AdaptiveLocalReceipts.case_2815_27_valid Row314AdaptiveLocalReceipts.case_2815_27_small (by decide +kernel) (by decide +kernel) cheap

/-- ad merger: `u ≡ 29228852 (mod 2^25)`. -/
theorem ad_merger_29228852 {W : ℕ → ℕ} : ClassPaid W 29228852 25 :=
  merger Row314AdaptiveLocalReceipts.case_2815_28 rfl Row314AdaptiveLocalReceipts.case_2815_28_valid (by decide +kernel) (by decide +kernel)

/-- ad merger: `u ≡ 1979021 (mod 2^23)`. -/
theorem ad_merger_1979021 {W : ℕ → ℕ} : ClassPaid W 1979021 23 :=
  merger Row314AdaptiveLocalReceipts.case_2815_29 rfl Row314AdaptiveLocalReceipts.case_2815_29_valid (by decide +kernel) (by decide +kernel)

/-- ad unshielded Local: `u ≡ 12470951 (mod 2^25)`, given cheaper helpers. -/
theorem ad_local_12470951 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_30.hops, W (value h.form z) < W (terminal (12470951 + 2 ^ 25 * z))) :
    ClassPaid W 12470951 25 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_30 Row314AdaptiveLocalReceipts.case_2815_30_valid Row314AdaptiveLocalReceipts.case_2815_30_small (by decide +kernel) (by decide +kernel) cheap

/-- ad unshielded Local: `u ≡ 6262695 (mod 2^25)`, given cheaper helpers. -/
theorem ad_local_6262695 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_31.hops, W (value h.form z) < W (terminal (6262695 + 2 ^ 25 * z))) :
    ClassPaid W 6262695 25 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_31 Row314AdaptiveLocalReceipts.case_2815_31_valid Row314AdaptiveLocalReceipts.case_2815_31_small (by decide +kernel) (by decide +kernel) cheap

/-- ad unshielded Local: `u ≡ 12562599 (mod 2^24)`, given cheaper helpers. -/
theorem ad_local_12562599 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_32.hops, W (value h.form z) < W (terminal (12562599 + 2 ^ 24 * z))) :
    ClassPaid W 12562599 24 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_32 Row314AdaptiveLocalReceipts.case_2815_32_valid Row314AdaptiveLocalReceipts.case_2815_32_small (by decide +kernel) (by decide +kernel) cheap

/-- ad unshielded Local: `u ≡ 6282932 (mod 2^23)`, given cheaper helpers. -/
theorem ad_local_6282932 {W : ℕ → ℕ}
    (cheap : ∀ z, ∀ h ∈ Row314AdaptiveLocalReceipts.case_2815_33.hops, W (value h.form z) < W (terminal (6282932 + 2 ^ 23 * z))) :
    ClassPaid W 6282932 23 :=
  local_chain Row314AdaptiveLocalReceipts.case_2815_33 Row314AdaptiveLocalReceipts.case_2815_33_valid Row314AdaptiveLocalReceipts.case_2815_33_small (by decide +kernel) (by decide +kernel) cheap

/-! ## The 29 whole depth-20 labels of n-95b4cc65d9

Each label is the four-child combine of its table row. Merged children are discharged;
a Local child needs the helper-cheapness hypothesis `cheapN`; a Keep-absent child enters
as the explicit hypothesis `keepN : ClassPaid W N 22` (the exact Floor/Middle catalogue CRT
exclusion plus the unmarked off-Shield comparison, not yet in Lean). -/

theorem label_55732 {W : ℕ → ℕ}
    (keep55732 : ClassPaid W 55732 22)
    (keep1104308 : ClassPaid W 1104308 22)
    (cheap2152884 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_0.hops,
      W (value h.form z) < W (terminal (2152884 + 2 ^ 22 * z)))
    (keep3201460 : ClassPaid W 3201460 22) :
    ClassPaid W 55732 20 :=
  four keep55732 keep1104308 (d22_local_2152884 cheap2152884) keep3201460

theorem label_64948 {W : ℕ → ℕ}
    (keep64948 : ClassPaid W 64948 22)
    (keep1113524 : ClassPaid W 1113524 22)
    (cheap2162100 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_1.hops,
      W (value h.form z) < W (terminal (2162100 + 2 ^ 22 * z)))
    (keep3210676 : ClassPaid W 3210676 22) :
    ClassPaid W 64948 20 :=
  four keep64948 keep1113524 (d22_local_2162100 cheap2162100) keep3210676

theorem label_73652 {W : ℕ → ℕ}
    (cheap73652 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_2.hops,
      W (value h.form z) < W (terminal (73652 + 2 ^ 22 * z)))
    (keep1122228 : ClassPaid W 1122228 22)
    (keep2170804 : ClassPaid W 2170804 22)
    (keep3219380 : ClassPaid W 3219380 22) :
    ClassPaid W 73652 20 :=
  four (d22_local_73652 cheap73652) keep1122228 keep2170804 keep3219380

theorem label_80551 {W : ℕ → ℕ}
    (keep80551 : ClassPaid W 80551 22)
    (cheap1129127 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_3.hops,
      W (value h.form z) < W (terminal (1129127 + 2 ^ 22 * z)))
    (keep2177703 : ClassPaid W 2177703 22)
    (keep3226279 : ClassPaid W 3226279 22) :
    ClassPaid W 80551 20 :=
  four keep80551 (d22_local_1129127 cheap1129127) keep2177703 keep3226279

theorem label_279092 {W : ℕ → ℕ}
    (keep279092 : ClassPaid W 279092 22)
    (keep1327668 : ClassPaid W 1327668 22)
    (keep2376244 : ClassPaid W 2376244 22)
    (cheap3424820 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_4.hops,
      W (value h.form z) < W (terminal (3424820 + 2 ^ 22 * z))) :
    ClassPaid W 279092 20 :=
  four keep279092 keep1327668 keep2376244 (d22_local_3424820 cheap3424820)

theorem label_327604 {W : ℕ → ℕ}
    (keep327604 : ClassPaid W 327604 22)
    (keep1376180 : ClassPaid W 1376180 22)
    (cheap2424756 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_5.hops,
      W (value h.form z) < W (terminal (2424756 + 2 ^ 22 * z)))
    (keep3473332 : ClassPaid W 3473332 22) :
    ClassPaid W 327604 20 :=
  four keep327604 keep1376180 (d22_local_2424756 cheap2424756) keep3473332

theorem label_337319 {W : ℕ → ℕ}
    (keep337319 : ClassPaid W 337319 22)
    (keep1385895 : ClassPaid W 1385895 22)
    (cheap2434471 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_6.hops,
      W (value h.form z) < W (terminal (2434471 + 2 ^ 22 * z)))
    (keep3483047 : ClassPaid W 3483047 22) :
    ClassPaid W 337319 20 :=
  four keep337319 keep1385895 (d22_local_2434471 cheap2434471) keep3483047

theorem label_432820 {W : ℕ → ℕ}
    (keep432820 : ClassPaid W 432820 22)
    (keep2529972 : ClassPaid W 2529972 22)
    (keep3578548 : ClassPaid W 3578548 22) :
    ClassPaid W 432820 20 :=
  four keep432820 d22_merger_1481396 keep2529972 keep3578548

theorem label_477095 {W : ℕ → ℕ}
    (keep477095 : ClassPaid W 477095 22)
    (cheap1525671 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_8.hops,
      W (value h.form z) < W (terminal (1525671 + 2 ^ 22 * z)))
    (keep2574247 : ClassPaid W 2574247 22)
    (cheap3622823 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_9.hops,
      W (value h.form z) < W (terminal (3622823 + 2 ^ 22 * z))) :
    ClassPaid W 477095 20 :=
  four keep477095 (d22_local_1525671 cheap1525671) keep2574247 (d22_local_3622823 cheap3622823)

theorem label_478260 {W : ℕ → ℕ}
    (keep1526836 : ClassPaid W 1526836 22)
    (keep2575412 : ClassPaid W 2575412 22)
    (keep3623988 : ClassPaid W 3623988 22) :
    ClassPaid W 478260 20 :=
  four d22_merger_478260 keep1526836 keep2575412 keep3623988

theorem label_522919 {W : ℕ → ℕ}
    (keep522919 : ClassPaid W 522919 22)
    (keep1571495 : ClassPaid W 1571495 22)
    (cheap2620071 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_11.hops,
      W (value h.form z) < W (terminal (2620071 + 2 ^ 22 * z)))
    (keep3668647 : ClassPaid W 3668647 22) :
    ClassPaid W 522919 20 :=
  four keep522919 keep1571495 (d22_local_2620071 cheap2620071) keep3668647

theorem label_580276 {W : ℕ → ℕ}
    (keep1628852 : ClassPaid W 1628852 22)
    (keep2677428 : ClassPaid W 2677428 22)
    (keep3726004 : ClassPaid W 3726004 22) :
    ClassPaid W 580276 20 :=
  four d22_merger_580276 keep1628852 keep2677428 keep3726004

theorem label_589236 {W : ℕ → ℕ}
    (keep589236 : ClassPaid W 589236 22)
    (cheap1637812 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_13.hops,
      W (value h.form z) < W (terminal (1637812 + 2 ^ 22 * z)))
    (keep2686388 : ClassPaid W 2686388 22)
    (keep3734964 : ClassPaid W 3734964 22) :
    ClassPaid W 589236 20 :=
  four keep589236 (d22_local_1637812 cheap1637812) keep2686388 keep3734964

theorem label_590759 {W : ℕ → ℕ}
    (keep590759 : ClassPaid W 590759 22)
    (keep1639335 : ClassPaid W 1639335 22)
    (keep2687911 : ClassPaid W 2687911 22)
    (cheap3736487 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_14.hops,
      W (value h.form z) < W (terminal (3736487 + 2 ^ 22 * z))) :
    ClassPaid W 590759 20 :=
  four keep590759 keep1639335 keep2687911 (d22_local_3736487 cheap3736487)

theorem label_606887 {W : ℕ → ℕ}
    (keep606887 : ClassPaid W 606887 22)
    (keep1655463 : ClassPaid W 1655463 22)
    (keep3752615 : ClassPaid W 3752615 22) :
    ClassPaid W 606887 20 :=
  four keep606887 keep1655463 d22_merger_2704039 keep3752615

theorem label_649908 {W : ℕ → ℕ}
    (keep649908 : ClassPaid W 649908 22)
    (keep1698484 : ClassPaid W 1698484 22)
    (keep2747060 : ClassPaid W 2747060 22) :
    ClassPaid W 649908 20 :=
  four keep649908 keep1698484 keep2747060 d22_merger_3795636

theorem label_655284 {W : ℕ → ℕ}
    (keep655284 : ClassPaid W 655284 22)
    (keep2752436 : ClassPaid W 2752436 22)
    (keep3801012 : ClassPaid W 3801012 22) :
    ClassPaid W 655284 20 :=
  four keep655284 d22_merger_1703860 keep2752436 keep3801012

theorem label_673703 {W : ℕ → ℕ}
    (keep673703 : ClassPaid W 673703 22)
    (keep1722279 : ClassPaid W 1722279 22)
    (keep2770855 : ClassPaid W 2770855 22)
    (cheap3819431 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_18.hops,
      W (value h.form z) < W (terminal (3819431 + 2 ^ 22 * z))) :
    ClassPaid W 673703 20 :=
  four keep673703 keep1722279 keep2770855 (d22_local_3819431 cheap3819431)

theorem label_719527 {W : ℕ → ℕ}
    (keep719527 : ClassPaid W 719527 22)
    (keep1768103 : ClassPaid W 1768103 22)
    (cheap2816679 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_19.hops,
      W (value h.form z) < W (terminal (2816679 + 2 ^ 22 * z)))
    (keep3865255 : ClassPaid W 3865255 22) :
    ClassPaid W 719527 20 :=
  four keep719527 keep1768103 (d22_local_2816679 cheap2816679) keep3865255

theorem label_776372 {W : ℕ → ℕ}
    (keep776372 : ClassPaid W 776372 22)
    (keep2873524 : ClassPaid W 2873524 22)
    (keep3922100 : ClassPaid W 3922100 22) :
    ClassPaid W 776372 20 :=
  four keep776372 d22_merger_1824948 keep2873524 keep3922100

theorem label_790196 {W : ℕ → ℕ}
    (keep1838772 : ClassPaid W 1838772 22)
    (keep2887348 : ClassPaid W 2887348 22)
    (keep3935924 : ClassPaid W 3935924 22) :
    ClassPaid W 790196 20 :=
  four d22_merger_790196 keep1838772 keep2887348 keep3935924

theorem label_817831 {W : ℕ → ℕ}
    (keep817831 : ClassPaid W 817831 22)
    (keep2914983 : ClassPaid W 2914983 22)
    (keep3963559 : ClassPaid W 3963559 22) :
    ClassPaid W 817831 20 :=
  four keep817831 d22_merger_1866407 keep2914983 keep3963559

theorem label_850356 {W : ℕ → ℕ}
    (keep850356 : ClassPaid W 850356 22)
    (keep2947508 : ClassPaid W 2947508 22)
    (keep3996084 : ClassPaid W 3996084 22) :
    ClassPaid W 850356 20 :=
  four keep850356 d22_merger_1898932 keep2947508 keep3996084

theorem label_889652 {W : ℕ → ℕ}
    (keep1938228 : ClassPaid W 1938228 22)
    (keep2986804 : ClassPaid W 2986804 22)
    (keep4035380 : ClassPaid W 4035380 22) :
    ClassPaid W 889652 20 :=
  four d22_merger_889652 keep1938228 keep2986804 keep4035380

theorem label_894388 {W : ℕ → ℕ}
    (keep894388 : ClassPaid W 894388 22)
    (keep1942964 : ClassPaid W 1942964 22)
    (keep4040116 : ClassPaid W 4040116 22) :
    ClassPaid W 894388 20 :=
  four keep894388 keep1942964 d22_merger_2991540 keep4040116

theorem label_921511 {W : ℕ → ℕ}
    (cheap921511 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_26.hops,
      W (value h.form z) < W (terminal (921511 + 2 ^ 22 * z)))
    (keep1970087 : ClassPaid W 1970087 22)
    (keep3018663 : ClassPaid W 3018663 22)
    (keep4067239 : ClassPaid W 4067239 22) :
    ClassPaid W 921511 20 :=
  four (d22_local_921511 cheap921511) keep1970087 keep3018663 keep4067239

theorem label_955828 {W : ℕ → ℕ}
    (keep2004404 : ClassPaid W 2004404 22)
    (keep3052980 : ClassPaid W 3052980 22)
    (keep4101556 : ClassPaid W 4101556 22) :
    ClassPaid W 955828 20 :=
  four d22_merger_955828 keep2004404 keep3052980 keep4101556

theorem label_960692 {W : ℕ → ℕ}
    (keep960692 : ClassPaid W 960692 22)
    (keep2009268 : ClassPaid W 2009268 22)
    (keep3057844 : ClassPaid W 3057844 22) :
    ClassPaid W 960692 20 :=
  four keep960692 keep2009268 keep3057844 d22_merger_4106420

theorem label_986791 {W : ℕ → ℕ}
    (keep986791 : ClassPaid W 986791 22)
    (keep2035367 : ClassPaid W 2035367 22)
    (keep3083943 : ClassPaid W 3083943 22)
    (cheap4132519 : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.case_2815_29.hops,
      W (value h.form z) < W (terminal (4132519 + 2 ^ 22 * z))) :
    ClassPaid W 986791 20 :=
  four keep986791 keep2035367 keep3083943 (d22_local_4132519 cheap4132519)

#print axioms four
#print axioms d22_merger_1481396
#print axioms label_432820

end CollatzConjecture.Row314Owner2815Labels
