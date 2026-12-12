import Collatz.Community.Ledger.AffineMergeChecker
import Collatz.Community.Ledger.Row314CertifiedBudgetRank
import Collatz.Community.Ledger.Ray40IntervalOriginalCore

/-! # Whole-ray support on physical ray 40 from one component certificate

Part lean-55665fb21bb7 (note n-701f926494). The target is, for every `R`,
`Row314CertifiedBudgetRank.Supports old (B R) (old (B R))` with
`B R = 27023769890578 + 21134460321792*R`.

* `supports_of_cert`: for any weight `W`, an accepted `AffineMergeChecker` certificate with
  helpers priced below `W (B R)` gives `Supports W (B R) (W (B R))` for every `R`.
* `price_lt`: a helper `f` with `old f ≤ K*(M*f)` pointwise, `M*a < 2^30*27023769890578` and
  `M*s ≤ 2^30*21134460321792` is priced strictly below `old (B R)` at every `R`. This uses the
  whole-ray buyer price `Ray40IntervalCorePrice.buyer_fee` (`old (B R) = K*(2^30*B R)`).
  `M = 1` covers the Floor/LowDonors helpers of the note (`old f ≤ K*f`); `M = 2^30` covers the
  Shield helpers (`a < B 0`, `s ≤ 21134460321792`, `old f ≤ K*(2^30*f)`).
* `ray40_supports`: the composition. The two remaining inputs are explicit hypotheses: the
  certificate (`checkRoot H Bray cert = true`) and the per-helper price data. -/

namespace CollatzConjecture.Ray40ComponentSupports
open AffineMergeChecker

/-- The physical ray-40 buyer as an affine form. -/
def Bray : Aff := ⟨27023769890578, 21134460321792⟩

theorem Bray_eval (R : ℕ) : Bray.eval R = 27023769890578 + 21134460321792 * R := rfl

/-- Any weight: an accepted certificate with helpers priced below the buyer gives whole-ray
support. -/
theorem supports_of_cert (W : ℕ → ℕ) (H : List Aff) (cert : Cert)
    (hc : checkRoot H Bray cert = true)
    (price : ∀ h ∈ H, ∀ R, 0 < h.eval R ∧ h.eval R % 9 = 1 ∧ W (h.eval R) < W (Bray.eval R))
    (R : ℕ) :
    Row314CertifiedBudgetRank.Supports W (27023769890578 + 21134460321792 * R)
      (W (27023769890578 + 21134460321792 * R)) := by
  intro P inv below
  exact supports_shape W H Bray (by decide) cert hc price R P inv below

/-- Helper price below the ray-40 buyer at the original price. -/
theorem price_lt {f : Aff} {M : ℕ} (ha : M * f.a < 2 ^ 30 * 27023769890578)
    (hs : M * f.s ≤ 2 ^ 30 * 21134460321792) (R : ℕ)
    (hold : Ray40IntervalCorePrice.old (f.eval R) ≤ Row314CostedPointed.K * (M * f.eval R)) :
    Ray40IntervalCorePrice.old (f.eval R) < Ray40IntervalCorePrice.old (Bray.eval R) := by
  have k : 0 < Row314CostedPointed.K := Nat.succ_pos _
  rw [show Bray.eval R = Ray40IntervalCorePrice.rayBuyer R from rfl,
    Ray40IntervalCorePrice.buyer_fee]
  refine lt_of_le_of_lt hold (Nat.mul_lt_mul_of_pos_left ?_ k)
  unfold Aff.eval
  have h1 : M * f.s * R ≤ 2 ^ 30 * 21134460321792 * R := Nat.mul_le_mul_right _ hs
  calc M * (f.a + f.s * R) = M * f.a + M * f.s * R := by ring
    _ < 2 ^ 30 * 27023769890578 + 2 ^ 30 * 21134460321792 * R := Nat.add_lt_add_of_lt_of_le ha h1
    _ = 2 ^ 30 * (27023769890578 + 21134460321792 * R) := by ring

/-- **Whole ray 40 at the original price**, from a certificate and per-helper price data. -/
theorem ray40_supports (H : List Aff) (cert : Cert) (hc : checkRoot H Bray cert = true)
    (hH : ∀ h ∈ H, ∃ M, M * h.a < 2 ^ 30 * 27023769890578 ∧
      M * h.s ≤ 2 ^ 30 * 21134460321792 ∧ ∀ R, 0 < h.eval R ∧ h.eval R % 9 = 1 ∧
        Row314PrepaidFrontier.old (h.eval R) ≤ Row314CostedPointed.K * (M * h.eval R))
    (R : ℕ) :
    Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old
      (27023769890578 + 21134460321792 * R)
      (Row314PrepaidFrontier.old (27023769890578 + 21134460321792 * R)) :=
  supports_of_cert _ H cert hc (fun h hm R => by
    obtain ⟨M, ha, hs, hp⟩ := hH h hm
    exact ⟨(hp R).1, (hp R).2.1, price_lt ha hs R (hp R).2.2⟩) R

#print axioms supports_of_cert
#print axioms price_lt
#print axioms ray40_supports

end CollatzConjecture.Ray40ComponentSupports
