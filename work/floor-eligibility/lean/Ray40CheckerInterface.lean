import Collatz.Community.Ledger.Ray40ComponentSupports
import Collatz.Community.Ledger.Ray40WholeRayConsequence

/-!
# Ray 40: from a checker run to the open steps (the transport interface)

Part lean-bb3341ae7936. One statement joins the two landed halves:

* `Ray40ComponentSupports.ray40_supports`: an accepted `AffineMergeChecker` certificate
  (`checkRoot H Bray cert = true`) plus per-helper price data gives, for every `R`,
  `Supports old (B R) (old (B R))`, `B R = 27023769890578 + 21134460321792*R`.
* `Ray40WholeRayConsequence.open_steps_iff`: that whole-ray support (`Cert`) removes every
  parent on physical ray 40 from `Row314Ray40ThreeGates.Remaining`
  (via `Row314OriginalWallet.pay_if_original` and the unchanged guarded rank).

So the exact remaining obligation is the finite data `H`, `cert`, `checkRoot H Bray cert = true`
and `Prices H`; no `Source` or `Purchased` fact is assumed.
-/
namespace CollatzConjecture.Ray40CheckerInterface
open AffineMergeChecker
open Ray40ComponentSupports (Bray)

/-- Per-helper price data, exactly the hypothesis of `ray40_supports`. -/
def Prices (H : List Aff) : Prop :=
  ∀ h ∈ H, ∃ M, M * h.a < 2 ^ 30 * 27023769890578 ∧
    M * h.s ≤ 2 ^ 30 * 21134460321792 ∧ ∀ R, 0 < h.eval R ∧ h.eval R % 9 = 1 ∧
      Row314PrepaidFrontier.old (h.eval R) ≤ Row314CostedPointed.K * (M * h.eval R)

/-- A checker run with priced helpers is the whole-ray certificate. -/
theorem cert_of_check (H : List Aff) (cert : Cert) (hc : checkRoot H Bray cert = true)
    (hp : Prices H) : Ray40WholeRayConsequence.Cert := fun t =>
  Ray40ComponentSupports.ray40_supports H cert hc hp t

/-- Every live parent on ray 40 is paid at the current guarded rank, from a checker run. -/
theorem pay_of_check (H : List Aff) (cert : Cert) (hc : checkRoot H Bray cert = true)
    (hp : Prices H) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (live : Row314ResidualBuyerRank.Live (ThreeHeightSixGateCertificates.value
      Row314Ray40Expanded.caller t)) :
    Row314CommonRank.Below Row314ResidualBuyerRank.rank P
        (ThreeHeightSixGateCertificates.value Row314Ray40Expanded.caller t) →
      ThreeLowPairRank.Q P (ThreeHeightSixGateCertificates.value Row314Ray40Expanded.caller t) :=
  Ray40WholeRayConsequence.pay_live inv live (cert_of_check H cert hc hp t)

/-- **The interface.** A checker run with priced helpers removes physical ray 40 from the
open steps, with every `Source`, not-`Purchased` and `Funded` guard kept. -/
theorem open_steps_iff_of_check (H : List Aff) (cert : Cert)
    (hc : checkRoot H Bray cert = true) (hp : Prices H) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Ray40WholeRayConsequence.Remaining ReachesOne :=
  Ray40WholeRayConsequence.open_steps_iff (cert_of_check H cert hc hp)


end CollatzConjecture.Ray40CheckerInterface
