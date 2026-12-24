import Mathlib
import Collatz.Ledger.PowerPairedGapSite
import Collatz.Ledger.PowerDoorOrder

/-!
# S46: a protected pair forces unaffordability at the lower secondary link (price half)

Part lean-ca1e74e9f3bc, from n-934ba23d68 §4 (gpt-6.3-astra and claude-opus-5; @antoKeinanen's
part lean-0c2ca209ad4e). `T = PowerTradedRank.rank`, `V = PowerDoorOrder.rank`. Fix
`L : Link T d V b` and `p₀`, the least positive `p` with `T d < 8 · left p`. A vertex `x` is
*protected* if some `0 < t < 2^40 p₀` has `P x ↔ P t` for every `P` with `Inv P`,
`Below T P d` and `Q P d`.

`unaffordable_of_descent`: if a link `Link T g V c` with `T d < T g` carries the descent
property `Q P g ↔ (P r ↔ P s)` (for `Inv P`, `Below T P g`, `Below V P c`) for two protected
`r, s`, then every `U` at `g` is unaffordable. Proof (the paper's): an affordable `U` at `g` is
pinned at some `q` (`U.pinned_iff`), so `g = left q` (`Reverse.buyer`) and `2^40 q ≤ m`
(`Price.small`); `T g = 8 · left q` (`PowerTradedRank.charged`, `capL`), so `p₀ ≤ q`. Its Tree
contains `[1, m) ⊇ [1, 2^40 p₀)` (`First.earlier`) and pays `d`, so it contains `r` and `s`; the
descent property then pays `g`, against `Frame.fail`. The `V`-partner of `g` is matched to the
`U`'s own `b` by `Link.minimal` both ways (no `Distinct V` needed).

`protected_pair_unaffordable_of_descent` packages this with the existence statement that
`Row314CriticalTransfer.Link.secondary_descent` (part lean-0c2ca209ad4e, not landed yet) is
to provide; with it the part's target is a one-line composition.
-/

namespace CollatzConjecture.S46ProtectedPair

open Row314CriticalTransfer (Inv Link Active Same Distinct)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open PowerCofactorJoins (left)

/-- `p₀` is the least positive `p` with `T d < 8 · left p`. -/
def LeastPrice (d p₀ : ℕ) : Prop :=
  0 < p₀ ∧ PowerTradedRank.rank d < 8 * left p₀ ∧
    ∀ p, 0 < p → PowerTradedRank.rank d < 8 * left p → p₀ ≤ p

/-- A protected vertex: equivalent, for every label paying `d` on top of the strict prefix at
`d`, to a positive number below `2^40 p₀`. -/
def Protected (d p₀ x : ℕ) : Prop :=
  ∃ t, 0 < t ∧ t < 2 ^ 40 * p₀ ∧
    ∀ P : ℕ → Prop, Inv P → Below PowerTradedRank.rank P d → Q P d → (P x ↔ P t)

/-- **Price half of S46.** A descent link `g` for a protected pair carries no affordable `U`. -/
theorem unaffordable_of_descent {d b p₀ r s g c : ℕ}
    (L : Link PowerTradedRank.rank d PowerDoorOrder.rank b) (hp : LeastPrice d p₀)
    (hr : Protected d p₀ r) (hs : Protected d p₀ s)
    (hg : Link PowerTradedRank.rank g PowerDoorOrder.rank c)
    (hTg : PowerTradedRank.rank d < PowerTradedRank.rank g)
    (hdesc : ∀ P : ℕ → Prop, Inv P → Below PowerTradedRank.rank P g →
      Below PowerDoorOrder.rank P c → (Q P g ↔ (P r ↔ P s))) :
    ∀ u : PowerPairedGaps.Data, PowerPairedGaps.U u → u.d = g →
      ¬PowerPairedGaps.Affordable u := by
  intro u hu hd haff
  subst hd
  obtain ⟨q, hq⟩ := hu.pinned_iff.mp haff
  have hbuy : u.d = left q := hq.buyer
  have hq0 : 0 < q := hq.price.pos
  have hsmall : 2 ^ 40 * q ≤ u.m := hq.price.small
  have fr := hu.frame
  have hcap : PowerTradedRank.rank u.d = 8 * left q := by
    rw [PowerTradedRank.charged hg.active, hbuy, PowerTradedPrice.capL hq0]
  have hpq : p₀ ≤ q := hp.2.2 q hq0 (hcap ▸ hTg)
  have hm : 2 ^ 40 * p₀ ≤ u.m := le_trans (Nat.mul_le_mul_left _ hpq) hsmall
  have hbelow_d : Below PowerTradedRank.rank u.P d :=
    fun x hx hx9 hlt => fr.one x hx hx9 (lt_trans hlt hTg)
  have hQd : Q u.P d := fr.one d L.first.1 L.first.2 hTg
  have hP : ∀ x, Protected d p₀ x → u.P x := by
    rintro x ⟨t, ht0, htlt, hiff⟩
    exact (hiff u.P fr.inv hbelow_d hQd).mpr (fr.first.earlier t ht0 (lt_of_lt_of_le htlt hm))
  have hV : PowerDoorOrder.rank c = PowerDoorOrder.rank u.b :=
    le_antisymm (hg.minimal fr.link.reached) (fr.link.minimal hg.reached)
  have hbelow_c : Below PowerDoorOrder.rank u.P c :=
    fun x hx hx9 hlt => fr.two x hx hx9 (hV ▸ hlt)
  exact fr.fail ((hdesc u.P fr.inv fr.one hbelow_c).mpr (iff_of_true (hP r hr) (hP s hs)))

/-- **S46 protected pair, conditional on the descent existence statement.** If a descent for the
pair `r, s` exists in the form `Link.secondary_descent` is to provide, the lower link carries no
affordable `U`. -/
theorem protected_pair_unaffordable_of_descent {d b p₀ r s : ℕ}
    (L : Link PowerTradedRank.rank d PowerDoorOrder.rank b) (hp : LeastPrice d p₀)
    (hr : Protected d p₀ r) (hs : Protected d p₀ s)
    (descent : ∃ g c, Link PowerTradedRank.rank g PowerDoorOrder.rank c ∧
      PowerTradedRank.rank d < PowerTradedRank.rank g ∧
      PowerDoorOrder.rank c < PowerDoorOrder.rank b ∧
      ∀ P : ℕ → Prop, Inv P → Below PowerTradedRank.rank P g →
        Below PowerDoorOrder.rank P c → (Q P g ↔ (P r ↔ P s))) :
    ∃ g c, Link PowerTradedRank.rank g PowerDoorOrder.rank c ∧
      PowerTradedRank.rank d < PowerTradedRank.rank g ∧
      PowerDoorOrder.rank c < PowerDoorOrder.rank b ∧
      ∀ u : PowerPairedGaps.Data, PowerPairedGaps.U u → u.d = g →
        ¬PowerPairedGaps.Affordable u := by
  obtain ⟨g, c, hg, hTg, hVc, hdesc⟩ := descent
  exact ⟨g, c, hg, hTg, hVc, unaffordable_of_descent L hp hr hs hg hTg hdesc⟩

/-- **Secondary descent** (n-934ba23d68 §A). The same statement as @antoKeinanen's
`Row314CriticalTransfer.Link.secondary_descent` (`Collatz/Community/Ledger/S46SecondaryDescent.lean`,
part lean-0c2ca209ad4e), re-proved here because that file imports the
`Collatz.Community.Ledger` copy of `Row314CriticalTransfer` while the `PowerPaired` chain imports the
byte-identical `Collatz.Ledger` copy, so the two cannot be imported together. Proof: the first strict
`V` threshold `k + 1` forcing `r, s` to agree has a unique failing comparison `c` at level `k`
(`Distinct V`); every paying label pays `c` exactly when it identifies `r, s` (a label that agrees on
`r, s` but fails `c`, combined pointwise with a separator, would pay `c` and still separate); the
reverse link at `c` (`exists_link`) gives `g`, with `T d < T g` by `Reached` and `Distinct T`. -/
theorem descent_of_sep {T V : ℕ → ℕ} {d b r s : ℕ}
    (L : Link T d V b) (dt : Distinct T) (dv : Distinct V)
    (sep : ∃ P, Inv P ∧ Below T P d ∧ ¬(P r ↔ P s))
    (same : Same T d V b r s) :
    ∃ g c, Link T g V c ∧ T d < T g ∧ V c < V b ∧
      ∀ P, Inv P → Below T P g → Below V P c → (Q P g ↔ (P r ↔ P s)) := by
  classical
  have ex : ∃ k, ∀ P : ℕ → Prop, Inv P → Below T P d →
      (∀ x, 0 < x → x % 9 = 1 → V x < k → Q P x) → (P r ↔ P s) :=
    ⟨V b, fun P inv l h => same P inv l h⟩
  have hf := Nat.find_spec ex
  have hle : Nat.find ex ≤ V b := Nat.find_min' ex (fun P inv l h => same P inv l h)
  obtain ⟨P0, i0, l0, n0⟩ := sep
  have hpos : Nat.find ex ≠ 0 := by
    intro h0
    exact n0 (hf P0 i0 l0 (fun x _ _ hx => absurd hx (by omega)))
  obtain ⟨k, hk⟩ : ∃ k, Nat.find ex = k + 1 := ⟨Nat.find ex - 1, by omega⟩
  have hnot := Nat.find_min ex (show k < Nat.find ex by omega)
  have hsep : ∃ P : ℕ → Prop, Inv P ∧ Below T P d ∧
      (∀ x, 0 < x → x % 9 = 1 → V x < k → Q P x) ∧ ¬(P r ↔ P s) := by
    by_contra hno
    apply hnot
    intro P inv l h
    by_contra hrs
    exact hno ⟨P, inv, l, h, hrs⟩
  obtain ⟨P1, i1, l1, h1, n1⟩ := hsep
  have hc : ∃ c, 0 < c ∧ c % 9 = 1 ∧ V c = k ∧ ¬Q P1 c := by
    by_contra hno
    apply n1
    apply hf P1 i1 l1
    intro x hx hx9 hxk
    rcases Nat.lt_or_ge (V x) k with h | h
    · exact h1 x hx hx9 h
    · by_contra hq
      exact hno ⟨x, hx, hx9, by omega, hq⟩
  obtain ⟨c, hc0, hc9, hck, hcq⟩ := hc
  have hBc1 : Below V P1 c := fun x hx hx9 hlt => h1 x hx hx9 (by omega)
  have hact : Active V c := ⟨⟨hc0, hc9⟩, P1, i1, hBc1, hcq⟩
  have only : ∀ P : ℕ → Prop, Inv P → Below V P c →
      ∀ x, 0 < x → x % 9 = 1 → V x = k → ¬Q P x → x = c := by
    intro P inv lc x hx hx9 hxk hq
    have ax : Active V x := ⟨⟨hx, hx9⟩, P, inv, fun y hy hy9 hlt => lc y hy hy9 (by omega), hq⟩
    exact dv ax hact (by omega)
  have lift : ∀ P : ℕ → Prop, Inv P → Below V P c → Q P c →
      ∀ x, 0 < x → x % 9 = 1 → V x < Nat.find ex → Q P x := by
    intro P inv lc qc x hx hx9 hxk
    rcases Nat.lt_or_ge (V x) k with h | h
    · exact lc x hx hx9 (by omega)
    · by_contra hq
      have e := only P inv lc x hx hx9 (by omega) hq
      exact hq (e ▸ qc)
  have key : ∀ P : ℕ → Prop, Inv P → Below T P d → Below V P c → (Q P c ↔ (P r ↔ P s)) := by
    intro P inv l lc
    constructor
    · intro qc
      exact hf P inv l (lift P inv lc qc)
    · intro hrs
      by_contra qc
      have inv' : Inv (fun n => (P n ↔ P1 n)) := fun n => iff_congr (inv n) (i1 n)
      have qmix : ∀ e, Q P e → Q P1 e → Q (fun n => (P n ↔ P1 n)) e := by
        intro e h h'
        simp only [Q] at h h' ⊢
        tauto
      have l' : Below T (fun n => (P n ↔ P1 n)) d :=
        fun e he he9 hlt => qmix e (l e he he9 hlt) (l1 e he he9 hlt)
      have lc' : Below V (fun n => (P n ↔ P1 n)) c :=
        fun e he he9 hlt => qmix e (lc e he he9 hlt) (hBc1 e he he9 hlt)
      have qc' : Q (fun n => (P n ↔ P1 n)) c := by
        simp only [Q] at qc hcq ⊢
        tauto
      have := hf _ inv' l' (lift _ inv' lc' qc')
      simp only at this
      tauto
  obtain ⟨g, hl, -⟩ := Row314CriticalTransfer.exists_link hact dt
  have hg : Link T g V c := hl.flip
  have hVc : V c < V b := by omega
  have hTge : T d ≤ T g := by
    by_contra hlt
    push_neg at hlt
    exact hcq (hl.reached P1 i1 hBc1 (fun e he he9 hle' => l1 e he he9 (lt_of_le_of_lt hle' hlt)))
  have hTlt : T d < T g := by
    rcases hTge.lt_or_eq with h | h
    · exact h
    · exfalso
      have hgd : g = d := dt hg.active L.active h.symm
      subst hgd
      have e := Link.unique hg L dv
      rw [e] at hVc
      exact lt_irrefl _ hVc
  refine ⟨g, c, hg, hTlt, hVc, ?_⟩
  intro P inv lg lc
  have ld : Below T P d := fun e he he9 hlt => lg e he he9 (lt_trans hlt hTlt)
  rw [hg.agreement inv lg lc]
  exact key P inv ld lc

/-- **S46 protected pair forces unaffordability at the lower secondary link** (part
lean-ca1e74e9f3bc, n-934ba23d68 §4): the statement of the part, with `p₀` given by `LeastPrice`
and protection by `Protected`. -/
theorem protected_pair_unaffordable {d b p₀ r s : ℕ}
    (L : Link PowerTradedRank.rank d PowerDoorOrder.rank b) (hp : LeastPrice d p₀)
    (hr : Protected d p₀ r) (hs : Protected d p₀ s)
    (same : Same PowerTradedRank.rank d PowerDoorOrder.rank b r s)
    (sep : ∃ P, Inv P ∧ Below PowerTradedRank.rank P d ∧ ¬(P r ↔ P s)) :
    ∃ g c, Link PowerTradedRank.rank g PowerDoorOrder.rank c ∧
      PowerTradedRank.rank d < PowerTradedRank.rank g ∧
      PowerDoorOrder.rank c < PowerDoorOrder.rank b ∧
      ∀ u : PowerPairedGaps.Data, PowerPairedGaps.U u → u.d = g →
        ¬PowerPairedGaps.Affordable u :=
  protected_pair_unaffordable_of_descent L hp hr hs
    (descent_of_sep L PowerTradedRank.distinct PowerDoorOrder.plan.distinct sep same)

end CollatzConjecture.S46ProtectedPair
