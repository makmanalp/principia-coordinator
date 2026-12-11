import Collatz.Community.Ledger.TriplingForwardBandResidual
import Collatz.Community.Ledger.OneFamilyComponentMinimum
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

/-!
# The original wallet step reduced to smaller orbit-mates at sources of the physical ResidualBand

Part lean-fe53d81297b8 (asked for by @Neil-001). Uses the K = 196609 physical test
`TriplingForwardBandResidual.ResidualBand` (= `Residual4 ∧ bandPair = false`), the paper request
table `TriplingMersenneSupport.paperRequests` with `OneFamilyPaperSourceRule.sourceRule_paperRequests`
and `OneFamilyPaperRequestBounds.paper_ray_bounds`, and the separating-request theorem
`OneFamilyComponentMinimum.request_fails_at_min`.

* `wallet_labels_outside`: for `B ∈ S` outside `ResidualBand`, both `B` and `9B-1` carry a wallet
  label `y > 0`, `196609 y ≤ B`, for every shortcut-invariant label. No `Below` hypothesis.
  (The `Residual4` branch reuses the private `labels_of_old` / `label_of_search` of
  `TriplingFullHorizonResidual`; the `bandPair` branch reads `forwardBand_iff`.)
* `BandSource rays n`: `1 < n`, `drops n n.size n = false`, and some actual incidence
  `source r t = n` (r ∈ rays) with `ResidualBand (parent r t)`.
* `constant_of_bandSource`: any invariant label with a smaller-label witness at every paper
  `BandSource` is constant on positives (induction on the source `n`).
* `stepOnS_iff_bandSource`: `StepOnS ↔ ∀ n, BandSource paperRequests n → HasSmaller n`.
* `MarkedSource n`: `1 < n` and one actual paper incidence `source r t = n`, parent `C`, with
  `S C`, `ResidualBand C`, an ordinary meeting `Joined n C ∨ Joined n (9C-1)`, `n ≤ 4C-1` and
  `C < 196609 n`.
* `min_source_data`: a component minimum `n > 1` all of whose smaller positives reach 1 has such a
  marked incidence (the very parent where the comparison for `Joined n` fails).
* `stepOnS_iff_markedSource`: `StepOnS ↔ ∀ n, MarkedSource n → HasSmaller n`.

`n ≤ 4C-1` comes from `T(4C-1) = 6C-1`, `T(6C-1) = 9C-1` for `C ≡ 10 (mod 144)`.
Nothing here proves `HasSmaller` at any band or marked source; this is a restatement of the open
step, equivalent to the conjecture. No new obligation is discharged.
-/

namespace CollatzConjecture.OriginalWalletBandSources

open TriplingOneFamilySparseRequests OneFamilyComponentMinimum
open private labels_of_old label_of_search from Collatz.Community.Ledger.TriplingFullHorizonResidual

/-- `y > 0` in the K = 196609 wallet of `B` with the same label as `x`. -/
def WalletLabel (P : ℕ → Prop) (B x : ℕ) : Prop := ∃ y, 0 < y ∧ 196609*y ≤ B ∧ (P x ↔ P y)

/-- Outside the physical `ResidualBand`, on `S`, both arms have wallet labels, for every
shortcut-invariant label, with no `Below` hypothesis. -/
theorem wallet_labels_outside {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (hS : TriplingMersenneSupport.S B) (off : ¬TriplingForwardBandResidual.ResidualBand B) :
    WalletLabel P B B ∧ WalletLabel P B (9*B-1) := by
  by_cases old : TriplingFullHorizonResidual.Residual4 B
  · have hit : TriplingForwardBandResidual.bandPair B = true := by
      cases h : TriplingForwardBandResidual.bandPair B with
      | true => rfl
      | false => exact absurd ⟨old, h⟩ off
    obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨j, _, pos, cash⟩ := (TriplingForwardBandResidual.forwardBand_iff ..).mp lo
    obtain ⟨j', _, pos', cash'⟩ := (TriplingForwardBandResidual.forwardBand_iff ..).mp hi
    exact ⟨⟨_, pos, cash, OneFamilyChainEndToEnd.label_iterate hp j B⟩,
      ⟨_, pos', cash', OneFamilyChainEndToEnd.label_iterate hp j' (9*B-1)⟩⟩
  · have eq : B = 10+144*(B/144) := TriplingSparsePivotWallet.sparse_index hS
    have accept : TriplingFullHorizonResidual.test4 (B/144) = true := by
      cases test : TriplingFullHorizonResidual.test4 (B/144) with
      | true => rfl
      | false => exact absurd test old
    generalize B/144 = k at accept eq
    rw [eq]
    obtain old4 | full := Bool.or_eq_true_iff.mp accept
    · obtain ⟨⟨y, yp, py, lo⟩, ⟨z, zp, pz, hi⟩⟩ := labels_of_old hp old4
      exact ⟨⟨y, yp, py, lo⟩, ⟨z, zp, pz, hi⟩⟩
    · obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp full
      obtain ⟨y, yp, py, l⟩ := label_of_search hp lo
      obtain ⟨z, zp, pz, h⟩ := label_of_search hp hi
      exact ⟨⟨y, yp, py, l⟩, ⟨z, zp, pz, h⟩⟩

/-- Sources of the physical ResidualBand: unpruned by `drops` at fuel `n.size`, with an actual
incidence whose parent lies in `ResidualBand`. -/
def BandSource (rays : List RequestRay) (n : ℕ) : Prop :=
  1 < n ∧ drops n n.size n = false ∧
    ∃ r ∈ rays, ∃ t, source r t = n ∧ TriplingForwardBandResidual.ResidualBand (parent r t)

/-- Induction on the source: smaller-label witnesses at the paper band sources make every
shortcut-invariant label constant on positives. -/
theorem constant_of_bandSource {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ n, BandSource TriplingMersenneSupport.paperRequests n →
      ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y)) :
    ∀ n, 0 < n → (P n ↔ P 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pn
    rcases Nat.lt_or_ge 1 n with hn | hn
    · have desc : ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y) := by
        cases test : drops n n.size n with
        | true => exact drops_sound hp n _ _ test
        | false =>
          by_cases band : ∃ r ∈ TriplingMersenneSupport.paperRequests, ∃ t, source r t = n ∧
              TriplingForwardBandResidual.ResidualBand (parent r t)
          · exact h n ⟨hn, test, band⟩
          · apply OneFamilyPaperSourceRule.sourceRule_paperRequests P hp n hn
            intro r mem t src
            obtain ⟨stride, hb⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
            obtain ⟨_, profile, bound⟩ := hb t
            have hS : TriplingMersenneSupport.S (parent r t) :=
              sparse_of_request mem stride profile (by rw [src]; exact test)
            have off : ¬TriplingForwardBandResidual.ResidualBand (parent r t) :=
              fun b => band ⟨r, mem, t, src, b⟩
            obtain ⟨⟨y, yp, py, lo⟩, ⟨z, zp, pz, hi⟩⟩ := wallet_labels_outside hp hS off
            rw [src] at bound
            exact (lo.trans (ih y (by omega) yp)).trans (hi.trans (ih z (by omega) zp)).symm
      obtain ⟨y, yp, yn, e⟩ := desc
      exact e.trans (ih y yn yp)
    · have e : n = 1 := by omega
      subst e
      exact Iff.rfl

theorem joined_one_trans {n y : ℕ} (hy : OneFamilyComponentMinimum.Joined y 1) : OneFamilyComponentMinimum.Joined n y ↔ OneFamilyComponentMinimum.Joined n 1 :=
  joined_label (joined_step n) hy

private theorem step_4C {C : ℕ} (h : C % 144 = 10) : shortcutStep (4*C-1) = 6*C-1 := by
  rw [shortcutStep]
  split <;> rename_i e <;> rw [Nat.even_iff] at e <;> omega

private theorem step_6C {C : ℕ} (h : C % 144 = 10) : shortcutStep (6*C-1) = 9*C-1 := by
  rw [shortcutStep]
  split <;> rename_i e <;> rw [Nat.even_iff] at e <;> omega

/-- Marked sources: the very parent `C` of an actual paper incidence, on `S` and in the
physical `ResidualBand`, with an ordinary meeting of `n` with `C` or `9C-1`, `n ≤ 4C-1` and
`C < 196609 n`. -/
def MarkedSource (n : ℕ) : Prop :=
  1 < n ∧ ∃ r ∈ TriplingMersenneSupport.paperRequests, ∃ t, source r t = n ∧
    TriplingMersenneSupport.S (parent r t) ∧
    TriplingForwardBandResidual.ResidualBand (parent r t) ∧
    (OneFamilyComponentMinimum.Joined n (parent r t) ∨ OneFamilyComponentMinimum.Joined n (9*parent r t-1)) ∧
    n ≤ 4*parent r t-1 ∧ parent r t < 196609*n

/-- The separating-request theorem at an ordinary component minimum whose smaller positives all
reach 1: the failing request has its parent on `S`, in `ResidualBand`, and is marked. -/
theorem min_source_data {n : ℕ} (hn : 1 < n) (hmin : ComponentMin n)
    (low : ∀ y, 0 < y → y < n → OneFamilyComponentMinimum.Joined y 1) :
    drops n n.size n = false ∧ ∃ r ∈ TriplingMersenneSupport.paperRequests, ∃ t,
      source r t = n ∧ TriplingMersenneSupport.S (parent r t) ∧
      TriplingForwardBandResidual.ResidualBand (parent r t) ∧
      (OneFamilyComponentMinimum.Joined n (parent r t) ∨ OneFamilyComponentMinimum.Joined n (9*parent r t-1)) ∧ ¬Q (OneFamilyComponentMinimum.Joined n) (parent r t) ∧
      n ≤ 4*parent r t-1 ∧ parent r t < 196609*n := by
  have test : drops n n.size n = false := by
    cases h : drops n n.size n with
    | false => rfl
    | true =>
      obtain ⟨y, yp, yn, lab⟩ := drops_sound (joined_step n) n _ _ h
      exact absurd (hmin y yp (lab.mp ⟨0, 0, rfl⟩)) (by omega)
  refine ⟨test, ?_⟩
  obtain ⟨r, mem, t, src, bad⟩ :=
    request_fails_at_min OneFamilyPaperSourceRule.sourceRule_paperRequests hn hmin
  obtain ⟨stride, hb⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
  obtain ⟨pos, profile, bound⟩ := hb t
  have hS : TriplingMersenneSupport.S (parent r t) :=
    sparse_of_request mem stride profile (by rw [src]; exact test)
  rw [src] at bound
  have band : TriplingForwardBandResidual.ResidualBand (parent r t) := by
    by_contra off
    obtain ⟨⟨y, yp, py, lo⟩, ⟨z, zp, pz, hi⟩⟩ := wallet_labels_outside (joined_step n) hS off
    exact bad ((lo.trans (joined_one_trans (low y yp (by omega)))).trans
      (hi.trans (joined_one_trans (low z zp (by omega)))).symm)
  have meet : OneFamilyComponentMinimum.Joined n (parent r t) ∨ OneFamilyComponentMinimum.Joined n (9*parent r t-1) := by
    rcases Classical.em (OneFamilyComponentMinimum.Joined n (parent r t)) with a | a
    · exact Or.inl a
    · right
      by_contra b
      exact bad ⟨fun x => absurd x a, fun x => absurd x b⟩
  have le : n ≤ 4*parent r t-1 := by
    rcases meet with a | a
    · have := hmin _ pos a
      omega
    · have j : OneFamilyComponentMinimum.Joined n (4*parent r t-1) := by
        rw [joined_step n (4*parent r t-1), step_4C profile, joined_step n (6*parent r t-1),
          step_6C profile]
        exact a
      exact hmin _ (by omega) j
  exact ⟨r, mem, t, src, hS, band, meet, bad, le, bound⟩

/-- Strong induction on `n`: if every component minimum `n > 1` whose smaller positives reach 1
satisfies `Mark`, and `Mark` gives a smaller orbit-mate, every positive is joined to 1. -/
theorem joined_one_of {Mark : ℕ → Prop}
    (key : ∀ n, 1 < n → ComponentMin n → (∀ y, 0 < y → y < n → OneFamilyComponentMinimum.Joined y 1) → Mark n)
    (h : ∀ n, Mark n → HasSmaller n) : ∀ n, 0 < n → OneFamilyComponentMinimum.Joined n 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pn
    rcases Nat.lt_or_ge 1 n with hn | hn
    · by_contra no
      have low : ∀ y, 0 < y → y < n → OneFamilyComponentMinimum.Joined y 1 := fun y yp yn => ih y yn yp
      have hmin : ComponentMin n := by
        intro y yp j
        by_contra lt
        exact no ((joined_one_trans (low y yp (by omega))).mp j)
      obtain ⟨y, yp, yn, j⟩ := h n (key n hn hmin low)
      exact absurd (hmin y yp j) (by omega)
    · have e : n = 1 := by omega
      subst e
      exact ⟨0, 0, rfl⟩

theorem collatz_of_joined (h : ∀ n, 0 < n → OneFamilyComponentMinimum.Joined n 1) : ∀ n, 0 < n → ReachesOne n :=
  fun n pn => (joined_label OneFamilyChainEndToEnd.reachesOne_shortcut_invariant (h n pn)).mpr
    ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

theorem hasSmaller_of_collatz (h : ∀ n, 0 < n → ReachesOne n) {n : ℕ} (hn : 1 < n) :
    HasSmaller n := by
  obtain ⟨a, ha⟩ := (reachesOne_iff_shortcut n).mp (h n (by omega))
  exact ⟨1, Nat.one_pos, hn, a, 0, ha⟩

/-- **Step on S iff every source of the physical ResidualBand meets a smaller positive orbit.** -/
theorem stepOnS_iff_bandSource :
    OneFamilyChainEndToEnd.StepOnS ↔
      ∀ n, BandSource TriplingMersenneSupport.paperRequests n → HasSmaller n := by
  rw [← OneFamilyPaperSourceRule.collatz_iff_stepOnS]
  constructor
  · intro h n hb
    exact hasSmaller_of_collatz h hb.1
  · intro h
    apply collatz_of_joined
    apply joined_one_of _ h
    intro n hn hmin low
    obtain ⟨test, r, mem, t, src, _, band, _⟩ := min_source_data hn hmin low
    exact ⟨hn, test, r, mem, t, src, band⟩

/-- **Step on S iff every marked source meets a smaller positive orbit.** -/
theorem stepOnS_iff_markedSource :
    OneFamilyChainEndToEnd.StepOnS ↔ ∀ n, MarkedSource n → HasSmaller n := by
  rw [← OneFamilyPaperSourceRule.collatz_iff_stepOnS]
  constructor
  · intro h n hb
    exact hasSmaller_of_collatz h hb.1
  · intro h
    apply collatz_of_joined
    apply joined_one_of _ h
    intro n hn hmin low
    obtain ⟨_, r, mem, t, src, hS, band, meet, _, le, bound⟩ := min_source_data hn hmin low
    exact ⟨hn, r, mem, t, src, hS, band, meet, le, bound⟩

#print axioms wallet_labels_outside
#print axioms constant_of_bandSource
#print axioms min_source_data
#print axioms stepOnS_iff_bandSource
#print axioms stepOnS_iff_markedSource

end CollatzConjecture.OriginalWalletBandSources
