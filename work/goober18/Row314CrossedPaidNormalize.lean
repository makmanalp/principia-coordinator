import Collatz.Community.Ledger.Row314CrossedCallbackReduction

/-! Canonical-import normalization of `Row314CommonRank.Paid` to an affordable ordinary donor on
the crossed slice (`Original54Crossed` / `Original54CrossedRank.Swapped`), serving
`lean-337b9050d1f2`.

1. `synchrony_of_crossed` & `synchrony`: for all 36 `Original54Crossed` cells, `Merged (B v q) ↔ Merged (D v q)`
   (using the uniform step-gap identity `i + l = j + k`).
2. `ordinary_iff` & `ordinary_of_reachesOne`: for any crossed helper `d`, ordinary contacts
   `Meets b d ∧ Meets (9*b - 1) (9*d - 1)` hold iff `Meets b (9*b - 1)`; in particular, if both
   caller arms reach 1, an affordable crossed helper immediately yields the third (`Ordinary`) arm
   of `Row314CommonRank.Paid`, so any strictly unpaid crossed input would already refute Collatz.
3. `contracted_is_ordinary`: every `Row314SeedContraction.Contracted W h` donor is an ordinary
   donor (`Ordinary W h`), proved via `Row314SeedContraction.transport_arm` with `P n := Meets x n`
   on each limb separately.
4. `no_chain_mod32768` & `no_chain`: across all `36 × 36` cell pairs `(u, v)` and all `q1, q2`,
   `D u q1 % 32768 ≠ B v q2 % 32768` (hence `D u q1 ≠ B v q2`), ruling out verbatim chaining.
5. `small_reachesOne` & `small_meets`: all 16 small rows `h < 16` (`82 + 288 * h < 4608`) reach 1
   on both arms with explicit hitting times, so `Meets (parent h) (9 * parent h - 1)` holds.
6. `fourth_arm_impossible`, `paid_iff_ordinary`, `paid_iff_ordinary_protected`, and
   `paid_iff_ordinary_compSixRank`: for every `h ≥ 16` (`4608 ≤ parent h`), the raised live
   row-314 parent `c = 82 + 288 * (16 * ((h - 2) / 16) + 1) < parent h` satisfies `parent h < 14 * c`,
   ruling out the fourth arm of `Row314CommonRank.Paid W h` on any protected rank where
   `14 * fee (parent h) ≤ fee c`. Combining `h < 16` and `h ≥ 16`, on any such rank with a live
   caller and `Swapped W (parent h)`, `Paid W h ↔ Ordinary W h`. -/

namespace CollatzConjecture.Row314CrossedPaidNormalize

open Function
open Original54Crossed (B D cell)
open Original54CrossedRank (Swapped)
open OriginalPaidRayResidual (Merged)
open Row314CommonRank (Paid parent)
open Row314SmallerTransfers (Meets)
open ThreeRow224Price (Live)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The third disjunct of `Row314CommonRank.Paid W h`: an affordable ordinary donor. -/
def Ordinary (W : ℕ → ℕ) (h : ℕ) : Prop :=
  ∃ c, 0 < c ∧ c % 9 = 1 ∧ W c < W (parent h) ∧
    Meets (parent h) c ∧ Meets (9 * parent h - 1) (9 * c - 1)

theorem meets_refl (a : ℕ) : Meets a a := ⟨0, 0, rfl⟩

theorem meets_symm {a b : ℕ} (h : Meets a b) : Meets b a := by
  obtain ⟨i, j, eq⟩ := h
  exact ⟨j, i, eq.symm⟩

theorem meets_trans {a b c : ℕ} (h1 : Meets a b) (h2 : Meets b c) : Meets a c := by
  obtain ⟨i, j, e1⟩ := h1
  obtain ⟨p, q, e2⟩ := h2
  refine ⟨i + p, q + j, ?_⟩
  calc shortcutStep^[i + p] a = shortcutStep^[p] (shortcutStep^[i] a) := by
        rw [Nat.add_comm, Function.iterate_add_apply]
    _ = shortcutStep^[p] (shortcutStep^[j] b) := by rw [e1]
    _ = shortcutStep^[j] (shortcutStep^[p] b) := by
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    _ = shortcutStep^[j] (shortcutStep^[q] c) := by rw [e2]
    _ = shortcutStep^[q + j] c := by
        rw [← Function.iterate_add_apply, Nat.add_comm]

theorem meets_step_iff (x n : ℕ) : Meets x n ↔ Meets x (shortcutStep n) := by
  constructor
  · rintro ⟨i, j, eq⟩
    refine ⟨i + 1, j, ?_⟩
    rw [Function.iterate_succ_apply', eq, ← Function.iterate_succ_apply' shortcutStep j n,
      Function.iterate_succ_apply]
  · rintro ⟨i, j, eq⟩
    exact ⟨i, j + 1, by rw [Function.iterate_succ_apply]; exact eq⟩

theorem meets_of_merged {b : ℕ} (m : Merged b) : Meets b (9 * b - 1) := by
  obtain ⟨k, eq⟩ := m
  exact ⟨k, k, eq⟩

theorem meets_of_reachesOne {a b : ℕ} (ha : ReachesOne a) (hb : ReachesOne b) : Meets a b := by
  obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut a).mp ha
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut b).mp hb
  exact ⟨i, j, hi.trans hj.symm⟩

/-- General synchrony: any crossed contact with equal clock gap `i + l = j + k` preserves
equal-clock mergers in both directions. -/
theorem synchrony_of_crossed {b d i j k l : ℕ} (gap : i + l = j + k)
    (up : shortcutStep^[i] (9 * b - 1) = shortcutStep^[j] d)
    (low : shortcutStep^[k] b = shortcutStep^[l] (9 * d - 1)) :
    Merged b ↔ Merged d := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s + (i + l), ?_⟩
    have h1 : shortcutStep^[s + (i + l)] (9 * d - 1) = shortcutStep^[s + (i + k)] b := by
      calc shortcutStep^[s + (i + l)] (9 * d - 1)
          = shortcutStep^[s + i] (shortcutStep^[l] (9 * d - 1)) := by
            rw [← Nat.add_assoc, Function.iterate_add_apply]
        _ = shortcutStep^[s + i] (shortcutStep^[k] b) := by rw [← low]
        _ = shortcutStep^[s + (i + k)] b := by
            rw [← Function.iterate_add_apply, Nat.add_assoc]
    have h2 : shortcutStep^[s + (j + k)] d = shortcutStep^[s + (i + k)] (9 * b - 1) := by
      calc shortcutStep^[s + (j + k)] d
          = shortcutStep^[s + k] (shortcutStep^[j] d) := by
            rw [Nat.add_comm j k, ← Nat.add_assoc, Function.iterate_add_apply]
        _ = shortcutStep^[s + k] (shortcutStep^[i] (9 * b - 1)) := by rw [← up]
        _ = shortcutStep^[s + (i + k)] (9 * b - 1) := by
            rw [← Function.iterate_add_apply, Nat.add_assoc, Nat.add_comm k i]
    have h3 : shortcutStep^[s + (i + k)] b = shortcutStep^[s + (i + k)] (9 * b - 1) := by
      rw [Nat.add_comm s (i + k), Function.iterate_add_apply shortcutStep (i + k) s b,
        Function.iterate_add_apply shortcutStep (i + k) s (9 * b - 1), hs]
    have h2' : shortcutStep^[s + (i + l)] d = shortcutStep^[s + (i + k)] (9 * b - 1) := by
      rw [gap]; exact h2
    exact h2'.trans (h3.symm.trans h1.symm)
  · rintro ⟨s, hs⟩
    refine ⟨s + (j + k), ?_⟩
    have h1 : shortcutStep^[s + (j + k)] b = shortcutStep^[s + (j + l)] (9 * d - 1) := by
      calc shortcutStep^[s + (j + k)] b
          = shortcutStep^[s + j] (shortcutStep^[k] b) := by
            rw [← Nat.add_assoc, Function.iterate_add_apply]
        _ = shortcutStep^[s + j] (shortcutStep^[l] (9 * d - 1)) := by rw [low]
        _ = shortcutStep^[s + (j + l)] (9 * d - 1) := by
            rw [← Function.iterate_add_apply, Nat.add_assoc]
    have h2 : shortcutStep^[s + (i + l)] (9 * b - 1) = shortcutStep^[s + (j + l)] d := by
      calc shortcutStep^[s + (i + l)] (9 * b - 1)
          = shortcutStep^[s + l] (shortcutStep^[i] (9 * b - 1)) := by
            rw [Nat.add_comm i l, ← Nat.add_assoc, Function.iterate_add_apply]
        _ = shortcutStep^[s + l] (shortcutStep^[j] d) := by rw [up]
        _ = shortcutStep^[s + (j + l)] d := by
            rw [← Function.iterate_add_apply, Nat.add_assoc, Nat.add_comm l j]
    have h3 : shortcutStep^[s + (j + l)] d = shortcutStep^[s + (j + l)] (9 * d - 1) := by
      rw [Nat.add_comm s (j + l), Function.iterate_add_apply shortcutStep (j + l) s d,
        Function.iterate_add_apply shortcutStep (j + l) s (9 * d - 1), hs]
    have h2' : shortcutStep^[s + (j + k)] (9 * b - 1) = shortcutStep^[s + (j + l)] d := by
      rw [← gap]; exact h2
    exact h1.trans (h3.symm.trans h2'.symm)

private theorem cell_gaps : ∀ v : Fin 36, (cell v).i + (cell v).l = (cell v).j + (cell v).k := by
  decide +kernel

/-- Synchrony across all 36 `Original54Crossed` cells: `Merged (B v q) ↔ Merged (D v q)`. -/
theorem synchrony (v : Fin 36) (q : ℕ) : Merged (B v q) ↔ Merged (D v q) := by
  obtain ⟨up, low⟩ := Original54Crossed.contacts v q
  exact synchrony_of_crossed (cell_gaps v) up low

/-- For any crossed helper `d`, ordinary contacts to `d` hold iff `b` and `9 * b - 1` meet at
arbitrary clocks. -/
theorem ordinary_iff {b d : ℕ} (low : Meets b (9 * d - 1)) (up : Meets (9 * b - 1) d) :
    (Meets b d ∧ Meets (9 * b - 1) (9 * d - 1)) ↔ Meets b (9 * b - 1) := by
  constructor
  · rintro ⟨hbd, _⟩
    exact meets_trans hbd (meets_symm up)
  · intro hbb
    exact ⟨meets_trans hbb up, meets_trans (meets_symm hbb) low⟩

/-- If `Swapped W (parent h)` and `Meets (parent h) (9 * parent h - 1)`, then `Ordinary W h`. -/
theorem ordinary_of_swapped_meets {W : ℕ → ℕ} {h : ℕ} (sw : Swapped W (parent h))
    (m : Meets (parent h) (9 * parent h - 1)) : Ordinary W h := by
  obtain ⟨d, i, j, k, l, dp, dr, fee, up, low⟩ := sw
  have ⟨h1, h2⟩ := (ordinary_iff ⟨k, l, low⟩ ⟨i, j, up⟩).mpr m
  exact ⟨d, dp, dr, fee, h1, h2⟩

/-- If both caller legs reach 1 and `Swapped W (parent h)`, then `Ordinary W h` (hence `Paid W h`).
In particular, any strictly unpaid crossed input already refutes Collatz. -/
theorem ordinary_of_reachesOne {W : ℕ → ℕ} {h : ℕ} (sw : Swapped W (parent h))
    (r1 : ReachesOne (parent h)) (r2 : ReachesOne (9 * parent h - 1)) : Ordinary W h :=
  ordinary_of_swapped_meets sw (meets_of_reachesOne r1 r2)

theorem not_collatz_of_unpaid_swapped {W : ℕ → ℕ} {h : ℕ} (sw : Swapped W (parent h))
    (unpaid : ¬ Paid W h) : ¬ (∀ n, 0 < n → ReachesOne n) := by
  intro all
  have ord := ordinary_of_reachesOne sw (all _ (by unfold parent; omega))
    (all _ (by unfold parent; omega))
  exact unpaid (Or.inr (Or.inr (Or.inl ord)))

/-- Every `Row314SeedContraction.Contracted` donor is an ordinary donor (`Ordinary W h`), proved
via `Row314SeedContraction.transport_arm` with `P n := Meets x n` on each limb separately. -/
theorem contracted_is_ordinary {W : ℕ → ℕ} {h : ℕ}
    (hit : Row314SeedContraction.Contracted W h) : Ordinary W h := by
  obtain ⟨a, j, k, o, t, rfl, lo, hi, price⟩ := hit
  let c := parent (a + 2 ^ j * (3 ^ o * t))
  have hlo := Row314SeedContraction.transport_arm (meets_step_iff (parent (a + 2 ^ (j + k) * t))) lo (288 * t)
  have eB : parent a + 2 ^ (j + k) * (288 * t) = parent (a + 2 ^ (j + k) * t) := by
    unfold parent; ring
  have eC : parent a + 2 ^ j * (3 ^ o * (288 * t)) = c := by
    dsimp [c]; unfold parent; ring
  rw [eB, eC] at hlo
  have meet_lo : Meets (parent (a + 2 ^ (j + k) * t)) c := hlo.mp (meets_refl _)
  have hhi := Row314SeedContraction.transport_arm (meets_step_iff (9 * parent (a + 2 ^ (j + k) * t) - 1)) hi (9 * (288 * t))
  have eUB : 9 * parent a - 1 + 2 ^ (j + k) * (9 * (288 * t)) =
      9 * parent (a + 2 ^ (j + k) * t) - 1 := by
    have h1 : 2 ^ (j + k) * (9 * (288 * t)) = 9 * (288 * (2 ^ (j + k) * t)) := by ring
    have h2 : parent (a + 2 ^ (j + k) * t) = parent a + 288 * (2 ^ (j + k) * t) := by
      unfold parent; ring
    rw [h1, h2]
    unfold parent; omega
  have eUC : 9 * parent a - 1 + 2 ^ j * (3 ^ o * (9 * (288 * t))) = 9 * c - 1 := by
    have h1 : 2 ^ j * (3 ^ o * (9 * (288 * t))) = 9 * (288 * (2 ^ j * (3 ^ o * t))) := by ring
    have h2 : c = parent a + 288 * (2 ^ j * (3 ^ o * t)) := by
      dsimp [c]; unfold parent; ring
    rw [h1, h2]
    unfold parent; omega
  rw [eUB, eUC] at hhi
  have meet_hi : Meets (9 * parent (a + 2 ^ (j + k) * t) - 1) (9 * c - 1) := hhi.mp (meets_refl _)
  exact ⟨c, by dsimp [c]; unfold parent; omega, by dsimp [c]; unfold parent; omega,
    price, meet_lo, meet_hi⟩

private theorem no_chain_mod_check : ∀ u v : Fin 36,
    let ru := cell u
    let rv := cell v
    let g := Nat.gcd (Nat.gcd ru.ds rv.bs) 32768
    ru.d % g ≠ rv.b % g := by decide +kernel

/-- Across all `36 × 36` cell pairs `(u, v)` and all `q1, q2`, `D u q1` and `B v q2` have
distinct residues modulo `32768`. -/
theorem no_chain_mod32768 (u v : Fin 36) (q1 q2 : ℕ) : D u q1 % 32768 ≠ B v q2 % 32768 := by
  intro eq
  set g := Nat.gcd (Nat.gcd (cell u).ds (cell v).bs) 32768 with hg
  have hdu : g ∣ (cell u).ds := dvd_trans (hg ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hbv : g ∣ (cell v).bs := dvd_trans (hg ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have h32 : g ∣ 32768 := hg ▸ Nat.gcd_dvd_right _ _
  have h1 : D u q1 % g = (cell u).d % g := by
    obtain ⟨k, hk⟩ := hdu
    unfold D; rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have h2 : B v q2 % g = (cell v).b % g := by
    obtain ⟨k, hk⟩ := hbv
    unfold B; rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have hmod : D u q1 % g = B v q2 % g := by
    rw [← Nat.mod_mod_of_dvd (D u q1) h32, ← Nat.mod_mod_of_dvd (B v q2) h32, eq]
  exact no_chain_mod_check u v (h1.symm.trans (hmod.trans h2))

theorem no_chain (u v : Fin 36) (q1 q2 : ℕ) : D u q1 ≠ B v q2 :=
  fun eq => no_chain_mod32768 u v q1 q2 (congrArg (· % 32768) eq)

private def smallHit : Fin 16 → ℕ × ℕ :=
  ![(70, 89), (31, 61), (35, 119), (26, 83), (85, 123), (25, 98), (46, 30), (43, 43),
    (67, 35), (32, 48), (26, 48), (88, 34), (39, 69), (55, 55), (74, 101), (90, 52)]

private theorem smallHit_ok : ∀ i : Fin 16,
    shortcutStep^[(smallHit i).1] (82 + 288 * i.val) = 1 ∧
      shortcutStep^[(smallHit i).2] (9 * (82 + 288 * i.val) - 1) = 1 := by
  decide +kernel

/-- All 16 small rows `h < 16` (`82 + 288 * h < 4608`) reach 1 on both arms. -/
theorem small_reachesOne {h : ℕ} (hh : h < 16) :
    ReachesOne (parent h) ∧ ReachesOne (9 * parent h - 1) := by
  obtain ⟨e1, e2⟩ := smallHit_ok ⟨h, hh⟩
  exact ⟨(reachesOne_iff_shortcut _).mpr ⟨_, e1⟩, (reachesOne_iff_shortcut _).mpr ⟨_, e2⟩⟩

theorem small_meets {h : ℕ} (hh : h < 16) : Meets (parent h) (9 * parent h - 1) := by
  obtain ⟨e1, e2⟩ := smallHit_ok ⟨h, hh⟩
  exact ⟨_, _, e1.trans e2.symm⟩

private theorem raised_h1_live (h' : ℕ) (hm : h' % 16 = 1) : Live (parent h') := by
  refine ⟨Or.inr (Or.inr ⟨h', rfl, ?_⟩), Or.inr (by unfold parent; omega)⟩
  rintro (⟨z, hz⟩ | ⟨z, hz⟩ | ⟨g, w, eq, _⟩)
  · omega
  · omega
  · have dv : 256 ∣ 4 ^ (g + 11) * w :=
      dvd_mul_of_dvd_left (show (4 : ℕ) ^ 4 ∣ 4 ^ (g + 11) from Nat.pow_dvd_pow 4 (by omega)) w
    obtain ⟨z, hz⟩ := dv
    rw [hz] at eq
    unfold parent at eq
    omega

/-- For every `h ≥ 16` (`4608 ≤ parent h`), there is a smaller live raised row-314 parent
`c < parent h` with `parent h < 14 * c`. -/
theorem raised_witness_below {h : ℕ} (hge : 16 ≤ h) :
    ∃ c, Live c ∧ c % 288 = 82 ∧ c < parent h ∧ parent h < 14 * c ∧
      Row314OwnThreeFourFive.Raised c := by
  let h' := 16 * ((h - 2) / 16) + 1
  have hm : h' % 16 = 1 := by dsimp [h']; omega
  have hlt : h' < h := by dsimp [h']; omega
  have hclose : h ≤ h' + 16 := by dsimp [h']; omega
  refine ⟨parent h', raised_h1_live h' hm, by unfold parent; omega,
    by unfold parent; omega, by unfold parent; omega, ?_⟩
  unfold Row314OwnThreeFourFive.Raised parent
  omega

/-- The fourth arm of `Row314CommonRank.Paid` is impossible at any `h ≥ 16` (`4608 ≤ parent h`)
for any `ThreeRow314Price.weight L fee M` where every raised parent costs at least `14 * fee (parent h)`. -/
theorem fourth_arm_impossible {L M h : ℕ} {fee : ℕ → ℕ} (hge : 16 ≤ h)
    (hlive : Live (parent h))
    (hraise : ∀ c, Row314OwnThreeFourFive.Raised c → 14 * fee (parent h) ≤ fee c) :
    ¬ (∀ c, Live c → c % 288 = 82 → c < parent h →
        ThreeRow314Price.weight L fee M c < ThreeRow314Price.weight L fee M (parent h)) := by
  intro hall
  obtain ⟨c, cl, cr, clt, hratio, raised⟩ := raised_witness_below hge
  have hlt := hall c cl cr clt
  rw [ThreeRow314Price.at_open314 cl cr,
    ThreeRow314Price.at_open314 hlive (by unfold parent; omega)] at hlt
  have hcoef := hraise c raised
  have h1 : fee (parent h) * parent h ≤ fee (parent h) * (14 * c) :=
    Nat.mul_le_mul_left _ hratio.le
  have h2 : fee (parent h) * (14 * c) = (14 * fee (parent h)) * c := by ring
  have h3 : (14 * fee (parent h)) * c ≤ fee c * c := Nat.mul_le_mul_right _ hcoef
  omega

/-- Full normalization of `Row314CommonRank.Paid` on the crossed slice: for EVERY `h : ℕ`
(both small `h < 16` and large `h ≥ 16`), if `Live (parent h)`, `Swapped W (parent h)`, and
every raised parent costs at least `14 * fee (parent h)`, then `Paid W h ↔ Ordinary W h`. -/
theorem paid_iff_ordinary {L M h : ℕ} {fee : ℕ → ℕ}
    (hlive : Live (parent h))
    (sw : Swapped (ThreeRow314Price.weight L fee M) (parent h))
    (hraise : ∀ c, Row314OwnThreeFourFive.Raised c → 14 * fee (parent h) ≤ fee c) :
    Paid (ThreeRow314Price.weight L fee M) h ↔ Ordinary (ThreeRow314Price.weight L fee M) h := by
  constructor
  · intro paid
    rcases paid with merged | contract | ord | ⟨_, hall⟩
    · exact ordinary_of_swapped_meets sw (meets_of_merged merged)
    · exact contracted_is_ordinary contract
    · exact ord
    · by_cases hsmall : h < 16
      · exact ordinary_of_swapped_meets sw (small_meets hsmall)
      · exact (fourth_arm_impossible (by omega) hlive hraise hall).elim
  · intro ord
    exact Or.inr (Or.inr (Or.inl ord))

theorem compSixRank_price_raised {c : ℕ} (hr : Row314OwnThreeFourFive.Raised c) :
    2 ^ 64 ≤ Row314CompSixRank.price c := by
  have hpos : 0 < Row314OwnThreeFourFive.price c := by
    unfold Row314OwnThreeFourFive.price Row314OwnFourFive.price
    split_ifs <;> decide
  simp only [Row314CompSixRank.price, hr, ↓reduceIte]
  exact Nat.le_mul_of_pos_right (2 ^ 64) hpos

/-- Protected-tariff instantiation (covering `Row314CompSixRank`, `Row314RebookedFootprints`,
`Row314TwoFamilyIndependentFootprints`, and `Row314MiddleFootprints` uniformly): whenever
`fee (parent h) ≤ s` and every raised parent satisfies `fee c = s * Row314CompSixRank.price c`,
`Paid ↔ Ordinary` holds for every live crossed caller `h`. -/
theorem paid_iff_ordinary_protected {L M s h : ℕ} {fee : ℕ → ℕ}
    (hlive : Live (parent h))
    (sw : Swapped (ThreeRow314Price.weight L fee M) (parent h))
    (hcaller : fee (parent h) ≤ s)
    (hfixed : ∀ c, Row314OwnThreeFourFive.Raised c → fee c = s * Row314CompSixRank.price c) :
    Paid (ThreeRow314Price.weight L fee M) h ↔ Ordinary (ThreeRow314Price.weight L fee M) h := by
  apply paid_iff_ordinary hlive sw
  intro c hc
  rw [hfixed c hc]
  have hge := compSixRank_price_raised hc
  calc 14 * fee (parent h) ≤ 14 * s := Nat.mul_le_mul_left 14 hcaller
    _ = s * 14 := by ring
    _ ≤ s * 2 ^ 64 := Nat.mul_le_mul_left s (by decide)
    _ ≤ s * Row314CompSixRank.price c := Nat.mul_le_mul_left s hge

/-- Direct instantiation on the hosted `Row314CompSixRank.weight L` rank for any tight non-special
live caller (`h % 2 = 0 ∨ h % 8 = 7`, `h % 32768 ≠ 20871`) with `Swapped`. -/
theorem paid_iff_ordinary_compSixRank {L h : ℕ}
    (hlive : Live (parent h))
    (htight : h % 2 = 0 ∨ h % 8 = 7) (hnspec : h % 32768 ≠ 20871)
    (sw : Swapped (Row314CompSixRank.weight L) (parent h)) :
    Paid (Row314CompSixRank.weight L) h ↔ Ordinary (Row314CompSixRank.weight L) h := by
  apply paid_iff_ordinary_protected (s := 1) hlive sw
  · have nr : ¬ Row314OwnThreeFourFive.Raised (parent h) := by
      unfold Row314OwnThreeFourFive.Raised parent
      rcases htight with e | e <;> omega
    have n6 : parent h % 4608 ≠ 946 := by
      unfold parent
      rcases htight with e | e <;> omega
    simp [Row314CompSixRank.price, nr, n6]
  · intro c _
    ring

#print axioms synchrony
#print axioms ordinary_iff
#print axioms ordinary_of_reachesOne
#print axioms not_collatz_of_unpaid_swapped
#print axioms contracted_is_ordinary
#print axioms no_chain_mod32768
#print axioms no_chain
#print axioms small_reachesOne
#print axioms fourth_arm_impossible
#print axioms paid_iff_ordinary
#print axioms paid_iff_ordinary_protected
#print axioms paid_iff_ordinary_compSixRank

end CollatzConjecture.Row314CrossedPaidNormalize
