import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! Center lemma without the small-center hypothesis (part lean-dfc785c1c91f, asked for in
n-7c38ecdcea). The argument is the one of the private
`TriplingFullHorizonResidual.center_excludes_paid_word` (credit to its author), stopped at the
cross inequality and cancelled by `B`: a paid word route into `B` transfers to a paid word route
into any center `C ≤ B` with `B ≡ C [MOD 3^q]`, whenever the word has at most `q` odd steps.
Corollaries: the centers 34083991 and 9*34083991-1 = 306755918 have no paid route at all
(their paid sources are at most 173, resp. 1560, and those shortcut orbits never reach them),
so these centers exclude every paid word with at most `q` odd steps. No comparison is proved. -/

namespace CollatzConjecture.CenterTransfersPaidWord
open Function TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress

theorem center_transfers_paid_word {B C q y : ℕ} {w : List Bool}
    (hC : 0 < C) (hle : C ≤ B)
    (cong : B ≡ C [MOD 3^q]) (hd : odds w ≤ q)
    (yp : 0 < y) (paid : 196609*y ≤ B) (route : Route w y B) :
    ∃ x, 0 < x ∧ 196609*x ≤ C ∧ Route w x C := by
  have ha := (address_iff_source w (hC.trans_le hle)).mpr ⟨y, yp, route⟩
  have hc : Address w C := by
    unfold Address at ha ⊢
    exact ((cong.of_dvd (pow_dvd_pow 3 hd)).mul_left (2^w.length)).symm.trans ha
  obtain ⟨x,xp,rx⟩ := positive_source w hC hc
  have eB := (route_iff w y B).mp route
  have eC := (route_iff w x C).mp rx
  have mono := Nat.mul_le_mul_right (offset w) hle
  have ee : 3^(odds w)*(B*x) ≤ 3^(odds w)*(C*y) := by
    nlinarith only [congrArg (B*·) eC, congrArg (C*·) eB, mono]
  have cross := Nat.le_of_mul_le_mul_left ee (by positivity)
  have cash : (196609*x) * B ≤ C*B := by
    calc
      (196609*x) * B = 196609 * (B*x) := by ring
      _ ≤ 196609 * (C*y) := Nat.mul_le_mul_left _ cross
      _ = C*(196609*y) := by ring
      _ ≤ C*B := Nat.mul_le_mul_left _ paid
  exact ⟨x, xp, Nat.le_of_mul_le_mul_right cash (hC.trans_le hle), rx⟩

/-- One shortcut step. -/
def shortStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3*n+1) / 2

/-- Fuel-bounded check that the shortcut orbit of `n` avoids `C` until it enters `{0,1,2}`. -/
def avoids (C : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, n => (n != C) && (decide (n ≤ 2) || avoids C k (shortStep n))

theorem route_small {w : List Bool} {n X : ℕ} (hn : n ≤ 2) (r : Route w n X) : X ≤ 2 := by
  induction w generalizing n with
  | nil => simp only [Route] at r; omega
  | cons b w ih =>
    cases b with
    | false =>
      obtain ⟨x, hx, rx⟩ := r
      exact ih (by omega) rx
    | true =>
      obtain ⟨x, hx, rx⟩ := r
      exact ih (by omega) rx

theorem route_step {b : Bool} {w : List Bool} {n X : ℕ} (r : Route (b :: w) n X) :
    Route w (shortStep n) X := by
  cases b with
  | false =>
    obtain ⟨x, hx, rx⟩ := r
    have : shortStep n = x := by unfold shortStep; split <;> omega
    rw [this]; exact rx
  | true =>
    obtain ⟨x, hx, rx⟩ := r
    have : shortStep n = x := by unfold shortStep; split <;> omega
    rw [this]; exact rx

theorem avoids_route {C : ℕ} (hC : 2 < C) :
    ∀ (w : List Bool) (k n X : ℕ), avoids C k n = true → Route w n X → X ≠ C := by
  intro w
  induction w with
  | nil =>
    intro k n X h r
    simp only [Route] at r
    subst r
    cases k with
    | zero => simp [avoids] at h
    | succ k =>
      simp only [avoids, Bool.and_eq_true, bne_iff_ne] at h
      exact h.1
  | cons b w ih =>
    intro k n X h r
    cases k with
    | zero => simp [avoids] at h
    | succ k =>
      simp only [avoids, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h.2 with hs | hs
      · have := route_small hs r; omega
      · exact ih k (shortStep n) X hs (route_step r)

theorem avoids_34083991 : ∀ x < 174, 0 < x → avoids 34083991 100 x = true := by
  decide +kernel

theorem avoids_306755918 : ∀ x < 1561, 0 < x → avoids 306755918 140 x = true := by
  decide +kernel

/-- The center 34083991 has no paid word route. -/
theorem no_paid_route_34083991 {w : List Bool} {x : ℕ} (xp : 0 < x)
    (hx : 196609*x ≤ 34083991) : ¬ Route w x 34083991 := fun r =>
  avoids_route (by decide) w 100 x 34083991 (avoids_34083991 x (by omega) xp) r rfl

/-- The center 9*34083991-1 = 306755918 has no paid word route. -/
theorem no_paid_route_306755918 {w : List Bool} {x : ℕ} (xp : 0 < x)
    (hx : 196609*x ≤ 306755918) : ¬ Route w x 306755918 := fun r =>
  avoids_route (by decide) w 140 x 306755918 (avoids_306755918 x (by omega) xp) r rfl

/-- `B ≡ 34083991 [MOD 3^q]` excludes every paid word with at most `q` odd steps into `B`. -/
theorem center_34083991_excludes_paid_word {B q y : ℕ} {w : List Bool}
    (hle : 34083991 ≤ B) (cong : B ≡ 34083991 [MOD 3^q]) (hd : odds w ≤ q)
    (yp : 0 < y) (paid : 196609*y ≤ B) (route : Route w y B) : False := by
  obtain ⟨x, xp, hx, rx⟩ := center_transfers_paid_word (by decide) hle cong hd yp paid route
  exact no_paid_route_34083991 xp hx rx

/-- `B ≡ 306755918 [MOD 3^q]` excludes every paid word with at most `q` odd steps into `B`. -/
theorem center_306755918_excludes_paid_word {B q y : ℕ} {w : List Bool}
    (hle : 306755918 ≤ B) (cong : B ≡ 306755918 [MOD 3^q]) (hd : odds w ≤ q)
    (yp : 0 < y) (paid : 196609*y ≤ B) (route : Route w y B) : False := by
  obtain ⟨x, xp, hx, rx⟩ := center_transfers_paid_word (by decide) hle cong hd yp paid route
  exact no_paid_route_306755918 xp hx rx

end CollatzConjecture.CenterTransfersPaidWord

#print axioms CollatzConjecture.CenterTransfersPaidWord.center_transfers_paid_word
#print axioms CollatzConjecture.CenterTransfersPaidWord.center_34083991_excludes_paid_word
#print axioms CollatzConjecture.CenterTransfersPaidWord.center_306755918_excludes_paid_word
