import Collatz.Community.Ledger.CenterTransfersPaidWord

/-! All-odd-count center exclusion (part lean-f718649b6240, lemma of n-bce8c3812c by @kelvinleung).
For `0 < C ≤ Z` with `Z ≡ C [MOD 3^q]`, `C*B < 196609*Z` and `C^2*B*2^d < 196609*Z*3^q`, no
paid start `y` reaches `Z` within `d` shortcut steps. Words with at most `q` odd steps transfer to
the center `C` (the address argument of `CenterTransfersPaidWord`, credit to the author of
`TriplingFullHorizonResidual.center_excludes_paid_word`), and the cross inequality `Z*x ≤ C*y`
contradicts `C*B < 196609*Z`. Longer words are cut just after the `q`-th odd inverse step: the
center ancestor `x ≥ 1` forces `3^q ≤ 2^m*C`, and the remaining `s` forward steps at most double.
Corollaries for `B = 1 + 3^q*r`, `r ≤ 98303`: the lower full inverse search fails; with
`q ≥ 4`, `B % 144 = 10` and the lower `forwardCheck B B = false`, `B` is in exact `Residual4`
(the lower bank fails: `h ≤ q` transfers to center 1 without a depth bound, `h > q` needs
`3^q ∣ 2^d+1`, so `3^(q-1) ≤ d` by lifting the exponent, against `d < h ≤ log2 (B+1)`).
This is a sufficient arithmetic criterion only; nothing about how many such `B` occur. -/

namespace CollatzConjecture.CenterExcludesAllPaidWords
open Function TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress

theorem odds_append' (u v : List Bool) : odds (u++v) = odds u + odds v := by
  induction u with
  | nil => simp [odds]
  | cons b u ih => cases b <;> simp only [List.cons_append, odds, ih] <;> omega

theorem route_append (u v : List Bool) (y Z : ℕ) :
    Route (u++v) y Z ↔ ∃ m, Route u y m ∧ Route v m Z := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append, Route]
    constructor
    · intro r; exact ⟨y, rfl, r⟩
    · rintro ⟨m, rfl, r⟩; exact r
  | cons b u ih =>
    cases b with
    | false =>
      simp only [List.cons_append, Route, ih]
      constructor
      · rintro ⟨x, hx, m, r1, r2⟩; exact ⟨m, ⟨x, hx, r1⟩, r2⟩
      · rintro ⟨m, ⟨x, hx, r1⟩, r2⟩; exact ⟨x, hx, m, r1, r2⟩
    | true =>
      simp only [List.cons_append, Route, ih]
      constructor
      · rintro ⟨x, hx, m, r1, r2⟩; exact ⟨m, ⟨x, hx, r1⟩, r2⟩
      · rintro ⟨m, ⟨x, hx, r1⟩, r2⟩; exact ⟨x, hx, m, r1, r2⟩

/-- A suffix (the part of the inverse path next to the endpoint) with exactly `q` odd steps. -/
theorem split_suffix (w : List Bool) (q : ℕ) (h : q ≤ odds w) :
    ∃ u v, w = u ++ v ∧ odds v = q := by
  induction w with
  | nil =>
    have : q = 0 := by simp only [odds] at h; omega
    exact ⟨[], [], rfl, by simp [odds, this]⟩
  | cons b w ih =>
    by_cases hq : q ≤ odds w
    · obtain ⟨u, v, rfl, hv⟩ := ih hq
      exact ⟨b::u, v, rfl, hv⟩
    · refine ⟨[], b::w, rfl, ?_⟩
      cases b <;> simp only [odds] at h ⊢ <;> omega

/-- Forward shortcut steps at most double. -/
theorem route_le {w : List Bool} {y X : ℕ} (r : Route w y X) : X ≤ 2^w.length * y := by
  induction w generalizing y with
  | nil => simp only [Route] at r; simp [r]
  | cons b w ih =>
    cases b with
    | false =>
      obtain ⟨x, hx, rx⟩ := r
      have h1 := ih rx
      have h2 : x ≤ 2*y := by omega
      calc X ≤ 2^w.length * x := h1
        _ ≤ 2^w.length * (2*y) := Nat.mul_le_mul_left _ h2
        _ = 2^(false::w).length * y := by simp only [List.length_cons, pow_succ]; ring
    | true =>
      obtain ⟨x, hx, rx⟩ := r
      have h1 := ih rx
      have h2 : x ≤ 2*y := by omega
      calc X ≤ 2^w.length * x := h1
        _ ≤ 2^w.length * (2*y) := Nat.mul_le_mul_left _ h2
        _ = 2^(true::w).length * y := by simp only [List.length_cons, pow_succ]; ring

theorem route_pos {w : List Bool} {y X : ℕ} (yp : 0 < y) (r : Route w y X) : 0 < X := by
  have e := (route_iff w y X).mp r
  have : 0 < 3^(odds w)*y := by positivity
  have h2 : 0 < 2^w.length * X := by omega
  exact Nat.pos_of_ne_zero (by rintro rfl; simp at h2)

/-- Transfer of a route with at most `q` odd steps to the center, with the cross inequality. -/
theorem transfer {Z C q u : ℕ} {w : List Bool} (hC : 0 < C) (hle : C ≤ Z)
    (cong : Z ≡ C [MOD 3^q]) (hd : odds w ≤ q) (up : 0 < u) (route : Route w u Z) :
    ∃ x, 0 < x ∧ Route w x C ∧ Z*x ≤ C*u := by
  have ha := (address_iff_source w (hC.trans_le hle)).mpr ⟨u, up, route⟩
  have hc : Address w C := by
    unfold Address at ha ⊢
    exact ((cong.of_dvd (pow_dvd_pow 3 hd)).mul_left (2^w.length)).symm.trans ha
  obtain ⟨x, xp, rx⟩ := positive_source w hC hc
  have eB := (route_iff w u Z).mp route
  have eC := (route_iff w x C).mp rx
  have mono := Nat.mul_le_mul_right (offset w) hle
  have ee : 3^(odds w)*(Z*x) ≤ 3^(odds w)*(C*u) := by
    nlinarith only [congrArg (Z*·) eC, congrArg (C*·) eB, mono]
  exact ⟨x, xp, rx, Nat.le_of_mul_le_mul_left ee (by positivity)⟩

/-- Depth-free branch: a paid route with at most `q` odd steps is impossible. -/
theorem no_low_odd_route {B C Z q y : ℕ} {w : List Bool} (hC : 0 < C) (hle : C ≤ Z)
    (cong : Z ≡ C [MOD 3^q]) (low : C*B < 196609*Z) (hd : odds w ≤ q)
    (yp : 0 < y) (pay : 196609*y ≤ B) (route : Route w y Z) : False := by
  obtain ⟨x, xp, _, cross⟩ := transfer hC hle cong hd yp route
  have : 196609*Z ≤ C*B :=
    calc 196609*Z ≤ 196609*(Z*x) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ xp)
      _ ≤ 196609*(C*y) := Nat.mul_le_mul_left _ cross
      _ = C*(196609*y) := by ring
      _ ≤ C*B := Nat.mul_le_mul_left _ pay
  omega

theorem word_of_iterate' (j y : ℕ) :
    ∃ w : List Bool, w.length = j ∧ Route w y (shortcutStep^[j] y) := by
  induction j generalizing y with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨w, hlen, hw⟩ := ih (shortcutStep y)
    by_cases he : Even y
    · refine ⟨false::w, by simp [hlen], shortcutStep y, ?_, hw⟩
      rw [shortcutStep, ite_eq_left he]
      rw [Nat.even_iff] at he
      omega
    · refine ⟨true::w, by simp [hlen], shortcutStep y, ?_, hw⟩
      rw [shortcutStep, ite_eq_right he]
      rw [Nat.even_iff] at he
      omega

/-- The lemma of n-bce8c3812c: no paid inverse word of any odd count near a positive center. -/
theorem no_paid_inverse_word {B C Z q d : ℕ} (hC : 0 < C) (hle : C ≤ Z)
    (cong : Z ≡ C [MOD 3^q]) (low : C*B < 196609*Z)
    (high : C^2*B*2^d < 196609*Z*3^q) :
    ¬ ∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ d ∧ shortcutStep^[j] y = Z := by
  rintro ⟨y, j, yp, pay, jd, hy⟩
  obtain ⟨w, hw, route⟩ := word_of_iterate' j y
  rw [hy] at route
  by_cases ho : odds w ≤ q
  · exact no_low_odd_route hC hle cong low ho yp pay route
  · obtain ⟨u, v, rfl, hv⟩ := split_suffix w q (by omega)
    obtain ⟨m, r1, r2⟩ := (route_append u v y Z).mp route
    have mp : 0 < m := route_pos yp r1
    obtain ⟨x, xp, rx, cross⟩ := transfer hC hle cong hv.le mp r2
    have e := (route_iff v x C).mp rx
    rw [hv] at e
    have h1 : 3^q ≤ 2^v.length*C := by
      have : 3^q ≤ 3^q*x := Nat.le_mul_of_pos_right _ xp
      omega
    have h2 : Z ≤ Z*x := Nat.le_mul_of_pos_right _ xp
    have g := route_le r1
    have hlen : u.length + v.length ≤ d := by
      rw [List.length_append] at hw; omega
    have big : 196609*Z*3^q ≤ C^2*B*2^d :=
      calc 196609*Z*3^q ≤ 196609*(Z*x)*(2^v.length*C) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h1
        _ ≤ 196609*(C*(2^u.length*y))*(2^v.length*C) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
              (cross.trans (Nat.mul_le_mul_left _ g)))
        _ = C^2*(196609*y)*2^(u.length+v.length) := by rw [pow_add]; ring
        _ ≤ C^2*B*2^d := Nat.mul_le_mul (Nat.mul_le_mul_left _ pay)
            (Nat.pow_le_pow_right (by norm_num) hlen)
    omega

open TriplingShortAncestorResidual

theorem two_pow_log2_le {B : ℕ} (hB : 0 < B) : 2^(B.log2+1) ≤ 2*B := by
  have := Nat.log2_self_le (by omega : B ≠ 0)
  rw [pow_succ]; omega

/-- The lower full inverse search fails at `B = 1 + 3^q*r`, `r ≤ 98303` (center 1). -/
theorem lower_full_search_false {B q r : ℕ} (hB : B = 1 + 3^q*r) (hr : r ≤ 98303) :
    search B (B.log2+1) B = false := by
  have bp : 0 < B := by omega
  have cong : B ≡ 1 [MOD 3^q] := by
    rw [hB]; exact ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨r, by omega⟩).symm
  have hd := two_pow_log2_le bp
  have high : 1^2*B*2^(B.log2+1) < 196609*B*3^q := by
    have k1 : 2*B ≤ 2 + 196606*3^q := by
      have : 3^q*r ≤ 3^q*98303 := Nat.mul_le_mul_left _ hr
      omega
    have k2 : 2^(B.log2+1) < 196609*3^q := by
      have : 0 < 3^q := by positivity
      omega
    have := Nat.mul_lt_mul_of_pos_left k2 bp
    calc 1^2*B*2^(B.log2+1) = B*2^(B.log2+1) := by ring
      _ < B*(196609*3^q) := this
      _ = 196609*B*3^q := by ring
  cases s : search B (B.log2+1) B with
  | false => rfl
  | true =>
    exact absurd ((search_iff ..).mp s)
      (no_paid_inverse_word (C := 1) (by norm_num) (by omega) cong (by omega) high)

/-- The short-clock lower search fails as well (its clock is at most the full one). -/
theorem lower_clock_search_false {B q r : ℕ} (hB : B = 1 + 3^q*r) (hr : r ≤ 98303) :
    search B (TriplingSymmetricResidual.clock B) B = false := by
  cases s : search B (TriplingSymmetricResidual.clock B) B with
  | false => rfl
  | true =>
    obtain ⟨y, j, yp, pay, jc, orb⟩ := (search_iff ..).mp s
    have full := lower_full_search_false hB hr
    have : search B (B.log2+1) B = true := (search_iff ..).mpr
      ⟨y, j, yp, pay, jc.trans (min_le_left _ _), orb⟩
    rw [full] at this; exact absurd this (by decide)

theorem odds_rep_true (h : ℕ) : odds (List.replicate h true) = h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [List.replicate_succ, odds, ih]

theorem odds_rep_false (d : ℕ) : odds (List.replicate d false) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [List.replicate_succ, odds, ih]

theorem odd_run (h : ℕ) : ∀ u, 0 < u →
    Route (List.replicate h true) (2^h*u-1) (3^h*u-1) := by
  induction h with
  | zero => intro u _; simp [Route]
  | succ h ih =>
    intro u up
    rw [List.replicate_succ]
    refine ⟨2^h*(3*u)-1, ?_, ?_⟩
    · have t0 : 0 < 2^h*u := by positivity
      have e1 : 2^(h+1)*u = 2*(2^h*u) := by ring
      have e2 : 2^h*(3*u) = 3*(2^h*u) := by ring
      rw [e1, e2]; omega
    · have := ih (3*u) (by omega)
      rwa [show 3^h*(3*u) = 3^(h+1)*u by ring] at this

theorem even_run (d Z : ℕ) : Route (List.replicate d false) (2^d*Z) Z := by
  induction d with
  | zero => simp [Route]
  | succ d ih =>
    rw [List.replicate_succ]
    exact ⟨2^d*Z, by ring, ih⟩

/-- Lifting the exponent at 3: `3^q ∣ 2^d+1` with `q ≥ 1` forces `3^(q-1) ≤ d`. -/
theorem lte_bound {q d : ℕ} (hq : 1 ≤ q) (h : 3^q ∣ 2^d+1) : 3^(q-1) ≤ d := by
  have h3 : 3 ∣ 2^d+1 := (dvd_pow_self 3 (by omega)).trans h
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | hodd
  · exfalso
    have : (2^(k+k)+1) % 3 = 2 := by
      rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]; norm_num
    omega
  · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have lte := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by decide) (by norm_num)
      (by norm_num) hodd
    rw [one_pow] at lte
    have v3 : multiplicity 3 (2+1) = 1 :=
      multiplicity_self (Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, by norm_num⟩)
    rw [v3] at lte
    have hle : q ≤ multiplicity 3 (2^d+1) :=
      (padicValNat_dvd_iff_le (by positivity)).mp h
    have dpos : 0 < d := hodd.pos
    have hv : 3^(q-1) ∣ d :=
      (pow_dvd_pow 3 (by omega : q-1 ≤ multiplicity 3 d)).trans (pow_multiplicity_dvd 3 d)
    exact Nat.le_of_dvd dpos hv

theorem two_pow_big : ∀ t, 27 ≤ t → 2 + 294909*t < 2^t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; omega

/-- The lower bank fails at `B = 1 + 3^q*r` with `q ≥ 4`, `r ≤ 98303`. -/
theorem lower_bank_false {B q r : ℕ} (hB : B = 1 + 3^q*r) (hr : r ≤ 98303) (hq : 4 ≤ q) :
    TriplingExactWordDecision.bank B B = false := by
  cases s : TriplingExactWordDecision.bank B B with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨d, h, u, y, up, yp, dy, ter, fee⟩ := (TriplingExactWordDecision.bank_iff le_rfl).mp s
    obtain ⟨dh, hb⟩ := TriplingExactWordDecision.bounds le_rfl up yp dy ter fee
    have bp : 0 < B := by omega
    have cong : B ≡ 1 [MOD 3^q] := by
      rw [hB]; exact ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨r, by omega⟩).symm
    by_cases hh : h ≤ q
    · have r1 := odd_run h u up
      have yi : 2^h*u-1 = y := by omega
      have zi : 3^h*u-1 = 2^d*B := by omega
      rw [yi, zi] at r1
      have route : Route (List.replicate h true ++ List.replicate d false) y B :=
        (route_append _ _ y B).mpr ⟨2^d*B, r1, even_run d B⟩
      have ho : odds (List.replicate h true ++ List.replicate d false) ≤ q := by
        rw [odds_append', odds_rep_true, odds_rep_false]; omega
      exact no_low_odd_route (C := 1) (by norm_num) (by omega) cong (by omega) ho yp fee route
    · have d1 : 3^q ∣ 2^d*B+1 :=
        ⟨3^(h-q)*u, by rw [← ter, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : q ≤ h)]⟩
      have m := (cong.mul_left (2^d)).add_right 1
      rw [mul_one] at m
      have d2 : 3^q ∣ 2^d+1 := (Nat.ModEq.dvd_iff m (dvd_refl _)).mp d1
      have dge := lte_bound (by omega) d2
      have t27 : 27 ≤ 3^(q-1) :=
        (show (27:ℕ) = 3^3 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      have e3 : 3^q = 3*3^(q-1) := by
        rw [← pow_succ']; congr 1; omega
      have big := two_pow_big _ t27
      have hlt : B+1 < 2^(3^(q-1)) := by
        have : 3^q*r ≤ 3^q*98303 := Nat.mul_le_mul_left _ hr
        omega
      have lg : (B+1).log2 < 3^(q-1) := (Nat.log2_lt (by omega)).mpr hlt
      omega

/-- Sufficient arithmetic criterion for exact `Residual4`. -/
theorem residual4_of_ternary_center {B q r : ℕ} (hB : B = 1 + 3^q*r) (rp : 0 < r)
    (hr : r ≤ 98303) (hq : 4 ≤ q) (h144 : B % 144 = 10)
    (fw : ResistantTwoBlockNative.forwardCheck B B = false) :
    TriplingFullHorizonResidual.Residual4 B := by
  have s1 := lower_full_search_false hB hr
  have s2 := lower_clock_search_false hB hr
  have bk := lower_bank_false hB hr hq
  obtain ⟨k, rfl⟩ : ∃ k, B = 10 + 144*k := ⟨B/144, by omega⟩
  have hk : (10 + 144*k)/144 = k := by omega
  show TriplingFullHorizonResidual.test4 ((10 + 144*k)/144) = false
  rw [hk]
  show (((((ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) ||
        TriplingExactWordDecision.bank (10+144*k) (10+144*k)) &&
      (ResistantTwoBlockNative.forwardCheck (10+144*k) (9*(10+144*k)-1) ||
        TriplingExactWordDecision.bank (10+144*k) (6*(10+144*k)-1))) ||
      (ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) &&
        shortAncestor (10+144*k) (9*(10+144*k)-1))) ||
      (search (10+144*k) (TriplingSymmetricResidual.clock (10+144*k)) (10+144*k) &&
        search (10+144*k) (TriplingSymmetricResidual.clock (10+144*k)) (9*(10+144*k)-1))) ||
      (search (10+144*k) ((10+144*k).log2+1) (10+144*k) &&
        search (10+144*k) ((10+144*k).log2+1) (9*(10+144*k)-1))) = false
  rw [fw, bk, s1, s2]
  simp

end CollatzConjecture.CenterExcludesAllPaidWords

#print axioms CollatzConjecture.CenterExcludesAllPaidWords.no_paid_inverse_word
#print axioms CollatzConjecture.CenterExcludesAllPaidWords.lower_full_search_false
#print axioms CollatzConjecture.CenterExcludesAllPaidWords.residual4_of_ternary_center
