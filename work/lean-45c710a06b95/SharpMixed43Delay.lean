import Collatz.Community.Ledger.OriginalSparseUnpricedSources

/-!
Row 18717, the sharp paper ray `⟨113994523, 107495424, 22412235390346, 21134460321792⟩`
(chunk 292, row 27), on the refinement `t ≡ 55504 (mod 118098)` of n-7ea6b8ba75
(@kelvinleung).

* Upper mixed receipt: with `v = 4134089273343 + 2^43 s` and `t = 55504 + 118098 s`,
  `T^43 v = T^31 (9B-1)` and `196609 v ≤ B`.
* Lower receipt: `196609 * T^29 B ≤ B` on the whole ray.
* Hence original-rank `StepOn` on the family, and the band-except corollaries
  through `OriginalSparsePaidUpper` (no claim of strict old `ResidualBand` membership).
* For every `D ≥ 66` and every `t ∈ [59049·2^D, 59049·2^(D+1))` with `t ≡ 55504 (mod 59049)`
  and `2^D ∣ 136947890 + 3^17 t` (such `t` exist for every `D`): the parent is in the
  family, its source is live (actual paper `S`, no liveness hypothesis), and the upper
  `9B-1` has no direct forward payment (`196609 * T^k(9B-1) ≤ B`) for any
  `k ≤ D+30+⌊D/2⌋`, a horizon strictly beyond `Nat.log 2 B + 1`.
-/

namespace CollatzConjecture.SharpMixed43Delay

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
open OriginalSparseSourceWallet
open OriginalSparseFirstFailure (Sparse upper)
open OneFamilyResidual (StepOn)
open TriplingForwardBandResidual (ResidualBand)
open private odd_then_reserve from Collatz.Community.Ledger.TriplingFixedHeightSparse

/-- The sharp row-18717 paper ray. -/
def sharpRay : RequestRay :=
  ⟨113994523, 107495424, 22412235390346, 21134460321792⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem sharpRay_mem : sharpRay ∈ paperRequests := by
  let chunk := chunks[292]!
  have i : 292 < chunks.length := by decide +kernel
  have cm : chunk ∈ chunks := by
    dsimp only [chunk]
    rw [getElem!_pos chunks 292 i]
    exact List.getElem_mem i
  have row : (OneFamilyPaperRequestBounds.decodeChunk chunk)[27]? = some sharpRay := by
    decide +kernel
  change sharpRay ∈ initialRequests ++ chunks.flatMap OneFamilyPaperRequestBounds.decodeChunk
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨chunk, cm, List.mem_of_getElem? row⟩))

/-- The refinement family: parents of the ray at `t ≡ 55504 (mod 118098)`. -/
def Sharp43Family (B : ℕ) : Prop := ∃ s, B = parent sharpRay (55504+118098*s)

theorem src43_eq (t : ℕ) : source sharpRay t = 113994523+107495424*t := rfl
theorem par43_eq (t : ℕ) : parent sharpRay t = 22412235390346+21134460321792*t := rfl

/-! ### Small general lemmas -/

theorem m43_gap {b c C E a D : ℕ} (hbc : b ≤ c) (base : b^a*C ≤ c^a*E) (ha : a ≤ D) :
    b^D*C ≤ c^D*E := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add, pow_add]
  calc
    b^a*b^e*C = b^e*(b^a*C) := by ring
    _ ≤ b^e*(c^a*E) := Nat.mul_le_mul_left _ base
    _ ≤ c^e*(c^a*E) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbc e)
    _ = c^a*c^e*E := by ring

theorem m43_lt_two_pow (n : ℕ) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have : 1 ≤ 2^n := Nat.one_le_two_pow
    omega

theorem m43_le_two_mul (x : ℕ) : x ≤ 2*shortcutStep x := by
  unfold shortcutStep
  split
  · rename_i h; rw [Nat.even_iff] at h; omega
  · omega

theorem m43_le_pow_mul_iter (j x : ℕ) : x ≤ 2^j*shortcutStep^[j] x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply, pow_succ]
    have h1 := m43_le_two_mul x
    have h2 := Nat.mul_le_mul_left 2 (ih (shortcutStep x))
    calc
      x ≤ 2*shortcutStep x := h1
      _ ≤ 2*(2^j*shortcutStep^[j] (shortcutStep x)) := h2
      _ = 2^j*2*shortcutStep^[j] (shortcutStep x) := by ring

theorem m43_odd_step (h c : ℕ) (hc : 0 < c) :
    shortcutStep (2^(h+1)*c-1) = 2^h*(3*c)-1 := by
  have hx : 0 < 2^h*c := Nat.mul_pos (by positivity) hc
  have e₁ : 2^(h+1)*c = 2*(2^h*c) := by rw [pow_succ]; ring
  have e₂ : 2^h*(3*c) = 3*(2^h*c) := by ring
  rw [e₁, e₂]
  unfold shortcutStep
  rw [ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

theorem m43_odd_run (m : ℕ) : ∀ (a c : ℕ), 0 < c →
    shortcutStep^[m] (2^(m+a)*c-1) = 2^a*(3^m*c)-1 := by
  induction m with
  | zero => intro a c _; simp
  | succ m ih =>
    intro a c hc
    rw [iterate_succ_apply, show m+1+a = (m+a)+1 by omega, m43_odd_step (m+a) c hc,
      ih a (3*c) (by omega)]
    rw [pow_succ]
    congr 2
    ring

theorem m43_align (a d : ℕ) (odd : d%2=1) (r : ℕ) :
    ∃ u < 2^r, 2^r ∣ a+d*u := by
  induction r with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ r ih =>
    obtain ⟨u, hu, k, hk⟩ := ih
    rw [pow_succ]
    by_cases even : k%2=0
    · have e : 2*(k/2)=k := by omega
      refine ⟨u, by omega, k/2, ?_⟩
      calc
        a+d*u = 2^r*k := hk
        _ = 2^r*(2*(k/2)) := by rw [e]
        _ = (2^r*2)*(k/2) := by ring
    · have e : 2*((k+d)/2)=k+d := by omega
      refine ⟨u+2^r, by omega, (k+d)/2, ?_⟩
      calc
        a+d*(u+2^r) = a+d*u+2^r*d := by ring
        _ = 2^r*(k+d) := by rw [hk]; ring
        _ = 2^r*(2*((k+d)/2)) := congrArg (fun x => 2^r*x) e.symm
        _ = (2^r*2)*((k+d)/2) := by ring

theorem m43_prepend {n k fuel x : ℕ}
    (above : ∀ i < k, n ≤ shortcutStep^[i] x)
    (tail : drops n fuel (shortcutStep^[k] x)=false) :
    drops n (fuel+k) x = false := by
  induction k generalizing x with
  | zero => simpa using tail
  | succ k ih =>
    have start := above 0 (by omega)
    simp only [iterate_zero_apply] at start
    simp only [drops, Nat.not_lt.mpr start, and_false, decide_false,
      Bool.false_or]
    apply ih
    · intro i hi
      rw [← iterate_succ_apply]
      exact above (i+1) (by omega)
    · rwa [← iterate_succ_apply]

/-! ### Lower receipt at clock 29 (whole ray) -/

theorem lower_iter (t : ℕ) :
    shortcutStep^[29] (parent sharpRay t) = 91298593+86093442*t := by
  rw [par43_eq, show 22412235390346+21134460321792*t = 22412235390346+2^29*(39366*t) by
    ring, shortcutIterate_add_pow]
  rw [show shortcutStep^[29] 22412235390346 = 91298593 by decide +kernel,
    show shortcutSlope 29 22412235390346 = 2187 by decide +kernel]
  ring

theorem lower_fee (t : ℕ) : 196609*shortcutStep^[29] (parent sharpRay t) ≤ parent sharpRay t := by
  rw [lower_iter, par43_eq]
  omega

/-! ### Upper mixed43 receipt: `T^43 v = T^31 (9B-1)` -/

/-- The ancestor of the mixed43 receipt (stride `2^43` per step `118098` of `t`). -/
def anc43 (s : ℕ) : ℕ := 4134089273343+2^43*s

theorem upper_parent (t : ℕ) :
    upper (parent sharpRay t) = 201710118513113+190210142896128*t := by
  show 9*(22412235390346+21134460321792*t)-1 = _
  omega

theorem mixed43 (s : ℕ) :
    shortcutStep^[43] (anc43 s) = shortcutStep^[31] (upper (parent sharpRay (55504+118098*s))) := by
  rw [upper_parent, show 201710118513113+190210142896128*(55504+118098*s) =
      10557625481425201625+2^31*(10460353203*s) by ring,
    anc43, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[43] 4134089273343 = 10751898832562 by decide +kernel,
    show shortcutSlope 43 4134089273343 = 22876792454961 by decide +kernel,
    show shortcutStep^[31] 10557625481425201625 = 10751898832562 by decide +kernel,
    show shortcutSlope 31 10557625481425201625 = 2187 by decide +kernel]
  ring

theorem anc_fee (s : ℕ) : 196609*anc43 s ≤ parent sharpRay (55504+118098*s) := by
  rw [anc43, par43_eq, show (2:ℕ)^43 = 8796093022208 by norm_num]
  omega

theorem anc_below_source (s : ℕ) : anc43 s < source sharpRay (55504+118098*s) := by
  rw [anc43, src43_eq, show (2:ℕ)^43 = 8796093022208 by norm_num]
  omega

/-- Original-rank `StepOn` on the family: lower wallet at clock 29, upper mixed43
receipt through the cheap ancestor `anc43 s`. -/
theorem stepOn_family : StepOn Sharp43Family := by
  intro P hp B pB sB mem below
  obtain ⟨s, rfl⟩ := mem
  have pl : 0 < shortcutStep^[29] (parent sharpRay (55504+118098*s)) := by
    rw [lower_iter]; omega
  have pa : 0 < anc43 s := by unfold anc43; omega
  have low := (TriplingR3NativeAdapter.labels hp 29 _).trans
    (label_of_sourceWallet hp sB below pl (sourceWallet_of_fee (lower_fee _)))
  have va := label_of_sourceWallet hp sB below pa (sourceWallet_of_fee (anc_fee s))
  have high : P (upper (parent sharpRay (55504+118098*s))) ↔ P 1 := by
    refine (TriplingR3NativeAdapter.labels hp 31 _).trans ?_
    rw [← mixed43]
    exact (TriplingR3NativeAdapter.labels hp 43 (anc43 s)).symm.trans va
  exact low.trans high.symm

theorem noDivergentOrbit_iff_band_except_family :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → Sparse B → ResidualBand B → ¬ Sharp43Family B → Q HasBoundedOrbit B :=
  OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except stepOn_family

theorem collatz_iff_band_except_family :
    (∀ n, 0 < n → ReachesOne n) ↔ StepOn (fun B => ResidualBand B ∧ ¬ Sharp43Family B) :=
  OriginalSparsePaidUpper.collatz_iff_band_except stepOn_family

/-! ### The growing-delay parents -/

private theorem prefix_data : ∀ i : Fin 15,
    113994523 ≤ shortcutStep^[i.val] 113994523 ∧
    2^i.val ≤ shortcutSlope i.val 113994523 := by
  decide +kernel

theorem sharpRay_prefix (t i : ℕ) (hi : i ≤ 14) :
    source sharpRay t ≤ shortcutStep^[i] (source sharpRay t) := by
  let w := 2^(14-i)*(6561*t)
  have coordinate : source sharpRay t = 113994523+2^i*w := by
    change 113994523+107495424*t = 113994523+2^i*(2^(14-i)*(6561*t))
    rw [← Nat.mul_assoc, ← pow_add, show i+(14-i)=14 by omega]
    norm_num
    ring
  conv_rhs => rw [coordinate, shortcutIterate_add_pow]
  have h := prefix_data ⟨i, by omega⟩
  rw [coordinate]
  exact Nat.add_le_add h.1 (Nat.mul_le_mul_right w h.2)

theorem sharpRay_tail (t : ℕ) :
    shortcutStep^[14] (source sharpRay t) = 410843669+387420489*t := by
  rw [show source sharpRay t = 113994523+2^14*(6561*t) by
    change 113994523+107495424*t = 113994523+2^14*(6561*t)
    norm_num
    ring, shortcutIterate_add_pow]
  rw [show shortcutStep^[14] 113994523 = 410843669 by decide +kernel,
    show shortcutSlope 14 113994523 = 59049 by decide +kernel]
  ring

private theorem upper_prefix_data : ∀ i : Fin 31,
    113994523 ≤ shortcutStep^[i.val] 201710118513113 ∧
    107495424 ≤ shortcutSlope i.val 201710118513113*(2^(30-i.val)*177147) := by
  decide +kernel

theorem upper_prefix (t i : ℕ) (hi : i ≤ 30) :
    source sharpRay t ≤ shortcutStep^[i] (upper (parent sharpRay t)) := by
  have coordinate : upper (parent sharpRay t) = 201710118513113+2^i*(2^(30-i)*(177147*t)) := by
    rw [upper_parent, ← Nat.mul_assoc, ← pow_add, show i+(30-i)=30 by omega]
    ring
  rw [coordinate, shortcutIterate_add_pow, src43_eq]
  have h := upper_prefix_data ⟨i, by omega⟩
  have h2 := Nat.mul_le_mul_right t h.2
  have e : shortcutSlope i 201710118513113*(2^(30-i)*(177147*t)) =
      shortcutSlope i 201710118513113*(2^(30-i)*177147)*t := by ring
  rw [e]
  exact Nat.add_le_add h.1 h2

theorem upper_thirty (t : ℕ) :
    shortcutStep^[30] (upper (parent sharpRay t)) = 410843668+387420489*t := by
  rw [upper_parent, show 201710118513113+190210142896128*t =
      201710118513113+2^30*(177147*t) by ring, shortcutIterate_add_pow,
    show shortcutStep^[30] 201710118513113 = 410843668 by decide +kernel,
    show shortcutSlope 30 201710118513113 = 2187 by decide +kernel]
  ring

/-- `2^D (2^30 n + 1) ≤ 3^D · 3^18 t` for `D ≥ 66`, with `n` the source. -/
theorem source_reserve {D t : ℕ} (hD : 66 ≤ D) (big : 113994523 ≤ t) :
    2^D*(2^30*source sharpRay t+1) ≤ 3^D*(387420489*t) := by
  rw [src43_eq]
  have g := m43_gap (b := 2) (c := 3) (C := 2^30*107495425+1) (E := 387420489)
    (by norm_num) (by norm_num) hD
  have hn : 2^30*(113994523+107495424*t)+1 ≤ (2^30*107495425+1)*t := by
    rw [show (2:ℕ)^30 = 1073741824 by norm_num]
    omega
  calc
    2^D*(2^30*(113994523+107495424*t)+1) ≤ 2^D*((2^30*107495425+1)*t) :=
      Nat.mul_le_mul_left _ hn
    _ = (2^D*(2^30*107495425+1))*t := by ring
    _ ≤ (3^D*387420489)*t := Nat.mul_le_mul_right _ g
    _ = 3^D*(387420489*t) := by ring

/-- `2^D 2^⌊D/2⌋ · 107495425 ≤ 3^D · 3^17` for `D ≥ 66`. -/
theorem half_reserve {D : ℕ} (hD : 66 ≤ D) :
    2^D*2^(D/2)*107495425 ≤ 3^D*129140163 := by
  have g := m43_gap (b := 8) (c := 9) (C := 2*107495425) (E := 129140163) (a := 33)
    (D := D/2) (by norm_num) (by norm_num) (by omega)
  have p1 : 2^D*2^(D/2) ≤ 2*8^(D/2) := by
    rw [← pow_add, show (8:ℕ) = 2^3 by norm_num, ← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 : 9^(D/2) ≤ 3^D := by
    rw [show (9:ℕ) = 3^2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc
    2^D*2^(D/2)*107495425 ≤ 2*8^(D/2)*107495425 := Nat.mul_le_mul_right _ p1
    _ = 8^(D/2)*(2*107495425) := by ring
    _ ≤ 9^(D/2)*129140163 := g
    _ ≤ 3^D*129140163 := Nat.mul_le_mul_right _ p2

theorem m43_half_step (y : ℕ) : shortcutStep (2*(y-1)) = y-1 := by
  unfold shortcutStep
  rw [if_pos (even_two_mul _)]
  omega

theorem m43_arith_e {t y : ℕ} (hmid : 2*y = 3*(136947890+129140163*t)) :
    410843668+387420489*t = 2*(y-1) := by
  rw [Nat.mul_sub_one, hmid]
  exact (Nat.sub_eq_of_eq_add (by ring)).symm

theorem m43_lin1 (t : ℕ) : 2*(113994523+107495424*t+1) ≤ 3*(136947890+129140163*t) := by
  omega

theorem m43_arith_src {t y : ℕ} (hmid : 2*y = 3*(136947890+129140163*t)) :
    113994523+107495424*t+1 ≤ y := by
  have h : 2*(113994523+107495424*t+1) ≤ 2*y := (m43_lin1 t).trans_eq hmid.symm
  exact Nat.le_of_mul_le_mul_left h (by norm_num)

theorem m43_mid_eq {D t c : ℕ} (hD : 1 ≤ D) (hc : 136947890+129140163*t = 2^D*c) :
    2*(2^(D-1)*(3*c)) = 3*(136947890+129140163*t) := by
  have hD1 : 2^D = 2*2^(D-1) := by rw [← pow_succ', Nat.sub_add_cancel hD]
  rw [hc, hD1]; ring

theorem upper_31 {D t c : ℕ} (hD : 1 ≤ D) (hc : 136947890+129140163*t = 2^D*c) :
    shortcutStep^[31] (upper (parent sharpRay t)) = 2^(D-1)*(3*c)-1 := by
  rw [show (31:ℕ) = 30+1 from rfl, iterate_succ_apply', upper_thirty,
    m43_arith_e (m43_mid_eq hD hc)]
  exact m43_half_step _

theorem upper_mid {D t c m : ℕ} (hD : 1 ≤ D) (hc : 136947890+129140163*t = 2^D*c)
    (pc : 0 < c) (hm : m ≤ D-1) :
    source sharpRay t ≤ shortcutStep^[m+31] (upper (parent sharpRay t)) := by
  rw [iterate_add_apply, upper_31 hD hc]
  have hs := m43_arith_src (m43_mid_eq hD hc)
  have run := m43_odd_run m (D-1-m) (3*c) (by omega)
  rw [show m+(D-1-m) = D-1 by omega] at run
  rw [run, src43_eq]
  have le1 : 2^(D-1-m)*(2^m*(3*c)) ≤ 2^(D-1-m)*(3^m*(3*c)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) m))
  have e : 2^(D-1-m)*(2^m*(3*c)) = 2^(D-1)*(3*c) := by
    rw [← Nat.mul_assoc, ← pow_add, show D-1-m+m = D-1 by omega]
  clear run hc
  omega

theorem m43_pay_of_src {t x : ℕ} (h : source sharpRay t ≤ x) :
    parent sharpRay t < 196609*x := by
  rw [src43_eq] at h
  rw [par43_eq]
  omega

section Delay

variable {D t : ℕ} (hD : 66 ≤ D) (lo : 59049*2^D ≤ t) (hi : t < 59049*2^(D+1))
  (tern : t % 59049 = 55504) (dy : 2^D ∣ 136947890+129140163*t)

include hD dy in
theorem t_even : t % 2 = 0 := by
  obtain ⟨k, hk⟩ := dy
  have hD1 : 2^D = 2*2^(D-1) := by rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ D by omega)]
  rw [hD1, Nat.mul_assoc] at hk
  have ev : Even (136947890+129140163*t) := hk ▸ even_two_mul _
  rw [Nat.even_add, Nat.even_mul] at ev
  have e1 : Even 136947890 := Nat.even_iff.mpr (by norm_num)
  have e2 : ¬ Even 129140163 := Nat.even_iff.not.mpr (by norm_num)
  rcases ev.mp e1 with h | h
  · exact absurd h e2
  · exact Nat.even_iff.mp h

include hD tern dy in
theorem family_of_delay : Sharp43Family (parent sharpRay t) := by
  have ev := t_even hD dy
  refine ⟨t/118098, ?_⟩
  congr 1
  omega

include hD lo in
theorem t_big : 113994524 ≤ t := by
  have p := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hD
  rw [show (2:ℕ)^66 = 73786976294838206464 by norm_num] at p
  omega

include hi in
theorem source_lt : source sharpRay t < 2^(D+44) := by
  rw [src43_eq, pow_add, show (2:ℕ)^44 = 17592186044416 by norm_num]
  rw [pow_succ] at hi
  have : 1 ≤ 2^D := Nat.one_le_two_pow
  omega

include hi in
theorem parent_lt : parent sharpRay t < 2^(D+62) := by
  rw [par43_eq, pow_add, show (2:ℕ)^62 = 4611686018427387904 by norm_num]
  rw [pow_succ] at hi
  have : 1 ≤ 2^D := Nat.one_le_two_pow
  omega

include hD lo hi dy in
theorem live_of_delay :
    drops (source sharpRay t) (source sharpRay t).size (source sharpRay t) = false := by
  obtain ⟨k, hk⟩ := dy
  let n := source sharpRay t
  have pk : 0 < 3*k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hk; omega
    · omega
  have eqn : shortcutStep^[14] n+1 = 2^D*(3*k) := by
    dsimp only [n]
    rw [sharpRay_tail]
    calc
      410843669+387420489*t+1 = 3*(136947890+129140163*t) := by ring
      _ = 2^D*(3*k) := by rw [hk]; ring
  have start : n ≤ 2^D*(3*k)-1 := by
    have h := sharpRay_prefix t 14 le_rfl
    change n ≤ shortcutStep^[14] n at h
    omega
  have reserve : 2^30*n ≤ 3^D*(3*k)-1 := by
    have r := source_reserve (t := t) hD (by have := t_big hD lo; omega)
    have q : 387420489*t ≤ 3*(2^D*k) := by rw [← hk]; omega
    have r2 : 2^D*(2^30*n+1) ≤ 2^D*(3^D*(3*k)) := by
      calc
        2^D*(2^30*n+1) ≤ 3^D*(387420489*t) := r
        _ ≤ 3^D*(3*(2^D*k)) := Nat.mul_le_mul_left _ q
        _ = 2^D*(3^D*(3*k)) := by ring
    have r3 := Nat.le_of_mul_le_mul_left r2 (by positivity)
    omega
  have tail := odd_then_reserve n D 30 (3*k) pk start reserve
  have loc : shortcutStep^[14] n = 2^D*(3*k)-1 := by omega
  rw [← loc] at tail
  have full := m43_prepend (k:=14) (fun i hi => sharpRay_prefix t i (by omega)) tail
  have fuel : n.size ≤ D+44 := Nat.size_le.mpr (source_lt hi)
  show drops n n.size n = false
  cases test : drops n n.size n with
  | false => rfl
  | true =>
    have bad := drops_mono n (30+D+14) n.size n (by omega) test
    rw [full] at bad
    contradiction

include hD lo hi dy in
theorem unpriced_of_delay : UnpricedSource (parent sharpRay t) (source sharpRay t) :=
  ⟨sharpRay, sharpRay_mem, t, rfl, le_rfl, live_of_delay hD lo hi dy⟩

include hD lo hi dy in
/-- Actual paper `S` at the parent, with no liveness hypothesis. -/
theorem sparse_of_delay : Sparse (parent sharpRay t) := by
  obtain ⟨stride, bounds⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds sharpRay sharpRay_mem
  obtain ⟨_, profile, _⟩ := bounds t
  exact sparse_of_request sharpRay_mem stride profile (live_of_delay hD lo hi dy)

include hD hi in
theorem log_lt_horizon : Nat.log 2 (parent sharpRay t) + 1 < D+30+D/2 := by
  have pB : parent sharpRay t ≠ 0 := by rw [par43_eq]; omega
  have h := Nat.pow_log_le_self 2 pB
  have hl : Nat.log 2 (parent sharpRay t) < D+62 := by
    by_contra c
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_of_not_lt c)
    have := parent_lt hi
    omega
  omega

include hD lo in
theorem late_big {c : ℕ} (hc : 136947890+129140163*t = 2^D*c) :
    2^(D/2)*(source sharpRay t)+1 ≤ 3^D*c := by
  have hr := half_reserve hD
  have tb := t_big hD lo
  have n1 : source sharpRay t+1 ≤ 107495425*t := by rw [src43_eq]; omega
  have a1 : 2^(D/2)*(source sharpRay t)+1 ≤ 2^(D/2)*(107495425*t) := by
    have m1 := Nat.mul_le_mul_left (2^(D/2)) n1
    rw [Nat.mul_add, Nat.mul_one] at m1
    have : 1 ≤ 2^(D/2) := Nat.one_le_two_pow
    omega
  have q : 129140163*t ≤ 2^D*c := by rw [← hc]; omega
  have a2 : 2^D*(2^(D/2)*(107495425*t)) ≤ 2^D*(3^D*c) := by
    calc
      2^D*(2^(D/2)*(107495425*t)) = (2^D*2^(D/2)*107495425)*t := by ring
      _ ≤ (3^D*129140163)*t := Nat.mul_le_mul_right _ hr
      _ = 3^D*(129140163*t) := by ring
      _ ≤ 3^D*(2^D*c) := Nat.mul_le_mul_left _ q
      _ = 2^D*(3^D*c) := by ring
  have a3 := Nat.le_of_mul_le_mul_left a2 (by positivity)
  omega

theorem m43_fin_arith {n j h z Y : ℕ} (hjh : 2^j ≤ 2^h) (big : 2^h*n+1 ≤ Y)
    (hz : Y-1 ≤ 2^j*z) : n ≤ z := by
  have h1 : 2^j*n ≤ 2^h*n := Nat.mul_le_mul_right _ hjh
  have h2 : 2^j*n ≤ 2^j*z := by omega
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

include hD lo in
theorem upper_late {c j : ℕ} (hc : 136947890+129140163*t = 2^D*c) (pc : 0 < c)
    (hj : j ≤ D/2) :
    source sharpRay t ≤ shortcutStep^[j+(D+30)] (upper (parent sharpRay t)) := by
  have hy : shortcutStep^[D+30] (upper (parent sharpRay t)) = 3^D*c-1 := by
    have run := m43_odd_run (D-1) 0 (3*c) (by omega)
    rw [Nat.add_zero, pow_zero, Nat.one_mul] at run
    rw [show D+30 = (D-1)+31 by omega, iterate_add_apply, upper_31 (by omega) hc, run,
      ← Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ D by omega)]
  rw [iterate_add_apply, hy]
  exact m43_fin_arith (Nat.pow_le_pow_right (by norm_num) hj) (late_big hD lo hc)
    (m43_le_pow_mul_iter j (3^D*c-1))

include hD lo dy in
/-- No direct forward payment of the upper `9B-1` through clock `D+30+⌊D/2⌋`. -/
theorem upper_no_payment (k : ℕ) (hk : k ≤ D+30+D/2) :
    parent sharpRay t < 196609*shortcutStep^[k] (upper (parent sharpRay t)) := by
  apply m43_pay_of_src
  obtain ⟨c, hc⟩ := dy
  have pc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc; omega
    · exact h
  by_cases k30 : k ≤ 30
  · exact upper_prefix t k k30
  by_cases kmid : k ≤ D+30
  · obtain ⟨m, rfl⟩ : ∃ m, k = m+31 := ⟨k-31, by omega⟩
    exact upper_mid (by omega) hc pc (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, k = j+(D+30) := ⟨k-(D+30), by omega⟩
    exact upper_late hD lo hc pc (by omega)

include hD lo hi tern dy in
/-- The growing-delay certificate for one `t_D`. -/
theorem delay_certificate :
    Sharp43Family (parent sharpRay t) ∧ UnpricedSource (parent sharpRay t) (source sharpRay t) ∧
      Sparse (parent sharpRay t) ∧ (source sharpRay t).size ≤ D+44 ∧
      (parent sharpRay t).size ≤ D+62 ∧ Nat.log 2 (parent sharpRay t) + 1 < D+30+D/2 ∧
      ∀ k ≤ D+30+D/2, parent sharpRay t < 196609*shortcutStep^[k] (upper (parent sharpRay t)) :=
  ⟨family_of_delay hD tern dy, unpriced_of_delay hD lo hi dy, sparse_of_delay hD lo hi dy,
    Nat.size_le.mpr (source_lt hi), Nat.size_le.mpr (parent_lt hi), log_lt_horizon hD hi,
    fun k hk => upper_no_payment hD lo dy k hk⟩

end Delay

/-- For every `D` the CRT cofactor `t_D` exists. -/
theorem exists_tD (D : ℕ) : ∃ t, 59049*2^D ≤ t ∧ t < 59049*2^(D+1) ∧
    t % 59049 = 55504 ∧ 2^D ∣ 136947890+129140163*t := by
  obtain ⟨u, hu, hdvd⟩ := m43_align (136947890+129140163*(55504+59049*2^D))
    (129140163*59049) (by norm_num) D
  refine ⟨55504+59049*(2^D+u), by omega, ?_, by omega, ?_⟩
  · rw [pow_succ]; omega
  · have e : 136947890+129140163*(55504+59049*(2^D+u)) =
        136947890+129140163*(55504+59049*2^D)+129140163*59049*u := by ring
    rw [e]; exact hdvd

/-- Cofinality: above every bound there is an actual paper parent of the family whose
upper has no direct forward payment through `D+30+⌊D/2⌋ > log2 B + 1`. -/
theorem cofinal (N : ℕ) : ∃ D t, 66 ≤ D ∧ N < parent sharpRay t ∧ Sharp43Family (parent sharpRay t) ∧
    Sparse (parent sharpRay t) ∧ Nat.log 2 (parent sharpRay t) + 1 < D+30+D/2 ∧
    ∀ k ≤ D+30+D/2, parent sharpRay t < 196609*shortcutStep^[k] (upper (parent sharpRay t)) := by
  obtain ⟨D, hD, h2⟩ : ∃ D, 66 ≤ D ∧ N ≤ D := ⟨max 66 N, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨t, lo, hi, tern, dy⟩ := exists_tD D
  obtain ⟨fam, _, sp, _, _, lg, pay⟩ := delay_certificate hD lo hi tern dy
  refine ⟨D, t, hD, ?_, fam, sp, lg, pay⟩
  have h1 := m43_lt_two_pow D
  rw [par43_eq]
  omega

#print axioms stepOn_family
#print axioms noDivergentOrbit_iff_band_except_family
#print axioms collatz_iff_band_except_family
#print axioms delay_certificate
#print axioms exists_tD
#print axioms cofinal

end CollatzConjecture.SharpMixed43Delay
