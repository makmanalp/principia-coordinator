import Collatz.Community.Ledger.SeparateWalletStrict

/-!
# A cofinal previously unpaid height-three phase (from n-ad9f991db7, @kelvinleung)

For every `s`, with `A = 2050 + 2^420*s` and `B = 2^A*3^260 - 908`, the integer `B` is an
actual low-224 height-three parent (`B % 576 = 244`) and the bounded finite test
`SeparateWalletCriterion.passes B` fails (in particular `Accepted B = false`), at the
original inclusive horizon `max 768 B.log2`.

Proof: the two arms reach `2^(A-51)*3^296-1` and `2^(A-51)*3^286-1` at clock 51
(`shortcutIterate_add_pow` on positive representatives), then run on the `-1` centre to
`L = 3^10*M-1`, `U = M-1`, `M = 3^(A+235)`, at clock `A`. For the next 420 clocks a single
kernel table at `M₀ = 3^2285` gives `T^r U₀ < T^r L₀` and `slope_r U₀ ≤ 3^10 * slope_r L₀`;
since `M - M₀` is a multiple of `2^420` (square induction) the strict order transports.
-/

namespace CollatzConjecture.HelperPaidHeightThreePhase
open Function TriplingNineStackedThree EvenCoverActualParent CommonRankParentTail
open EvenCoverParentDensity (Accepted)
open SeparateWalletCriterion (arm passes arm_iff)
open private reject from Collatz.Community.Ledger.SeparateWalletStrict
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

theorem minimum (x k : ℕ) : x ≤ 2^k*shortcutStep^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have e : x ≤ 2*shortcutStep x := by simp only [shortcutStep,Nat.even_iff];split <;> omega
    have f:=Nat.mul_le_mul_left 2 (ih (shortcutStep x))
    rw [pow_succ,iterate_succ_apply]
    exact e.trans (f.trans_eq (by ring))

theorem run (k u : ℕ) (pu : 0<u) : shortcutStep^[k] (2^k*u-1)=3^k*u-1 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have pos : 0<2^k*u := Nat.mul_pos (Nat.two_pow_pos _) pu
    have step : shortcutStep (2^(k+1)*u-1) = 2^k*(3*u)-1 := by
      have e : 2^(k+1)*u=2*(2^k*u) := by rw [pow_succ];ring
      have f : 2^k*(3*u)=3*(2^k*u) := by ring
      rw [e,f];simp only [shortcutStep,Nat.even_iff]
      split <;> omega
    rw [iterate_succ_apply,step,ih _ (by omega),pow_succ]
    congr 1;ring

/-- Single-pass checker: strict order of the two states and the slope comparison. -/
def chk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, l, u, a, b => decide (u<l) && decide (b≤a)
  | n+1, l, u, a, b => (decide (u<l) && decide (b≤a)) &&
      chk n (shortcutStep l) (shortcutStep u)
        ((if Even l then 1 else 3)*a) ((if Even u then 1 else 3)*b)

theorem chk_spec (n : ℕ) : ∀ l u a b, chk n l u a b = true → ∀ r ≤ n,
    shortcutStep^[r] u < shortcutStep^[r] l ∧ b*shortcutSlope r u ≤ a*shortcutSlope r l := by
  induction n with
  | zero =>
    intro l u a b h r hr
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain rfl : r = 0 := by omega
    simpa [shortcutSlope] using h
  | succ n ih =>
    intro l u a b h r hr
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1,h2⟩,h3⟩ := h
    cases r with
    | zero => simpa [shortcutSlope] using And.intro h1 h2
    | succ r =>
      obtain ⟨p,q⟩ := ih _ _ _ _ h3 r (by omega)
      rw [iterate_succ_apply, iterate_succ_apply]
      refine ⟨p, ?_⟩
      simp only [shortcutSlope]
      calc b*((if Even u then 1 else 3)*shortcutSlope r (shortcutStep u))
          = ((if Even u then 1 else 3)*b)*shortcutSlope r (shortcutStep u) := by ring
        _ ≤ ((if Even l then 1 else 3)*a)*shortcutSlope r (shortcutStep l) := q
        _ = a*((if Even l then 1 else 3)*shortcutSlope r (shortcutStep l)) := by ring

/-- The 421 reference comparisons at `M₀ = 3^2285`. -/
theorem table : chk 420 (3^10*3^2285-1) (3^2285-1) (3^10) 1 = true := by decide +kernel

theorem pow_two_pow (j : ℕ) : ∃ q, 3^(2^j) = 1 + 2^(j+1)*q := by
  induction j with
  | zero => exact ⟨1, by norm_num⟩
  | succ j ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q+2^j*q^2, ?_⟩
    rw [pow_succ 2 j, pow_mul, hq]
    ring

theorem shift (j s : ℕ) : ∃ q, 3^(2^j*s) = 1 + 2^j*q := by
  obtain ⟨q,hq⟩ := pow_two_pow j
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p + 2*q + 2^(j+1)*p*q, ?_⟩
    rw [Nat.mul_succ, pow_add, hp, hq]
    ring

/-- Positive transport of the reference table to `M = M₀ + 2^420*d`. -/
theorem transport (d r : ℕ) (hr : r ≤ 420) :
    shortcutStep^[r] (3^2285+2^420*d-1) < shortcutStep^[r] (3^10*(3^2285+2^420*d)-1) := by
  obtain ⟨lt,sl⟩ := chk_spec 420 _ _ _ _ table r hr
  have p : (2:ℕ)^420 = 2^r*2^(420-r) := by rw [←pow_add, Nat.add_sub_cancel' hr]
  have pos : 1 ≤ 3^2285 := Nat.one_le_pow _ _ (by norm_num)
  have eL : 3^10*(3^2285+2^420*d)-1 = (3^10*3^2285-1) + 2^r*(2^(420-r)*(3^10*d)) := by
    rw [p]
    have : 3^10*(3^2285+2^r*2^(420-r)*d) = 3^10*3^2285 + 2^r*(2^(420-r)*(3^10*d)) := by ring
    rw [this]
    have : 1 ≤ 3^10*3^2285 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have eU : 3^2285+2^420*d-1 = (3^2285-1) + 2^r*(2^(420-r)*d) := by
    rw [p, Nat.mul_assoc]; omega
  rw [eL, eU, shortcutIterate_add_pow, shortcutIterate_add_pow]
  have key : shortcutSlope r (3^2285-1)*(2^(420-r)*d)
      ≤ shortcutSlope r (3^10*3^2285-1)*(2^(420-r)*(3^10*d)) := by
    have := Nat.mul_le_mul_right (2^(420-r)*d) sl
    calc _ = 1*shortcutSlope r (3^2285-1)*(2^(420-r)*d) := by ring
      _ ≤ 3^10*shortcutSlope r (3^10*3^2285-1)*(2^(420-r)*d) := this
      _ = _ := by ring
  omega

section
variable (A : ℕ)

/-- Exact states at clock 51. -/
theorem clock51 (hA : 51 ≤ A) :
    shortcutStep^[51] (2^A*3^260-908) = 3^36*(2^(A-51)*3^260)-1 ∧
    shortcutStep^[51] (9*(2^A*3^260-908)-1) = 3^26*(2^(A-51)*3^260)-1 := by
  obtain ⟨D, hDdef⟩ : ∃ D, D = 2^(A-51)*3^260 := ⟨_, rfl⟩
  rw [← hDdef]
  have hD : 2^A*3^260 = 2^51*D := by
    rw [hDdef, ←Nat.mul_assoc, ←pow_add, Nat.add_sub_cancel' hA]
  have Dpos : 1 ≤ D := by rw [hDdef]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have t : (2:ℕ)^51 = 2251799813685248 := by norm_num
  have key (c : ℕ) (hc : 1 ≤ c) : c-1+c*(D-1) = c*D-1 := by
    obtain ⟨e, he⟩ : ∃ e, D = e+1 := ⟨D-1, by omega⟩
    rw [he, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]; omega
  constructor
  · have e1 : 2^A*3^260-908 = 2251799813684340 + 2^51*(D-1) := by
      rw [hD, t]; omega
    rw [e1, shortcutIterate_add_pow,
      show shortcutStep^[51] 2251799813684340 = 3^36-1 by decide +kernel,
      show shortcutSlope 51 2251799813684340 = 3^36 by decide +kernel]
    exact key _ (Nat.one_le_pow _ _ (by norm_num))
  · have e1 : 9*(2^A*3^260-908)-1 = 20266198323159059 + 2^51*(9*(D-1)) := by
      rw [hD, t]; omega
    rw [e1, shortcutIterate_add_pow,
      show shortcutStep^[51] 20266198323159059 = 3^26-1 by decide +kernel,
      show shortcutSlope 51 20266198323159059 = 3^24 by decide +kernel,
      show 3^24*(9*(D-1)) = 3^26*(D-1) by ring]
    exact key _ (Nat.one_le_pow _ _ (by norm_num))

/-- The lower arm on the `-1` run between clocks 51 and `A`. -/
theorem lowRun (hA : 51 ≤ A) (k : ℕ) (hk : k ≤ A-51) :
    shortcutStep^[k+51] (2^A*3^260-908) = 3^k*(2^(A-51-k)*3^296)-1 := by
  rw [iterate_add_apply, (clock51 A hA).1]
  have e : 2^(A-51) = 2^k*2^(A-51-k) := by rw [←pow_add, Nat.add_sub_cancel' hk]
  have : 3^36*(2^(A-51)*3^260) = 2^k*(2^(A-51-k)*3^296) := by rw [e]; ring
  rw [this, run _ _ (by positivity)]

theorem atA (hA : 51 ≤ A) :
    shortcutStep^[A] (2^A*3^260-908) = 3^10*3^(A+235)-1 ∧
    shortcutStep^[A] (9*(2^A*3^260-908)-1) = 3^(A+235)-1 := by
  have e : ∀ x, shortcutStep^[A] x = shortcutStep^[A-51] (shortcutStep^[51] x) := fun x => by
    rw [←iterate_add_apply, Nat.sub_add_cancel hA]
  obtain ⟨l,u⟩ := clock51 A hA
  constructor
  · rw [e, l, show 3^36*(2^(A-51)*3^260) = 2^(A-51)*3^296 by ring, run _ _ (by positivity)]
    have : 3^(A-51)*3^296 = 3^10*3^(A+235) := by
      rw [←pow_add, ←pow_add, show A-51+296 = 10+(A+235) by omega]
    rw [this]
  · rw [e, u, show 3^26*(2^(A-51)*3^260) = 2^(A-51)*3^286 by ring, run _ _ (by positivity)]
    have : 3^(A-51)*3^286 = 3^(A+235) := by
      rw [←pow_add, show A-51+286 = A+235 by omega]
    rw [this]

theorem grow (hA : 2050 ≤ A) : 2^420*(2^A*3^260) < 3^10*3^(A+235) := by
  obtain ⟨m, rfl⟩ : ∃ m, A = 2050+m := ⟨A-2050, by omega⟩
  have c : (2:ℕ)^2470*3^260 < 3^2295 := by norm_num
  have g : (2:ℕ)^m ≤ 3^m := Nat.pow_le_pow_left (by norm_num) m
  have e1 : 2^420*(2^(2050+m)*3^260) = (2^2470*3^260)*2^m := by ring
  have e2 : 3^10*3^(2050+m+235) = 3^2295*3^m := by ring
  rw [e1, e2]
  calc (2^2470*3^260)*2^m ≤ (2^2470*3^260)*3^m := Nat.mul_le_mul_left _ g
    _ < 3^2295*3^m := Nat.mul_lt_mul_of_pos_right c (by positivity)

theorem lower (hA : 2050 ≤ A) (j : ℕ) (hj : j ≤ A+420) :
    2^A*3^260-908 ≤ 2^51*shortcutStep^[j] (2^A*3^260-908) := by
  rcases Nat.lt_or_ge j 51 with h|h
  · exact (minimum _ j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h.le))
  rcases Nat.lt_or_ge j A with h'|h'
  · obtain ⟨k, rfl⟩ : ∃ k, j = k+51 := ⟨j-51, by omega⟩
    have base := minimum (2^A*3^260-908) 51
    rw [(clock51 A (by omega)).1] at base
    rw [lowRun A (by omega) k (by omega)]
    refine base.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ?_ 1))
    have e : 2^(A-51) = 2^k*2^(A-51-k) := by rw [←pow_add, Nat.add_sub_cancel' (by omega)]
    calc 3^36*(2^(A-51)*3^260) = 2^k*(2^(A-51-k)*3^296) := by rw [e]; ring
      _ ≤ 3^k*(2^(A-51-k)*3^296) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) k)
  · obtain ⟨r, rfl⟩ : ∃ r, j = r+A := ⟨j-A, by omega⟩
    rw [iterate_add_apply, (atA A (by omega)).1]
    have m2 : 3^10*3^(A+235)-1 ≤ 2^420*shortcutStep^[r] (3^10*3^(A+235)-1) :=
      (minimum _ r).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have g := grow A hA
    have s1 : 2^420*(2^A*3^260-908) ≤ 2^420*(2^A*3^260) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have big : 2^420*(2^A*3^260-908) ≤ 3^10*3^(A+235)-1 := by omega
    have : 2^A*3^260-908 ≤ shortcutStep^[r] (3^10*3^(A+235)-1) :=
      Nat.le_of_mul_le_mul_left (big.trans m2) (by positivity)
    exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem separate (hA : 51 ≤ A) (hM : ∃ d, 3^(A+235) = 3^2285+2^420*d)
    (j : ℕ) (hj : j ≤ A+420) :
    shortcutStep^[j] (2^A*3^260-908) ≠ shortcutStep^[j] (9*(2^A*3^260-908)-1) := by
  obtain ⟨l,u⟩ := atA A hA
  rcases Nat.lt_or_ge A j with h|h
  · obtain ⟨r, rfl⟩ : ∃ r, j = r+A := ⟨j-A, by omega⟩
    rw [iterate_add_apply, iterate_add_apply, l, u]
    obtain ⟨d, hd⟩ := hM
    rw [hd]
    exact (transport d r (by omega)).ne'
  · intro eq
    have e : ∀ x, shortcutStep^[A] x = shortcutStep^[A-j] (shortcutStep^[j] x) := fun x => by
      rw [←iterate_add_apply, Nat.sub_add_cancel h]
    have hc := congrArg (shortcutStep^[A-j]) eq
    rw [←e, ←e, l, u, show (3:ℕ)^10 = 59049 by norm_num] at hc
    have : 1 ≤ 3^(A+235) := Nat.one_le_pow _ _ (by norm_num)
    omega

theorem phaseA (hA : 2050 ≤ A) (hM : ∃ d, 3^(A+235) = 3^2285+2^420*d) :
    (2^A*3^260-908)%576=244 ∧ (∃ k, 2^A*3^260-908=244+288*k ∧ ¬2^19 ∣ 56+72*k) ∧
    Accepted (2^A*3^260-908)=false ∧ passes (2^A*3^260-908)=false := by
  have low := lower A hA
  have sep := separate A (by omega) hM
  have X : 2^A*3^260 = 576*(2^(A-6)*3^258) := by
    rw [show A = 6+(A-6) by omega, pow_add, Nat.add_sub_cancel_left]; ring
  have Xbig : 2^53 ≤ 2^(A-6)*3^258 :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 53 ≤ A-6)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have t53 : (2:ℕ)^53 = 9007199254740992 := by norm_num
  rw [t53] at Xbig
  have hlog : max 768 (2^A*3^260-908).log2 ≤ A+420 := by
    refine max_le (by omega) ?_
    have c : (3:ℕ)^260 < 2^420 := by norm_num
    have := Nat.mul_lt_mul_of_pos_left c (Nat.two_pow_pos A)
    have lt : 2^A*3^260-908 < 2^(A+420) := by rw [pow_add]; omega
    exact ((Nat.log2_lt (by omega)).mpr lt).le
  obtain ⟨B, hB⟩ : ∃ B, 2^A*3^260-908 = B := ⟨_, rfl⟩
  rw [hB] at low sep hlog ⊢
  rw [X] at hB
  have mod : B%576=244 := by omega
  have t52 : (2:ℕ)^52 = 2^51*2 := by norm_num
  have Bbig : 2^51*2 < B := by norm_num; omega
  have row : B = 244+288*(B/288) := by omega
  refine ⟨mod, ⟨B/288, row, ?_⟩, ?_⟩
  · intro d
    have := (by decide : (16:ℕ) ∣ 2^19).trans d
    omega
  have lowB (j : ℕ) (hj : j ≤ max 768 B.log2) : B ≤ 2^51*shortcutStep^[j] B :=
    low j (hj.trans hlog)
  have acc : Accepted B = false := by
    apply reject
    intro j hj
    have lb := lowB j hj
    refine ⟨lb.trans (Nat.mul_le_mul_right _ (by decide +kernel : (2:ℕ)^51 ≤ budget)), ?_,
      sep j (hj.trans hlog)⟩
    by_contra! small
    have : 2^51*shortcutStep^[j] B ≤ 2^51*2 := Nat.mul_le_mul_left _ small
    omega
  refine ⟨acc, ?_⟩
  have bot : Bottom B := Or.inl (by omega)
  have cap:=cap_rank 1 B (by decide)
  rw [ThreeOriginalPrices.rank_bottom _ bot] at cap
  change W B≤2097152000*B at cap
  have armB : arm B B = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨j,hj,_,price⟩ := (arm_iff _ _).mp ok
    have lb := lowB j hj
    have big : 2^51*2097152000 < cost := by decide +kernel
    have h1 : cost*B ≤ 2^51*(cost*shortcutStep^[j] B) := by
      calc cost*B ≤ cost*(2^51*shortcutStep^[j] B) := Nat.mul_le_mul_left _ lb
        _ = _ := by ring
    have h2 : 2^51*(cost*shortcutStep^[j] B) ≤ 2^51*(2097152000*B) :=
      Nat.mul_le_mul_left _ (price.trans cap)
    have h3 : 2^51*(2097152000*B) < cost*B := by
      rw [←Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right big (by omega)
    exact absurd (h1.trans h2) (not_le.mpr h3)
  unfold passes
  rw [acc, armB]
  rfl

end

/-- **Main theorem.** For every `s`, `B = 2^(2050+2^420*s)*3^260 - 908` is an actual
low-224 height-three parent (`B % 576 = 244`, so `B = 244+288k` with `¬2^19 ∣ 56+72k`) that
fails the original bounded separate-wallet test at horizon `max 768 B.log2`:
`Accepted B = false` and `SeparateWalletCriterion.passes B = false`. -/
theorem phase (s : ℕ) :
    let B := 2^(2050+2^420*s)*3^260-908
    B%576=244 ∧ (∃ k, B=244+288*k ∧ ¬2^19 ∣ 56+72*k) ∧
    Accepted B=false ∧ passes B=false := by
  intro B
  obtain ⟨q,hq⟩ := shift 420 s
  exact phaseA _ (by omega) ⟨3^2285*q, by
    rw [show 2050+2^420*s+235 = 2285+2^420*s by ring, pow_add, hq]; ring⟩

#print axioms table
#print axioms phaseA
#print axioms phase
end CollatzConjecture.HelperPaidHeightThreePhase
