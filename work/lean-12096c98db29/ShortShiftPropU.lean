import Mathlib

/-!
# Short-shift Proposition U, and its corollary conditional on the merger input MI

Formalizes §1 of n-016d6fa415 ("Two branches B", @mali via Fable 5.2; definitions recalled in
n-ebe2f8efc0 by @tcejvan19, notation of n-a3364890cb by @anton). Lean part lean-12096c98db29.

* `T` is the shortcut map, `p q = 10021 + 13122 q`, `z q = 15032 + 19683 q`,
  `b = (2^e m - 1)/3`, `c = 4 b + 1`.
* `Arrives m w x t`: the orbit of `x` first arrives at `m` at clock `t` (earlier values `> m`)
  and its last odd state before clock `t` is `w` (read literally: some clock `i < t` has
  `T^i x = w` and every state strictly between `i` and `t` is even).
* `u m e j q`, `v m e j q`: the labels of n-016d6fa415, clock band `4.8 j < t ≤ 4.84 j`
  encoded as `24 j < 5 t` and `25 t ≤ 121 j`.
* `Qv j = #{q ≥ 0 : 4 p q + 1 < 2^j}`, `S m e j h = Σ_q u(q) v(q+h)`, `A m e j L`.
* `coef x r = (a_r, c_r)` with `2^r T^r x = 3^{a_r} x + c_r` (`affine`); `merged s x k` is the
  affine merger of Lemma 2; `piU s k` is the proportion of residues `x mod 2^s` whose pair
  `(x, x+k)` is not merged by clock `s`. By `merged_emod` (Lemma 2: merger depends only on
  `x mod 2^s`) this is the Haar measure `π_s(k)` of the note.

Main results:
* `support` (Lemma 1), `propU_all` / `propU` (Proposition U: `S_j(h) ≤ 2 Q_v π_{j-16}(19683 h)`
  for `j ≥ 20`; it holds for `h = 0` as well, where both sides vanish),
* `corollary_of_MI`: assuming `MergerInput` (MI, @kelvinleung n-07513ada43, not formalized here:
  `π_s(k) → 0` for each fixed `k ≠ 0`), for each fixed `L`, `2^j A_j(L) / Q_v → 0`.
-/

namespace ShortShiftPropU

open Filter Topology Classical

/-- The shortcut map `T`. -/
def T (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem T_even {x : ℤ} (h : x % 2 = 0) : T x = x / 2 := by
  unfold T; split_ifs <;> omega

theorem T_odd {x : ℤ} (h : x % 2 = 1) : T x = (3 * x + 1) / 2 := by
  unfold T; split_ifs <;> omega

def p (q : ℤ) : ℤ := 10021 + 13122 * q
def z (q : ℤ) : ℤ := 15032 + 19683 * q
def b (m : ℤ) (e : ℕ) : ℤ := (2 ^ e * m - 1) / 3
def c (m : ℤ) (e : ℕ) : ℤ := 4 * b m e + 1

theorem T_p (q : ℤ) : T (p q) = z q := by
  rw [T_odd (by unfold p; omega)]; unfold p z; omega

theorem T3_p (q : ℤ) : T^[3] (4 * p q + 1) = z q := by
  show T (T (T (4 * p q + 1))) = z q
  have h1 : T (4 * p q + 1) = 60128 + 78732 * q := by
    rw [T_odd (by unfold p; omega)]; unfold p; omega
  have h2 : T (60128 + 78732 * q) = 30064 + 39366 * q := by
    rw [T_even (by omega)]; omega
  have h3 : T (30064 + 39366 * q) = z q := by
    rw [T_even (by omega)]; unfold z; omega
  rw [h1, h2, h3]

/-! ## Affine coefficients and the merger of Lemma 2 -/

/-- `coef x r = (a_r, c_r)`: number of odd steps and additive constant, so that
`2^r T^r x = 3^{a_r} x + c_r`. -/
def coef (x : ℤ) : ℕ → ℕ × ℤ
  | 0 => (0, 0)
  | r + 1 => if T^[r] x % 2 = 0 then coef x r else ((coef x r).1 + 1, 3 * (coef x r).2 + 2 ^ r)

theorem coef_succ (x : ℤ) (r : ℕ) : coef x (r + 1) =
    if T^[r] x % 2 = 0 then coef x r else ((coef x r).1 + 1, 3 * (coef x r).2 + 2 ^ r) := rfl

theorem affine (x : ℤ) : ∀ r : ℕ, 2 ^ r * T^[r] x = 3 ^ (coef x r).1 * x + (coef x r).2
  | 0 => by simp [coef]
  | r + 1 => by
    have ih := affine x r
    rw [Function.iterate_succ_apply', coef_succ]
    by_cases h : T^[r] x % 2 = 0
    · rw [if_pos h]
      have h2 : 2 * T (T^[r] x) = T^[r] x := by rw [T_even h]; omega
      calc (2:ℤ) ^ (r + 1) * T (T^[r] x) = 2 ^ r * (2 * T (T^[r] x)) := by ring
        _ = _ := by rw [h2, ih]
    · rw [if_neg h]
      dsimp only
      have h1 : T^[r] x % 2 = 1 := by omega
      have h2 : 2 * T (T^[r] x) = 3 * T^[r] x + 1 := by rw [T_odd h1]; omega
      calc (2:ℤ) ^ (r + 1) * T (T^[r] x) = 2 ^ r * (2 * T (T^[r] x)) := by ring
        _ = 3 * (2 ^ r * T^[r] x) + 2 ^ r := by rw [h2]; ring
        _ = _ := by rw [ih]; ring

/-- Lemma 2 of n-016d6fa415: the pair `(x, x + k)` is affinely merged by clock `s`. -/
def merged (s : ℕ) (x k : ℤ) : Prop :=
  ∃ r ≤ s, (coef x r).1 = (coef (x + k) r).1 ∧
    (coef x r).2 = 3 ^ (coef x r).1 * k + (coef (x + k) r).2

theorem merged_iterate_eq {s : ℕ} {x k : ℤ} (h : merged s x k) :
    ∃ r ≤ s, T^[r] x = T^[r] (x + k) := by
  obtain ⟨r, hr, h1, h2⟩ := h
  refine ⟨r, hr, ?_⟩
  have e1 := affine x r
  have e2 := affine (x + k) r
  rw [← h1] at e2
  have : (2:ℤ) ^ r * T^[r] x = 2 ^ r * T^[r] (x + k) := by rw [e1, e2, h2]; ring
  exact mul_left_cancel₀ (pow_ne_zero r two_ne_zero) this

theorem step_even (y D : ℤ) (h : y % 2 = 0) : T (y + 2 * D) = T y + D := by
  rw [T_even h, T_even (by omega)]; omega

theorem step_odd (y D : ℤ) (h : y % 2 = 1) : T (y + 2 * D) = T y + 3 * D := by
  rw [T_odd h, T_odd (by omega)]; omega

theorem coef_periodic (x t : ℤ) (s : ℕ) : ∀ r ≤ s,
    coef (x + 2 ^ s * t) r = coef x r ∧
    T^[r] (x + 2 ^ s * t) = T^[r] x + 3 ^ (coef x r).1 * 2 ^ (s - r) * t
  | 0, _ => by simp [coef]
  | r + 1, hr => by
    obtain ⟨ih1, ih2⟩ := coef_periodic x t s r (by omega)
    obtain ⟨d, hd⟩ : ∃ d, s - r = d + 1 := ⟨s - r - 1, by omega⟩
    have hd' : s - (r + 1) = d := by omega
    have key : T^[r] (x + 2 ^ s * t) = T^[r] x + 2 * (3 ^ (coef x r).1 * 2 ^ d * t) := by
      rw [ih2, hd]; ring
    rw [coef_succ, coef_succ, Function.iterate_succ_apply', Function.iterate_succ_apply', key,
      ih1, hd']
    by_cases h : T^[r] x % 2 = 0
    · have h' : (T^[r] x + 2 * (3 ^ (coef x r).1 * 2 ^ d * t)) % 2 = 0 := by omega
      rw [if_pos h', if_pos h]
      exact ⟨rfl, step_even _ _ h⟩
    · have h1 : T^[r] x % 2 = 1 := by omega
      have h' : ¬ (T^[r] x + 2 * (3 ^ (coef x r).1 * 2 ^ d * t)) % 2 = 0 := by omega
      rw [if_neg h', if_neg h]
      refine ⟨rfl, ?_⟩
      dsimp only
      rw [step_odd _ _ h1]; ring

theorem merged_add (s : ℕ) (x k t : ℤ) : merged s (x + 2 ^ s * t) k ↔ merged s x k := by
  have hx : ∀ r ≤ s, coef (x + 2 ^ s * t) r = coef x r :=
    fun r hr => (coef_periodic x t s r hr).1
  have hxk : ∀ r ≤ s, coef (x + 2 ^ s * t + k) r = coef (x + k) r := by
    intro r hr
    rw [show x + 2 ^ s * t + k = (x + k) + 2 ^ s * t by ring]
    exact (coef_periodic (x + k) t s r hr).1
  unfold merged
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r, hr, by rwa [hx r hr, hxk r hr] at h1, by rwa [hx r hr, hxk r hr] at h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r, hr, by rwa [hx r hr, hxk r hr], by rwa [hx r hr, hxk r hr]⟩

/-- Lemma 2: merger by clock `s` depends only on `x mod 2^s`. -/
theorem merged_emod (s : ℕ) (x k : ℤ) : merged s (x % 2 ^ s) k ↔ merged s x k := by
  have := merged_add s (x % 2 ^ s) k (x / 2 ^ s)
  have hx : x % 2 ^ s + 2 ^ s * (x / 2 ^ s) = x := by
    first
      | exact Int.emod_add_ediv x _
      | exact Int.emod_add_mul_ediv x _
      | linarith [Int.ediv_add_emod x (2 ^ s)]
      | linarith [Int.mul_ediv_add_emod x (2 ^ s)]
  rw [hx] at this
  exact this.symm

/-- Residues `x ∈ [0, 2^s)` whose pair `(x, x + k)` is not merged by clock `s`. -/
noncomputable def badRes (s : ℕ) (k : ℤ) : Finset ℤ :=
  (Finset.Ico 0 (2 ^ s)).filter (fun x => ¬ merged s x k)

/-- `π_s(k)`: the Haar measure of the unmerged set (a union of classes mod `2^s`). -/
noncomputable def piU (s : ℕ) (k : ℤ) : ℝ := ((badRes s k).card : ℝ) / 2 ^ s

theorem piU_zero (s : ℕ) : piU s 0 = 0 := by
  have : badRes s 0 = ∅ := by
    unfold badRes
    rw [Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hx ⟨0, Nat.zero_le _, by simp [coef]⟩
  unfold piU; rw [this]; simp

/-! ## Arrivals and the labels `u`, `v` -/

/-- First arrival at `m` at clock `t` (earlier values `> m`), with last odd state `w`. -/
def Arrives (m w x : ℤ) (t : ℕ) : Prop :=
  T^[t] x = m ∧ (∀ i < t, m < T^[i] x) ∧
    ∃ i < t, T^[i] x = w ∧ ∀ i', i < i' → i' < t → T^[i'] x % 2 = 0

/-- `u_j(q) = 1`: `p(q) < 2^j`, first arrival at `m` at a clock in `(4.8 j, 4.84 j]`,
last odd state `b`. -/
def u (m : ℤ) (e j : ℕ) (q : ℤ) : Prop :=
  0 ≤ q ∧ p q < 2 ^ j ∧ ∃ t : ℕ, 24 * j < 5 * t ∧ 25 * t ≤ 121 * j ∧ Arrives m (b m e) (p q) t

/-- `v_j(q) = 1`: `4 p(q) + 1 < 2^j`, first arrival at `m` at a clock in `(4.8 j, 4.84 j]`,
last odd state `c = 4 b + 1`. -/
def v (m : ℤ) (e j : ℕ) (q : ℤ) : Prop :=
  0 ≤ q ∧ 4 * p q + 1 < 2 ^ j ∧
    ∃ t : ℕ, 24 * j < 5 * t ∧ 25 * t ≤ 121 * j ∧ Arrives m (c m e) (4 * p q + 1) t

/-- `Q_v = #{q ≥ 0 : 4 p(q) + 1 < 2^j}`. -/
def Qv (j : ℕ) : ℕ :=
  ((Finset.range (2 ^ j)).filter (fun n : ℕ => 4 * p (n : ℤ) + 1 < (2 : ℤ) ^ j)).card

/-- `S_j(h) = Σ_{q ≥ 0} u_j(q) v_j(q + h)` (`u_j(q) = 0` for `q ≥ 2^j`). -/
noncomputable def S (m : ℤ) (e j : ℕ) (h : ℤ) : ℕ :=
  ((Finset.Ico (0 : ℤ) (2 ^ j)).filter (fun q => u m e j q ∧ v m e j (q + h))).card

/-- `A_j(L) = Σ_{|h| ≤ L} S_j(h) / ((2L+1) 2^j)`. -/
noncomputable def A (m : ℤ) (e j L : ℕ) : ℝ :=
  (∑ h ∈ Finset.Icc (-(L : ℤ)) L, (S m e j h : ℝ)) / ((2 * (L : ℝ) + 1) * 2 ^ j)

theorem arrives_clock {m w x : ℤ} {t f : ℕ} (hf : 1 ≤ f) (hw : 3 * w + 1 = 2 ^ f * m)
    (h : Arrives m w x t) : f ≤ t ∧ T^[t - f] x = w := by
  obtain ⟨ht, hlt, i, hi, hxi, -⟩ := h
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hw2 : 3 * w + 1 = 2 * (2 ^ g * m) := by rw [hw, pow_succ]; ring
  have hm : m ≠ 0 := by rintro rfl; rw [mul_zero, mul_zero] at hw2; omega
  have chain : ∀ r, r ≤ g → T^[i + 1 + r] x = 2 ^ (g - r) * m := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [Nat.add_zero, Function.iterate_succ_apply', hxi, T_odd (by omega), hw2, Nat.sub_zero]
      omega
    | succ r ih =>
      intro hr
      rw [show i + 1 + (r + 1) = (i + 1 + r) + 1 by omega, Function.iterate_succ_apply',
        ih (by omega)]
      obtain ⟨d, hd⟩ : ∃ d, g - r = d + 1 := ⟨g - r - 1, by omega⟩
      rw [hd, show g - (r + 1) = d by omega, pow_succ, mul_comm (2 ^ d : ℤ) 2, mul_assoc,
        T_even (by omega)]
      omega
  have hm_arr : T^[i + (g + 1)] x = m := by
    have := chain g le_rfl
    rwa [show i + 1 + g = i + (g + 1) by omega, Nat.sub_self, pow_zero, one_mul] at this
  have hti : t = i + (g + 1) := by
    rcases lt_trichotomy t (i + (g + 1)) with h1 | h1 | h1
    · exfalso
      obtain ⟨r, hr⟩ : ∃ r, t = i + 1 + r := ⟨t - i - 1, by omega⟩
      have hc := chain r (by omega)
      rw [← hr, ht] at hc
      obtain ⟨d, hd⟩ : ∃ d, g - r = d + 1 := ⟨g - r - 1, by omega⟩
      rw [hd, pow_succ] at hc
      have hpos : (0:ℤ) < 2 ^ d := by positivity
      have h0 : m * (2 ^ d * 2 - 1) = 0 := by linear_combination -hc
      rcases mul_eq_zero.mp h0 with h0 | h0
      · exact hm h0
      · linarith
    · exact h1
    · exfalso
      have := hlt _ h1
      rw [hm_arr] at this
      exact lt_irrefl _ this
  refine ⟨by omega, ?_⟩
  rw [hti, Nat.add_sub_cancel]
  exact hxi

/-- Lemma 1 of n-016d6fa415 (support), in orbit form: with `z = T x` (`x = p q`) and
`z' = T^3 y` (`y = 4 p q' + 1`), the two orbits differ at every clock `s` with
`s + e + 1 ≤ t_u` and `s + e + 3 ≤ t_v`. -/
theorem support {m : ℤ} {e : ℕ} (hb : 3 ∣ 2 ^ e * m - 1) (he : 1 ≤ e) {x y : ℤ} {tu tv : ℕ}
    (hu : Arrives m (b m e) x tu) (hv : Arrives m (c m e) y tv) (s : ℕ)
    (hsu : s + e + 1 ≤ tu) (hsv : s + e + 3 ≤ tv) :
    T^[s] (T x) ≠ T^[s] (T^[3] y) := by
  intro hs
  have hb3 : 3 * b m e + 1 = 2 ^ e * m := by
    unfold b; generalize 2 ^ e * m = M at *; omega
  have hc3 : 3 * c m e + 1 = 2 ^ (e + 2) * m := by
    unfold c; rw [pow_add]; linear_combination 4 * hb3
  obtain ⟨-, hbx⟩ := arrives_clock he hb3 hu
  obtain ⟨-, hcy⟩ := arrives_clock (by omega : 1 ≤ e + 2) hc3 hv
  obtain ⟨hux, hult, -⟩ := hu
  obtain ⟨hvy, hvlt, -⟩ := hv
  have agree : ∀ d, T^[d + s + 1] x = T^[d + s + 3] y := by
    intro d
    have e1 : T^[d + s + 1] x = T^[d] (T^[s] (T x)) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply]
    have e2 : T^[d + s + 3] y = T^[d] (T^[s] (T^[3] y)) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    rw [e1, e2, hs]
  have hτ : tu + 2 = tv := by
    rcases lt_trichotomy (tu + 2) tv with h1 | h1 | h1
    · exfalso
      have h2 := agree (tu - 1 - s)
      rw [show tu - 1 - s + s + 1 = tu by omega, show tu - 1 - s + s + 3 = tu + 2 by omega,
        hux] at h2
      have h3 := hvlt (tu + 2) h1
      linarith
    · exact h1
    · exfalso
      have h2 := agree (tv - 3 - s)
      rw [show tv - 3 - s + s + 1 = tv - 2 by omega, show tv - 3 - s + s + 3 = tv by omega,
        hvy] at h2
      have h3 := hult (tv - 2) (by omega)
      linarith
  have key := agree (tu - 1 - e - s)
  rw [show tu - 1 - e - s + s + 1 = tu - e by omega,
    show tu - 1 - e - s + s + 3 = (tv - (e + 2)) + 1 + 1 by omega,
    hbx, Function.iterate_succ_apply', Function.iterate_succ_apply', hcy] at key
  have h1 : T (c m e) = 2 * (3 * b m e + 1) := by
    rw [T_odd (by unfold c; omega)]; unfold c; omega
  have h2 : T (2 * (3 * b m e + 1)) = 3 * b m e + 1 := by
    rw [T_even (by omega)]; omega
  rw [h1, h2] at key
  omega

/-- A contributing `q` gives a pair `(z q, z q + 19683 h)` not merged by clock `j - 16`. -/
theorem not_merged_of_uv {m : ℤ} {e j : ℕ} (hb : 3 ∣ 2 ^ e * m - 1) (he2 : 2 ≤ e)
    (he15 : e + 2 ≤ 15) (hj : 20 ≤ j) {q h : ℤ} (hu : u m e j q) (hv : v m e j (q + h)) :
    ¬ merged (j - 16) (z q) (19683 * h) := by
  intro hmg
  obtain ⟨r, hr, heq⟩ := merged_iterate_eq hmg
  obtain ⟨-, -, tu, htu1, -, hau⟩ := hu
  obtain ⟨-, -, tv, htv1, -, hav⟩ := hv
  have hzz : z q + 19683 * h = z (q + h) := by unfold z; ring
  rw [hzz, ← T_p q, ← T3_p (q + h)] at heq
  exact support hb (by omega) hau hav r (by omega) (by omega) heq

/-! ## Counting -/

theorem block_count (s : ℕ) (B : Finset ℤ) (a : ℤ) :
    ((Finset.Ico a (a + 2 ^ s)).filter (fun q => z q % 2 ^ s ∈ B)).card ≤ B.card := by
  apply Finset.card_le_card_of_injOn (fun q => z q % 2 ^ s)
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter] at hq
    exact hq.2
  · intro q1 hq1 q2 hq2 hq
    simp only at hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hq1 hq2
    have hd : (2:ℤ) ^ s ∣ z q1 - z q2 :=
      Int.ModEq.dvd (show Int.ModEq (2 ^ s) (z q2) (z q1) from hq.symm)
    have hd' : (2:ℤ) ^ s ∣ (q1 - q2) * 19683 := by
      have : z q1 - z q2 = (q1 - q2) * 19683 := by unfold z; ring
      rwa [this] at hd
    have hcop : IsCoprime ((2:ℤ) ^ s) 19683 := by
      apply IsCoprime.pow_left
      exact ⟨-9841, 1, by norm_num⟩
    have hd2 : (2:ℤ) ^ s ∣ q1 - q2 := by
      first
        | exact hcop.dvd_of_dvd_mul_right hd'
        | exact hcop.dvd_of_dvd_mul_left hd'
        | exact hcop.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd')
        | exact hcop.dvd_of_dvd_mul_right (by rwa [mul_comm] at hd')
    obtain ⟨w, hw⟩ := hd2
    have hpos : (0:ℤ) < 2 ^ s := by positivity
    have h1 : q1 - q2 < 2 ^ s := by linarith [hq1.1.1, hq1.1.2, hq2.1.1, hq2.1.2]
    have h2 : -(2 ^ s) < q1 - q2 := by linarith [hq1.1.1, hq1.1.2, hq2.1.1, hq2.1.2]
    rw [hw] at h1 h2
    have hw0 : w = 0 := by
      rcases lt_trichotomy w 0 with h0 | h0 | h0
      · have : (2:ℤ) ^ s * w ≤ 2 ^ s * (-1) := mul_le_mul_of_nonneg_left (by omega) hpos.le
        linarith
      · exact h0
      · have : (2:ℤ) ^ s * 1 ≤ 2 ^ s * w := mul_le_mul_of_nonneg_left (by omega) hpos.le
        linarith
    rw [hw0, mul_zero] at hw
    linarith

theorem blocks_count (s : ℕ) (B : Finset ℤ) (a : ℤ) : ∀ K : ℕ,
    ((Finset.Ico a (a + 2 ^ s * (K : ℤ))).filter (fun q => z q % 2 ^ s ∈ B)).card ≤ K * B.card
  | 0 => by simp
  | K + 1 => by
    have ih := blocks_count s B a K
    have hsplit : Finset.Ico a (a + 2 ^ s * ((K + 1 : ℕ) : ℤ)) =
        Finset.Ico a (a + 2 ^ s * (K : ℤ)) ∪
          Finset.Ico (a + 2 ^ s * (K : ℤ)) (a + 2 ^ s * (K : ℤ) + 2 ^ s) := by
      rw [Finset.Ico_union_Ico_eq_Ico]
      · congr 1; push_cast; ring
      · have : (0:ℤ) ≤ 2 ^ s * (K : ℤ) := by positivity
        linarith
      · have : (0:ℤ) ≤ 2 ^ s := by positivity
        linarith
    rw [hsplit, Finset.filter_union]
    calc _ ≤ _ := Finset.card_union_le _ _
      _ ≤ K * B.card + B.card := add_le_add ih (block_count s B _)
      _ = (K + 1) * B.card := by ring

theorem lt_Qv {j : ℕ} {q : ℤ} (h0 : 0 ≤ q) (h : 4 * p q + 1 < 2 ^ j) : q < Qv j := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hsub : Finset.range (n + 1) ⊆
      (Finset.range (2 ^ j)).filter (fun i : ℕ => 4 * p (i : ℤ) + 1 < (2 : ℤ) ^ j) := by
    intro i hi
    simp only [Finset.mem_range, Finset.mem_filter] at hi ⊢
    unfold p at h ⊢
    constructor
    · have : (i : ℤ) < (2 : ℤ) ^ j := by omega
      exact_mod_cast this
    · omega
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_range] at h3
  have h4 : n < Qv j := by unfold Qv; omega
  exact_mod_cast h4

theorem pow_le_Qv {j : ℕ} (hj : 16 ≤ j) : 2 ^ (j - 16) ≤ Qv j := by
  have hj' : (2:ℕ) ^ j = 2 ^ (j - 16) * 65536 := by
    rw [show (65536:ℕ) = 2 ^ 16 by norm_num, ← pow_add, Nat.sub_add_cancel hj]
  have hz : (2:ℤ) ^ j = 2 ^ (j - 16) * 65536 := by exact_mod_cast hj'
  have hsub : Finset.range (2 ^ (j - 16)) ⊆
      (Finset.range (2 ^ j)).filter (fun i : ℕ => 4 * p (i : ℤ) + 1 < (2 : ℤ) ^ j) := by
    intro i hi
    simp only [Finset.mem_range, Finset.mem_filter] at hi ⊢
    constructor
    · rw [hj']; omega
    · have hi' : (i : ℤ) < 2 ^ (j - 16) := by exact_mod_cast hi
      unfold p; rw [hz]; omega
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_range] at h3
  exact h3

/-! ## Proposition U -/

/-- Proposition U of n-016d6fa415, for every shift `h` (for `h = 0` both sides are `0`). -/
theorem propU_all (m : ℤ) (e j : ℕ) (h : ℤ) (hb : 3 ∣ 2 ^ e * m - 1) (he2 : 2 ≤ e)
    (he15 : e + 2 ≤ 15) (hj : 20 ≤ j) :
    (S m e j h : ℝ) ≤ 2 * (Qv j : ℝ) * piU (j - 16) (19683 * h) := by
  have hN : 2 ^ (j - 16) ≤ Qv j := pow_le_Qv (by omega)
  have hdm := Nat.div_add_mod (Qv j) (2 ^ (j - 16))
  have hml := Nat.mod_lt (Qv j) (show 0 < 2 ^ (j - 16) by positivity)
  obtain ⟨K, hK⟩ : ∃ K, K = Qv j / 2 ^ (j - 16) + 1 := ⟨_, rfl⟩
  have hKN : Qv j < 2 ^ (j - 16) * K := by rw [hK]; nlinarith
  have hKN2 : K * 2 ^ (j - 16) ≤ 2 * Qv j := by
    rw [hK, add_mul, one_mul]
    linarith [Nat.div_mul_le_self (Qv j) (2 ^ (j - 16)), hN]
  have hsub : (Finset.Ico (0:ℤ) (2 ^ j)).filter (fun q => u m e j q ∧ v m e j (q + h)) ⊆
      (Finset.Ico (-h) (-h + 2 ^ (j - 16) * (K : ℤ))).filter
        (fun q => z q % 2 ^ (j - 16) ∈ badRes (j - 16) (19683 * h)) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hq ⊢
    obtain ⟨-, hu, hv⟩ := hq
    have hlt := lt_Qv hv.1 hv.2.1
    have hKN' : (Qv j : ℤ) < 2 ^ (j - 16) * (K : ℤ) := by exact_mod_cast hKN
    refine ⟨⟨by linarith [hv.1], by linarith⟩, ?_⟩
    unfold badRes
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩, ?_⟩
    rw [merged_emod]
    exact not_merged_of_uv hb he2 he15 hj hu hv
  have hcount : S m e j h ≤ K * (badRes (j - 16) (19683 * h)).card := by
    unfold S
    exact (Finset.card_le_card hsub).trans (blocks_count (j - 16) _ (-h) K)
  have h1 : S m e j h * 2 ^ (j - 16) ≤ 2 * Qv j * (badRes (j - 16) (19683 * h)).card := by
    calc S m e j h * 2 ^ (j - 16)
        ≤ K * (badRes (j - 16) (19683 * h)).card * 2 ^ (j - 16) := by gcongr
      _ = (K * 2 ^ (j - 16)) * (badRes (j - 16) (19683 * h)).card := by ring
      _ ≤ (2 * Qv j) * (badRes (j - 16) (19683 * h)).card := by gcongr
  have hreal : (S m e j h : ℝ) * 2 ^ (j - 16) ≤
      2 * (Qv j : ℝ) * ((badRes (j - 16) (19683 * h)).card : ℝ) := by
    exact_mod_cast h1
  unfold piU
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  exact hreal

/-- Proposition U exactly as stated in n-016d6fa415: for `j ≥ 20` and `h ≠ 0`,
`S_j(h) ≤ 2 Q_v π_{j-16}(19683 h)`. -/
theorem propU (m : ℤ) (e j : ℕ) (h : ℤ) (hb : 3 ∣ 2 ^ e * m - 1) (he2 : 2 ≤ e)
    (he15 : e + 2 ≤ 15) (hj : 20 ≤ j) (_hh : h ≠ 0) :
    (S m e j h : ℝ) ≤ 2 * (Qv j : ℝ) * piU (j - 16) (19683 * h) :=
  propU_all m e j h hb he2 he15 hj

/-! ## The corollary, conditional on the merger input MI -/

/-- Merger input MI (@kelvinleung, n-07513ada43; not formalized here): for every integer
`k ≠ 0`, `π_s(k) → 0` as `s → ∞`. -/
def MergerInput : Prop := ∀ k : ℤ, k ≠ 0 → Tendsto (fun s : ℕ => piU s k) atTop (𝓝 0)

/-- Corollary of n-016d6fa415, conditional on MI: for each fixed `L`,
`2^j A_j(L) / Q_v → 0` as `j → ∞`. -/
theorem corollary_of_MI (m : ℤ) (e : ℕ) (hb : 3 ∣ 2 ^ e * m - 1) (he2 : 2 ≤ e)
    (he15 : e + 2 ≤ 15) (MI : MergerInput) (L : ℕ) :
    Tendsto (fun j : ℕ => (2 : ℝ) ^ j * A m e j L / (Qv j : ℝ)) atTop (𝓝 0) := by
  have hterm : ∀ h : ℤ, Tendsto (fun j : ℕ => 2 * piU (j - 16) (19683 * h) / (2 * (L : ℝ) + 1))
      atTop (𝓝 0) := by
    intro h
    have hpi : Tendsto (fun j : ℕ => piU (j - 16) (19683 * h)) atTop (𝓝 0) := by
      by_cases hh : h = 0
      · subst hh
        simp only [mul_zero, piU_zero]
        exact tendsto_const_nhds
      · exact (MI _ (mul_ne_zero (by norm_num) hh)).comp (tendsto_sub_atTop_nat 16)
    have := (hpi.const_mul 2).div_const (2 * (L : ℝ) + 1)
    rw [mul_zero, zero_div] at this
    exact this
  have hgt : Tendsto (fun j : ℕ => ∑ h ∈ Finset.Icc (-(L : ℤ)) L,
      2 * piU (j - 16) (19683 * h) / (2 * (L : ℝ) + 1)) atTop (𝓝 0) := by
    first
      | (have := tendsto_finset_sum (Finset.Icc (-(L : ℤ)) L) (fun h _ => hterm h)
         rw [Finset.sum_const_zero] at this
         exact this)
      | (have := Finset.sum_induction (s := Finset.Icc (-(L : ℤ)) L)
          (fun h : ℤ => fun j : ℕ => 2 * piU (j - 16) (19683 * h) / (2 * (L : ℝ) + 1))
          (fun F : ℕ → ℝ => Tendsto F atTop (𝓝 0))
          (fun F G hF hG => by rw [← add_zero (0:ℝ)]; exact hF.add hG)
          (by exact tendsto_const_nhds) (fun h _ => hterm h)
         convert this using 1
         funext j
         rw [Finset.sum_apply])
  have hev : ∀ᶠ j in atTop, 0 ≤ (2 : ℝ) ^ j * A m e j L / (Qv j : ℝ) ∧
      (2 : ℝ) ^ j * A m e j L / (Qv j : ℝ) ≤ ∑ h ∈ Finset.Icc (-(L : ℤ)) L,
        2 * piU (j - 16) (19683 * h) / (2 * (L : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 20] with j hj
    have hQ : (0:ℝ) < Qv j := by
      have h1 := pow_le_Qv (j := j) (by omega)
      have h2 : 0 < Qv j := lt_of_lt_of_le (by positivity) h1
      exact_mod_cast h2
    have hL : (0:ℝ) < 2 * (L : ℝ) + 1 := by positivity
    have h2j : (0:ℝ) < 2 ^ j := by positivity
    have hrw : (2 : ℝ) ^ j * A m e j L / (Qv j : ℝ) =
        (∑ h ∈ Finset.Icc (-(L : ℤ)) L, (S m e j h : ℝ)) / ((2 * (L : ℝ) + 1) * Qv j) := by
      unfold A
      field_simp
    rw [hrw]
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    · rw [div_le_iff₀ (by positivity)]
      have hsum : (∑ h ∈ Finset.Icc (-(L : ℤ)) L,
          2 * piU (j - 16) (19683 * h) / (2 * (L : ℝ) + 1)) * ((2 * (L : ℝ) + 1) * Qv j) =
          ∑ h ∈ Finset.Icc (-(L : ℤ)) L, 2 * (Qv j : ℝ) * piU (j - 16) (19683 * h) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro h _
        field_simp
      rw [hsum]
      apply Finset.sum_le_sum
      intro h _
      exact propU_all m e j h hb he2 he15 hj
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgt
    (hev.mono fun j hj => hj.1) (hev.mono fun j hj => hj.2)

end ShortShiftPropU
