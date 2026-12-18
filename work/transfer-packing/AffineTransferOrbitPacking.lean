import Collatz.Ledger.GapTwoRationalRestart

/-!
# Affine transfer identity and orbit packing (label-free)

Two small lemmas from the review n-5244f8ebfc of matthewhart's n-66b66b0cfd (Part IV, "A reduction to a
controlled division", and Part V, (I1)).

1. **Transfer identity.** `Tz := shortcutRationalNumeratorStep 1` is the shortcut map on `ℤ`
   (`x ↦ x/2` for even `x`, `x ↦ (3x+1)/2` for odd `x`). For `a ≠ 0` with `a ∣ 2^k - 1`, put
   `n' = 2^k n + (2^k-1) b / a` and `e = (2^k-1)(bc-ad)/a`. Then `a n' + b = 2^k (a n + b)`,
   `c n' + d = 2^k (c n + d) + e`, and `Tz^[k] (c n' + d) = 3^j (c n + d) + Tz^[k] e` with
   `j = shortcutRationalOddCount 1 k e`. If `2^k ∤ e` then `j ≥ 1` and `3 ∤ Tz^[k] e`.
   The affine step itself is the landed `shortcutRationalNumeratorIterate_add_pow` at `D = 1`.
2. **Orbit packing.** For ANY map `T : α → α`, finite `E` and `L`, the points of `E` lying on
   `U = ⋃_{t ≥ L} T^t(E)` number at most `(L+1) · |T^L(E)|`. The draft's hypothesis "at most two
   preimages per point" is not needed; `orbit_packing_of_two_preimages` restates the draft form.
-/

namespace CollatzConjecture.AffineTransferOrbitPacking

open Function

local notation "Tz" => shortcutRationalNumeratorStep 1

theorem tz_eq (x : ℤ) : Tz x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := rfl

theorem oddCount_zero (x : ℤ) : shortcutRationalOddCount 1 0 x = 0 := rfl

theorem oddCount_succ (n : ℕ) (x : ℤ) :
    shortcutRationalOddCount 1 (n + 1) x =
      (if x % 2 = 0 then 0 else 1) + shortcutRationalOddCount 1 n (Tz x) := rfl

/-! ## 1. Transfer identity -/

/-- The two slope identities after the substitution `n ↦ n'`. -/
theorem slope_identities {a b c d n n' e : ℤ} {k : ℕ} (ha0 : a ≠ 0) (ha : a ∣ 2 ^ k - 1)
    (hn' : n' = 2 ^ k * n + (2 ^ k - 1) * b / a)
    (he : e = (2 ^ k - 1) * (b * c - a * d) / a) :
    a * n' + b = 2 ^ k * (a * n + b) ∧ c * n' + d = 2 ^ k * (c * n + d) + e := by
  obtain ⟨m, hm⟩ := ha
  have q1 : (2 ^ k - 1) * b / a = m * b := by
    rw [hm, mul_assoc, Int.mul_ediv_cancel_left _ ha0]
  have q2 : (2 ^ k - 1) * (b * c - a * d) / a = m * (b * c - a * d) := by
    rw [hm, mul_assoc, Int.mul_ediv_cancel_left _ ha0]
  rw [q1] at hn'
  rw [q2] at he
  subst hn' he
  constructor
  · linear_combination (-b) * hm
  · linear_combination (-d) * hm

/-- The affine law of the `ℤ` shortcut map along `k` steps (the landed
`shortcutRationalNumeratorIterate_add_pow` at `D = 1`). -/
theorem iterate_pow_mul_add (k : ℕ) (W e : ℤ) :
    Tz^[k] (2 ^ k * W + e) = 3 ^ shortcutRationalOddCount 1 k e * W + Tz^[k] e := by
  rw [add_comm (2 ^ k * W) e, shortcutRationalNumeratorIterate_add_pow, add_comm]

/-- Transfer identity: `Tz^[k] (Q n') = 3^j · Q n + u`, `j = oddCount k e`, `u = Tz^[k] e`. -/
theorem transfer {a b c d n n' e : ℤ} {k : ℕ} (ha0 : a ≠ 0) (ha : a ∣ 2 ^ k - 1)
    (hn' : n' = 2 ^ k * n + (2 ^ k - 1) * b / a)
    (he : e = (2 ^ k - 1) * (b * c - a * d) / a) :
    a * n' + b = 2 ^ k * (a * n + b) ∧
      Tz^[k] (c * n' + d) = 3 ^ shortcutRationalOddCount 1 k e * (c * n + d) + Tz^[k] e := by
  obtain ⟨h1, h2⟩ := slope_identities ha0 ha hn' he
  exact ⟨h1, by rw [h2, iterate_pow_mul_add]⟩

theorem eq_pow_mul_of_oddCount_eq_zero :
    ∀ (n : ℕ) (x : ℤ), shortcutRationalOddCount 1 n x = 0 → x = 2 ^ n * Tz^[n] x
  | 0, x, _ => by simp
  | n + 1, x, h => by
    rw [oddCount_succ] at h
    have hx : x % 2 = 0 := by
      by_contra hne
      rw [if_neg hne] at h
      omega
    rw [if_pos hx, zero_add] at h
    have ih := eq_pow_mul_of_oddCount_eq_zero n (Tz x) h
    rw [iterate_succ_apply, pow_succ]
    have hT : Tz x = x / 2 := by rw [tz_eq, if_pos hx]
    rw [hT] at ih
    have h2 : x = 2 * (x / 2) := by omega
    calc x = 2 * (x / 2) := h2
      _ = 2 * (2 ^ n * Tz^[n] (x / 2)) := by rw [← ih]
      _ = 2 ^ n * 2 * Tz^[n] (Tz x) := by rw [hT]; ring

theorem not_three_dvd_step {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) : ¬ (3 : ℤ) ∣ Tz y := by
  rw [Int.dvd_iff_emod_eq_zero] at hy ⊢
  rw [tz_eq]
  split_ifs <;> omega

theorem not_three_dvd_iterate (n : ℕ) {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) : ¬ (3 : ℤ) ∣ Tz^[n] y := by
  induction n generalizing y with
  | zero => simpa using hy
  | succ n ih => rw [iterate_succ_apply]; exact ih (not_three_dvd_step hy)

theorem not_three_dvd_step_of_odd {x : ℤ} (hx : ¬ x % 2 = 0) : ¬ (3 : ℤ) ∣ Tz x := by
  rw [Int.dvd_iff_emod_eq_zero, tz_eq, if_neg hx]
  omega

theorem not_three_dvd_of_oddCount_pos :
    ∀ (n : ℕ) (x : ℤ), 1 ≤ shortcutRationalOddCount 1 n x → ¬ (3 : ℤ) ∣ Tz^[n] x
  | 0, x, h => by rw [oddCount_zero] at h; omega
  | n + 1, x, h => by
    rw [iterate_succ_apply]
    by_cases hx : x % 2 = 0
    · rw [oddCount_succ, if_pos hx, zero_add] at h
      exact not_three_dvd_of_oddCount_pos n (Tz x) h
    · exact not_three_dvd_iterate n (not_three_dvd_step_of_odd hx)

/-- If `2^k ∤ e`, the first `k` steps of `e` contain an odd step, and `3 ∤ Tz^[k] e`. -/
theorem oddCount_pos_and_not_three_dvd {k : ℕ} {e : ℤ} (h : ¬ (2 : ℤ) ^ k ∣ e) :
    1 ≤ shortcutRationalOddCount 1 k e ∧ ¬ (3 : ℤ) ∣ Tz^[k] e := by
  have hpos : 1 ≤ shortcutRationalOddCount 1 k e := by
    by_contra hlt
    have h0 : shortcutRationalOddCount 1 k e = 0 := by omega
    exact h ⟨_, eq_pow_mul_of_oddCount_eq_zero k e h0⟩
  exact ⟨hpos, not_three_dvd_of_oddCount_pos k e hpos⟩

/-! ## 2. Orbit packing -/

/-- Combinatorial core: two minimal-index points on the same ray with the same first return time
to `S` coincide. -/
theorem ray_inj_aux {α : Type*} (T : α → α) (S : Set α) {s x1 x2 : α} {r1 r2 i : ℕ}
    (hx1 : T^[r1] s = x1) (hx2 : T^[r2] s = x2)
    (hlt : r1 < r2) (hS1 : T^[i] x1 ∈ S) (hS2 : T^[i] x2 ∈ S)
    (hmin2 : ∀ r' < r2, ∀ s' ∈ S, T^[r'] s' ≠ x2)
    (hleast2 : ∀ j < i, T^[j] x2 ∉ S) : False := by
  subst hx1 hx2
  rw [← iterate_add_apply] at hS1
  by_cases hz : i + r1 = 0
  · have hi : i = 0 := by omega
    subst hi
    have hS2' : T^[r2] s ∈ S := by simpa using hS2
    exact hmin2 0 (by omega) (T^[r2] s) hS2' rfl
  by_cases hge : i + r1 ≤ r2
  · apply hmin2 (r2 - (i + r1)) (by omega) _ hS1
    rw [← iterate_add_apply, Nat.sub_add_cancel hge]
  · apply hleast2 (i + r1 - r2) (by omega)
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hS1

open Classical in
/-- Orbit packing: for any map `T`, finite `E` and `L`, with `U = ⋃_{t ≥ L} T^t(E)`,
`|U ∩ E| ≤ (L+1) · |T^L(E)|`. -/
theorem orbit_packing {α : Type*} (T : α → α) (E : Finset α) (L : ℕ) :
    (E.filter (fun x => ∃ t, L ≤ t ∧ ∃ e ∈ E, T^[t] e = x)).card ≤
      (L + 1) * (E.image (T^[L])).card := by
  set S := E.image (T^[L]) with hSdef
  set A := E.filter (fun x => ∃ t, L ≤ t ∧ ∃ e ∈ E, T^[t] e = x) with hAdef
  have hray : ∀ x ∈ A, ∃ r, ∃ s ∈ S, T^[r] s = x := by
    intro x hx
    obtain ⟨-, t, hLt, e, he, hte⟩ := Finset.mem_filter.1 hx
    refine ⟨t - L, T^[L] e, Finset.mem_image_of_mem _ he, ?_⟩
    rw [← iterate_add_apply, Nat.sub_add_cancel hLt, hte]
  have hret : ∀ x ∈ A, ∃ i, T^[i] x ∈ S := fun x hx =>
    ⟨L, Finset.mem_image_of_mem _ (Finset.mem_filter.1 hx).1⟩
  let rr : α → ℕ := fun x => if h : ∃ r, ∃ s ∈ S, T^[r] s = x then Nat.find h else 0
  let ii : α → ℕ := fun x => if h : ∃ i, T^[i] x ∈ S then Nat.find h else 0
  let ss : α → α := fun x => if h : ∃ s ∈ S, T^[rr x] s = x then h.choose else x
  have hrr : ∀ x ∈ A, (∃ s ∈ S, T^[rr x] s = x) ∧ ∀ r' < rr x, ∀ s' ∈ S, T^[r'] s' ≠ x := by
    intro x hx
    have h := hray x hx
    have e1 : rr x = Nat.find h := dif_pos h
    rw [e1]
    exact ⟨Nat.find_spec h, fun r' hr' s' hs' hx' => Nat.find_min h hr' ⟨s', hs', hx'⟩⟩
  have hss : ∀ x ∈ A, ss x ∈ S ∧ T^[rr x] (ss x) = x := by
    intro x hx
    have h := (hrr x hx).1
    have e1 : ss x = h.choose := dif_pos h
    rw [e1]
    exact h.choose_spec
  have hii : ∀ x ∈ A, ii x ≤ L ∧ T^[ii x] x ∈ S ∧ ∀ j < ii x, T^[j] x ∉ S := by
    intro x hx
    have h := hret x hx
    have e1 : ii x = Nat.find h := dif_pos h
    rw [e1]
    exact ⟨Nat.find_min' h (Finset.mem_image_of_mem _ (Finset.mem_filter.1 hx).1),
      Nat.find_spec h, fun j hj => Nat.find_min h hj⟩
  have hmaps : ∀ x ∈ A, (ss x, ii x) ∈ S ×ˢ Finset.range (L + 1) := by
    intro x hx
    exact Finset.mem_product.2 ⟨(hss x hx).1, Finset.mem_range.2 (by have := (hii x hx).1; omega)⟩
  have hinj : Set.InjOn (fun x => (ss x, ii x)) (A : Set α) := by
    intro x1 hx1 x2 hx2 heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hs, hi⟩ := heq
    have hx1' : x1 ∈ A := hx1
    have hx2' : x2 ∈ A := hx2
    obtain ⟨-, e1⟩ := hss x1 hx1'
    obtain ⟨-, e2⟩ := hss x2 hx2'
    obtain ⟨-, h1, hl1⟩ := hii x1 hx1'
    obtain ⟨-, h2, hl2⟩ := hii x2 hx2'
    have hm1 := (hrr x1 hx1').2
    have hm2 := (hrr x2 hx2').2
    have e2' : T^[rr x2] (ss x1) = x2 := by rw [hs]; exact e2
    have h2' : T^[ii x1] x2 ∈ S := by rw [hi]; exact h2
    have hl2' : ∀ j < ii x1, T^[j] x2 ∉ S := by rw [hi]; exact hl2
    rcases lt_trichotomy (rr x1) (rr x2) with hlt | heq | hgt
    · exact (ray_inj_aux T (S : Set α) e1 e2' hlt h1 h2' hm2 hl2').elim
    · rw [← e1, ← e2', heq]
    · exact (ray_inj_aux T (S : Set α) e2' e1 hgt h2' h1 hm1 hl1).elim
  calc A.card ≤ (S ×ˢ Finset.range (L + 1)).card :=
        Finset.card_le_card_of_injOn _ (fun x hx => hmaps x hx) hinj
    _ = (L + 1) * S.card := by rw [Finset.card_product, Finset.card_range, mul_comm]

open Classical in
/-- The draft's form (maps on `ℕ` with at most two preimages per point); the hypothesis is unused. -/
theorem orbit_packing_of_two_preimages (T : ℕ → ℕ)
    (_htwo : ∀ (y : ℕ) (s : Finset ℕ), (∀ x ∈ s, T x = y) → s.card ≤ 2)
    (E : Finset ℕ) (L : ℕ) :
    (E.filter (fun x => ∃ t, L ≤ t ∧ ∃ e ∈ E, T^[t] e = x)).card ≤
      (L + 1) * (E.image (T^[L])).card := by
  convert orbit_packing T E L

end CollatzConjecture.AffineTransferOrbitPacking
