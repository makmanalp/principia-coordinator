import Collatz.Community.Ledger.FullHorizonBallotBounds

/-! # Live sources in a residue class: a lower count by parity words

Let `q = 2 ^ h * v` with `v` odd and let `N` be a residue whose first `h` parity steps never
contract (`2 ^ i ≤ shortcutSlope i N` for `i ≤ h`).  For every parity word `y` of length `L`
which never contracts and ends with a reserve of `C` halvings, the Chinese remainder theorem
gives exactly one `t` in `[2 ^ L, 2 * 2 ^ L)` such that `n = N + q * t` follows `y` after its
forced prefix; such an `n` is a live source (`FullHorizonOccupancy.Live`).  Different words give
different `n`.  Hence the class `N mod q` contains at least `tot (gateR L C) L` live sources in
the window `[N + q * 2 ^ L, N + q * 2 * 2 ^ L)` (`class_shell_lower`), and by the word
inequalities of `FullHorizonBallotBounds` at least a quarter of the barrier count of a shell
`r + 1` levels lower (`class_window_lower`).

`live_below_pow_le` is the matching upper count of all live sources below a power of two.
This is the orbit half of the argument of Principia note n-9044d722f8.  Nothing here concerns
the conjecture itself. -/

namespace CollatzConjecture.FullHorizonShare

open Finset
open CollatzConjecture.FullHorizonOccupancy

/-- A linear congruence with odd coefficient has a solution below `2 ^ k`. -/
theorem dvd_solve (a b k : ℕ) (ha : Odd a) : ∃ r < 2 ^ k, 2 ^ k ∣ b + a * r := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr, u, hu⟩ := ih
    rcases Nat.even_or_odd u with he | ho
    · obtain ⟨j, hj⟩ := he
      refine ⟨r, by rw [pow_succ]; omega, j, ?_⟩
      rw [hu, hj, pow_succ]
      ring
    · obtain ⟨j, hj⟩ := ho.add_odd ha
      refine ⟨r + 2 ^ k, by rw [pow_succ]; omega, j, ?_⟩
      calc
        b + a * (r + 2 ^ k) = (b + a * r) + 2 ^ k * a := by ring
        _ = 2 ^ k * (u + a) := by rw [hu]; ring
        _ = 2 ^ (k + 1) * j := by rw [hj, pow_succ]; ring

/-- A word passing a gate passes it at every nonempty prefix. -/
theorem pass_at (g : ℕ → ℕ → Bool) {m n : ℕ} (hp : prefixPass g m n = true)
    {i : ℕ} (hi : 0 < i) (hm : i ≤ m) : g i (shortcutOddCount i n) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [prefixPass, Bool.and_eq_true] at hp
    by_cases last : i = m + 1
    · exact last ▸ hp.2
    · exact ih hp.1 (by omega)

theorem gateR_spec {L C i k : ℕ} (h : gateR L C i k = true) :
    2 ^ i ≤ 3 ^ k ∧ (i = L → 2 ^ (L + C) ≤ 3 ^ k) := by
  unfold gateR at h
  exact of_decide_eq_true h

/-- The Chinese remainder step: a member of the class whose orbit after the forced prefix of
length `h` starts with the parity word of `y`. -/
theorem lift_exists (N h v L y : ℕ) (hv : Odd v) :
    ∃ t, 2 ^ L ≤ t ∧ t < 2 * 2 ^ L ∧
      Nat.ModEq (2 ^ L) (shortcutStep^[h] (N + 2 ^ h * (v * t))) y := by
  have hodd : Odd (shortcutSlope h N * v) := by
    rw [shortcutSlope_eq_three_pow]
    exact (Odd.pow ⟨1, rfl⟩).mul hv
  have h0 : 0 < 2 ^ L := by positivity
  obtain ⟨p, hp⟩ : ∃ p, 2 ^ L = p + 1 := ⟨2 ^ L - 1, by omega⟩
  obtain ⟨r, hr, hdvd⟩ := dvd_solve (shortcutSlope h N * v) (shortcutStep^[h] N + p * y) L hodd
  refine ⟨r + 2 ^ L, by omega, by omega, ?_⟩
  rw [shortcutIterate_add_pow]
  have h1 : Nat.ModEq (2 ^ L) (shortcutStep^[h] N + p * y + shortcutSlope h N * v * r) 0 :=
    (Nat.modEq_zero_iff_dvd).mpr hdvd
  have h2 : Nat.ModEq (2 ^ L) (y + p * y) 0 := by
    apply (Nat.modEq_zero_iff_dvd).mpr
    exact ⟨y, by rw [hp]; ring⟩
  have h3 : Nat.ModEq (2 ^ L) (shortcutStep^[h] N + shortcutSlope h N * v * r + p * y)
      (y + p * y) := by
    have e : shortcutStep^[h] N + shortcutSlope h N * v * r + p * y =
        shortcutStep^[h] N + p * y + shortcutSlope h N * v * r := by ring
    rw [e]
    exact h1.trans h2.symm
  have h4 := Nat.ModEq.add_right_cancel' (p * y) h3
  have h5 : Nat.ModEq (2 ^ L) (shortcutStep^[h] N + shortcutSlope h N * (v * (r + 2 ^ L)))
      (shortcutStep^[h] N + shortcutSlope h N * v * r) := by
    have e : shortcutStep^[h] N + shortcutSlope h N * (v * (r + 2 ^ L)) =
        shortcutStep^[h] N + shortcutSlope h N * v * r + 2 ^ L * (shortcutSlope h N * v) := by
      ring
    rw [e]
    exact Nat.add_mul_mod_self_left _ _ _
  exact h5.trans h4

/-- A terminal reserve: after a word of length `L` with `2 ^ (L + C) ≤ 3 ^ k` the orbit has
gained the factor `2 ^ C`. -/
theorem reserve_gain {L C x y : ℕ} (hxy : Nat.ModEq (2 ^ L) x y)
    (hg : 2 ^ (L + C) ≤ 3 ^ shortcutOddCount L y) : 2 ^ C * x ≤ shortcutStep^[L] x := by
  have hs : shortcutSlope L x = 3 ^ shortcutOddCount L y := by
    rw [slope_eq_of_modEq hxy, shortcutSlope_eq_three_pow]
  have h1 := shortcutSlope_mul_le_shortcutIterate L x
  rw [hs] at h1
  have h2 : 2 ^ L * (2 ^ C * x) ≤ 2 ^ L * shortcutStep^[L] x := by
    calc 2 ^ L * (2 ^ C * x) = 2 ^ (L + C) * x := by rw [pow_add]; ring
      _ ≤ 3 ^ shortcutOddCount L y * x := Nat.mul_le_mul_right x hg
      _ ≤ 2 ^ L * shortcutStep^[L] x := h1
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-- Each shortcut step at most halves. -/
theorem halving (e z : ℕ) : z ≤ 2 ^ e * shortcutStep^[e] z := by
  have h1 := shortcutSlope_mul_le_shortcutIterate e z
  rw [shortcutSlope_eq_three_pow] at h1
  have h2 : 1 ≤ 3 ^ shortcutOddCount e z := Nat.one_le_pow _ _ (by norm_num)
  calc z = 1 * z := (Nat.one_mul z).symm
    _ ≤ 3 ^ shortcutOddCount e z * z := Nat.mul_le_mul_right z h2
    _ ≤ 2 ^ e * shortcutStep^[e] z := h1

/-- The lifted member of the class is a live source. -/
theorem live_of_lift (N h v C L t y : ℕ)
    (hpre : ∀ i, i ≤ h → 2 ^ i ≤ shortcutSlope i N)
    (hC : N + 2 * (2 ^ h * v) ≤ 2 ^ (h + C)) (hv : 0 < v)
    (ht1 : 2 ^ L ≤ t) (ht2 : t < 2 * 2 ^ L)
    (hy : Nat.ModEq (2 ^ L) (shortcutStep^[h] (N + 2 ^ h * (v * t))) y)
    (hpass : prefixPass (gateR L C) L y = true) (hL : 0 < L) :
    Live (N + 2 ^ h * (v * t)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = N + 2 ^ h * (v * t) := ⟨_, rfl⟩
  rw [← hn] at hy ⊢
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hprod : 0 < 2 ^ h * (v * t) := Nat.mul_pos (by positivity) (Nat.mul_pos hv ht0)
  have hn0 : 0 < n := by omega
  have hlt : n < 2 ^ (h + L + C) := by
    have e1 : 2 ^ h * (v * t) < 2 ^ h * v * (2 * 2 ^ L) := by
      have e0 : 2 ^ h * v * t < 2 ^ h * v * (2 * 2 ^ L) :=
        Nat.mul_lt_mul_of_pos_left ht2 (Nat.mul_pos (by positivity) hv)
      calc 2 ^ h * (v * t) = 2 ^ h * v * t := by ring
        _ < 2 ^ h * v * (2 * 2 ^ L) := e0
    have e2 : (N + 2 * (2 ^ h * v)) * 2 ^ L ≤ 2 ^ (h + C) * 2 ^ L :=
      Nat.mul_le_mul_right _ hC
    have e3 : (2 : ℕ) ^ (h + C) * 2 ^ L = 2 ^ (h + L + C) := by
      have e0 : h + C + L = h + L + C := by omega
      rw [← pow_add, e0]
    have e4 : N ≤ N * 2 ^ L := Nat.le_mul_of_pos_right N (by positivity)
    calc n = N + 2 ^ h * (v * t) := hn
      _ < N + 2 ^ h * v * (2 * 2 ^ L) := by omega
      _ ≤ N * 2 ^ L + 2 ^ h * v * (2 * 2 ^ L) := by omega
      _ = (N + 2 * (2 ^ h * v)) * 2 ^ L := by ring
      _ ≤ 2 ^ (h + C) * 2 ^ L := e2
      _ = 2 ^ (h + L + C) := e3
  have hlog : Nat.log2 n < h + L + C := (Nat.log2_lt hn0.ne').mpr hlt
  have hmod : ∀ i, i ≤ h → Nat.ModEq (2 ^ i) n N := by
    intro i hi
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hi
    rw [hn, he, pow_add, Nat.mul_assoc]
    exact Nat.add_mul_mod_self_left _ _ _
  have hx : n ≤ shortcutStep^[h] n := prefix_no_drop (hmod h le_rfl) (hpre h le_rfl)
  refine ⟨hn0, fun i hi => ?_⟩
  by_cases hih : i ≤ h
  · exact prefix_no_drop (hmod i hih) (hpre i hih)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + h := ⟨i - h, by omega⟩
    rw [Function.iterate_add_apply]
    by_cases hjL : j ≤ L
    · have hg := gateR_spec (pass_at (gateR L C) hpass (by omega : 0 < j) hjL)
      have hstep : shortcutStep^[h] n ≤ shortcutStep^[j] (shortcutStep^[h] n) :=
        prefix_no_drop (hy.of_dvd (pow_dvd_pow 2 hjL))
          (by rw [shortcutSlope_eq_three_pow]; exact hg.1)
      exact hx.trans hstep
    · obtain ⟨e, rfl⟩ : ∃ e, j = e + L := ⟨j - L, by omega⟩
      rw [Function.iterate_add_apply]
      have hg := gateR_spec (pass_at (gateR L C) hpass hL le_rfl)
      have hz := reserve_gain hy (hg.2 rfl)
      have heC : e ≤ C := by omega
      have h1 := halving e (shortcutStep^[L] (shortcutStep^[h] n))
      have h2 : 2 ^ C * n ≤
          2 ^ C * shortcutStep^[e] (shortcutStep^[L] (shortcutStep^[h] n)) := by
        calc 2 ^ C * n ≤ 2 ^ C * shortcutStep^[h] n := Nat.mul_le_mul_left _ hx
          _ ≤ shortcutStep^[L] (shortcutStep^[h] n) := hz
          _ ≤ 2 ^ e * shortcutStep^[e] (shortcutStep^[L] (shortcutStep^[h] n)) := h1
          _ ≤ 2 ^ C * shortcutStep^[e] (shortcutStep^[L] (shortcutStep^[h] n)) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) heC)
      exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-- **Lower count in a class.**  The class `N mod 2 ^ h * v` has at least as many live sources
in the window `[N + q * 2 ^ L, N + q * 2 * 2 ^ L)` as there are noncontracting parity words of
length `L` with terminal reserve `C`. -/
theorem class_shell_lower (N h v C L : ℕ) [DecidablePred Live] (hv : Odd v)
    (hpre : ∀ i, i ≤ h → 2 ^ i ≤ shortcutSlope i N)
    (hC : N + 2 * (2 ^ h * v) ≤ 2 ^ (h + C)) (hL : 0 < L) :
    tot (gateR L C) L ≤
      ((Finset.Ico (N + 2 ^ h * (v * 2 ^ L)) (N + 2 ^ h * (v * (2 * 2 ^ L)))).filter
        (fun n => Nat.ModEq (2 ^ h * v) n N ∧ Live n)).card := by
  unfold tot
  rw [← dyadic_ballot_total]
  have hv0 : 0 < v := hv.pos
  have key : ∀ y, ∃ t, 2 ^ L ≤ t ∧ t < 2 * 2 ^ L ∧
      Nat.ModEq (2 ^ L) (shortcutStep^[h] (N + 2 ^ h * (v * t))) y :=
    fun y => lift_exists N h v L y hv
  choose t ht1 ht2 ht3 using key
  apply Finset.card_le_card_of_injOn (fun y => N + 2 ^ h * (v * t y))
  · intro y hy
    have hyP := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · exact Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ht1 y))) _
    · exact Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (ht2 y) hv0)
          (by positivity)) _
    · show (N + 2 ^ h * (v * t y)) % (2 ^ h * v) = N % (2 ^ h * v)
      rw [← Nat.mul_assoc]
      exact Nat.add_mul_mod_self_left _ _ _
    · exact live_of_lift N h v C L (t y) y hpre hC hv0 (ht1 y) (ht2 y) (ht3 y) hyP hL
  · intro x hx y hy hxy
    have hxI := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
    have hyI := Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1
    have hxy' : N + 2 ^ h * (v * t x) = N + 2 ^ h * (v * t y) := hxy
    have hmod : x % 2 ^ L = y % 2 ^ L := by
      have h1 := ht3 x
      rw [hxy'] at h1
      exact h1.symm.trans (ht3 y)
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    have hx3 : x - 2 ^ L < 2 ^ L := by omega
    have hy3 : y - 2 ^ L < 2 ^ L := by omega
    have hx2 : x % 2 ^ L = x - 2 ^ L := by
      rw [Nat.mod_eq_sub_mod hxI.1, Nat.mod_eq_of_lt hx3]
    have hy2 : y % 2 ^ L = y - 2 ^ L := by
      rw [Nat.mod_eq_sub_mod hyI.1, Nat.mod_eq_of_lt hy3]
    omega

/-- **A quarter of a lower shell.**  With a reserve exponent `r` (`2 ^ (r + 1 + C) ≤ 3 ^ (r + 1)`),
the class has, in the window at level `m + r + 1`, at least a quarter as many live sources as
there are barrier words of length `m` (an upper count for all live sources of the shell `m`). -/
theorem class_window_lower (N h v C r m : ℕ) [DecidablePred Live] (hv : Odd v)
    (hpre : ∀ i, i ≤ h → 2 ^ i ≤ shortcutSlope i N)
    (hC : N + 2 * (2 ^ h * v) ≤ 2 ^ (h + C))
    (hr : 2 ^ (r + 1 + C) ≤ 3 ^ (r + 1)) :
    tot dyadicBarrier m ≤ 4 *
      ((Finset.Ico (N + 2 ^ h * (v * 2 ^ (m + r + 1)))
          (N + 2 ^ h * (v * (2 * 2 ^ (m + r + 1))))).filter
        (fun n => Nat.ModEq (2 ^ h * v) n N ∧ Live n)).card :=
  (totV_le_four_totG m).trans (Nat.mul_le_mul_left 4
    ((totG_le_totR C r m hr).trans
      (class_shell_lower N h v C (m + r + 1) hv hpre hC (by omega))))

/-- All live sources below a power of two are counted by barrier words. -/
theorem live_below_pow_le (M : ℕ) [DecidablePred Live] :
    ((Finset.range (2 ^ M)).filter Live).card ≤ ∑ j ∈ range M, tot dyadicBarrier j := by
  induction M with
  | zero =>
    have hempty : (Finset.range (2 ^ 0)).filter Live = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx hl
      have hx0 : x < 1 := by simpa using hx
      have hpos : 0 < x := hl.1
      omega
    rw [hempty]
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hsplit : Finset.range (2 ^ (M + 1)) =
        Finset.range (2 ^ M) ∪ Finset.Ico (2 ^ M) (2 ^ (M + 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have hle : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hsplit, Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih (dyadic_live_ballot_bound M))

#print axioms class_shell_lower
#print axioms class_window_lower
#print axioms live_below_pow_le

end CollatzConjecture.FullHorizonShare
