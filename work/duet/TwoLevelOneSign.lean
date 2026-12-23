import Mathlib
import Collatz.Community.Ledger.TwoLevelSignCore
import Collatz.Community.Ledger.TwoLevelZeroBound
import Collatz.Community.Ledger.TwoLevelConvex

/-!
# Two-level cycles: `E` has one weak sign (part 29, §2)

Formalization of a paper result: the sign step of §2 of @alfredrossi's *Rotation comparisons,
part 29* (n-87a4d9ef0f), following the step-by-step check n-6e854c492b (@mali). It supplies the
hypothesis `hs` of @svenullrich's `TwoLevelConvex.E_nonneg` / `TwoLevelConvex.D_bounds`, uses
@tcejvan19's `TwoLevelSignCore` (sign persistence, the two forced wrap values) and @svenullrich's
`TwoLevelZeroBound.pow3_dvd` (the `3^L` step). `TwoLevelZeroBound.dvd_of_zero` reads the forcing
at chain neighbours; along the rank chain `p, T p, …` the forcing at step `k` uses the rank
neighbours `p_k, p_k + 1, p_k + 2`, so the pull-back is redone here in rank form (`zero_chain`).

**Rank model** (as in `TwoLevelConvex`). Ranks `j = 0, …, K-1`; a rank vector `V : ℕ → ℤ` is
extended by the doubling wrap `V (n + K) = 2 V n`, so the shift `A` of the note is `n ↦ n + 1` and
`A^S` is `n ↦ n + S`. The rank recurrence `A^S Y = 3 Y + F` is `Y (r + S) = 3 Y r + F r` for
`r < K` (`rec_all` extends it to all `n`). Then `D = dif Y`, `E = dif (dif Y)`, `G = sm E` satisfy
the same recurrence with forcings `dif F`, `dif (dif F)`, `sm (dif (dif F))` (`dif_rec`, `sm_rec`)
and read on ranks as `2^(b j) V (T j) = 3 V j + W j`, `T j = (j + S) mod K`, `b j = ⌊(j+S)/K⌋`
(`rank_rel`). `dif Y` and `dif (dif Y)` are definitionally `TwoLevelConvex.D Y` and
`TwoLevelConvex.E Y`.

**Main theorems.** `one_weak_sign`: with `F_j ∈ {1,2}` (two levels), `K + 3 ≤ S < 2K`,
`gcd(S,K) = 1`, every `D_j ≠ 0`, and the two numeric hypotheses that replace the range
`10^10 ≤ K ≤ 10^200` of the note,
* `hDL`: `|D_j| < 3^L` for every rank (the note's `3^L > 4Z ≥ |D|`),
* `hsp`: `3 ≤ (l S mod K) ≤ K - 3` for `1 ≤ l ≤ L` (the note's `dist(l S, K ℤ) > 2`),
`E` has one weak sign. `two_level_convexity` adds `Y_0 > 0` and concludes `E ≥ 0` and
`0 < D_0 ≤ D_j ≤ 2 D_0` through `TwoLevelConvex`.

**Proof (n-6e854c492b §1).** A zero of `E` after `L` ordinary ranks forces `3^L ∣ D`
(`zero_chain`); with the spacing this gives `E_B ≠ 0` and `E_{B-3} ≠ 0` (`e_ne_of_chain`). If `E`
took both signs, a positive run can end only at rank `-1` and a negative run only at `-2`,
forcing `E_{-1} = 1`, `E_{B-1} = 0`, `E_{-2} = -1`, `E_{B-2} = 0` (`pos_end`, `neg_end`). Then
`G_{-2} = 0`, while `G` stays nonzero along the travel orbit from `T(-1)` until it reaches `-2`
(`g_along`), since `G_{T(-3)} = E_{B-3} ≠ 0` and `G_{T(-1)} = E_B ≠ 0`.

NOT established here: the cycle-to-rank setup on `shortcutStep` (template, `h_i ∈ {0,1}`,
`Y_j = F_j x_i`), the analytic `D_0` bound and the window count (*) of §3 that finish the
two-level exclusion, and the three-level link. Collatz is not proved; `noNontrivialCycle` is
not discharged.
-/

namespace CollatzConjecture.TwoLevelOneSign

open Finset

/-- Rank difference `(A - I) V`. -/
def dif (V : ℕ → ℤ) (n : ℕ) : ℤ := V (n + 1) - V n

/-- Rank sum `(A + I) V`. -/
def sm (V : ℕ → ℤ) (n : ℕ) : ℤ := V (n + 1) + V n

/-- The travel step on ranks, `T j = (j + S) mod K`. -/
def tr (K S r : ℕ) : ℕ := (r + S) % K

/-! ### Doubling-extended sequences and the rank recurrence -/

theorem dbl_pow {K : ℕ} {V : ℕ → ℤ} (hV : ∀ n, V (n + K) = 2 * V n) (r : ℕ) :
    ∀ q : ℕ, V (r + q * K) = 2 ^ q * V r
  | 0 => by simp
  | q + 1 => by
    rw [show r + (q + 1) * K = r + q * K + K by ring, hV (r + q * K), dbl_pow hV r q, pow_succ]
    ring

theorem step_rank {K S : ℕ} {V : ℕ → ℤ} (hV : ∀ n, V (n + K) = 2 * V n) (r : ℕ) :
    V (r + S) = 2 ^ ((r + S) / K) * V (tr K S r) := by
  have e : r + S = (r + S) % K + (r + S) / K * K := (Nat.mod_add_div' (r + S) K).symm
  conv_lhs => rw [e]
  exact dbl_pow hV _ _

theorem rank_rel {K S : ℕ} {V W : ℕ → ℤ} (hV : ∀ n, V (n + K) = 2 * V n)
    (h : ∀ n, V (n + S) = 3 * V n + W n) (r : ℕ) :
    2 ^ ((r + S) / K) * V (tr K S r) = 3 * V r + W r := by
  rw [← h r]
  exact (step_rank hV r).symm

theorem tr_wrap {K S r : ℕ} (h1 : 2 * K ≤ r + S) (h2 : r + S < 3 * K) :
    tr K S r = r + S - 2 * K := by
  unfold tr
  rw [Nat.mod_eq_sub_mod (show K ≤ r + S by omega),
    Nat.mod_eq_sub_mod (show K ≤ r + S - K by omega),
    Nat.mod_eq_of_lt (show r + S - K - K < K by omega)]
  omega

/-- At a wrap rank (`b = 2`) the rank relation divides by `4`. -/
theorem wrap_rel {K S : ℕ} {V W : ℕ → ℤ} (hV : ∀ n, V (n + K) = 2 * V n)
    (h : ∀ n, V (n + S) = 3 * V n + W n) {r : ℕ} (h1 : 2 * K ≤ r + S) (h2 : r + S < 3 * K) :
    4 * V (tr K S r) = 3 * V r + W r := by
  rw [← h r, tr_wrap h1 h2]
  have hq := dbl_pow hV (r + S - 2 * K) 2
  rw [show r + S - 2 * K + 2 * K = r + S by omega] at hq
  rw [hq]
  norm_num

theorem dif_dbl {K : ℕ} {V : ℕ → ℤ} (hV : ∀ n, V (n + K) = 2 * V n) (n : ℕ) :
    dif V (n + K) = 2 * dif V n := by
  unfold dif
  rw [show n + K + 1 = n + 1 + K by omega, hV (n + 1), hV n]
  ring

theorem sm_dbl {K : ℕ} {V : ℕ → ℤ} (hV : ∀ n, V (n + K) = 2 * V n) (n : ℕ) :
    sm V (n + K) = 2 * sm V n := by
  unfold sm
  rw [show n + K + 1 = n + 1 + K by omega, hV (n + 1), hV n]
  ring

theorem dif_rec {S : ℕ} {V W : ℕ → ℤ} (h : ∀ n, V (n + S) = 3 * V n + W n) (n : ℕ) :
    dif V (n + S) = 3 * dif V n + dif W n := by
  unfold dif
  rw [show n + S + 1 = n + 1 + S by omega, h (n + 1), h n]
  ring

theorem sm_rec {S : ℕ} {V W : ℕ → ℤ} (h : ∀ n, V (n + S) = 3 * V n + W n) (n : ℕ) :
    sm V (n + S) = 3 * sm V n + sm W n := by
  unfold sm
  rw [show n + S + 1 = n + 1 + S by omega, h (n + 1), h n]
  ring

/-- The rank recurrence on `[0, K)` extends to all `n` through the doubling wrap. -/
theorem rec_all {K S : ℕ} (hK : 0 < K) {Y F : ℕ → ℤ} (hYd : ∀ n, Y (n + K) = 2 * Y n)
    (hFd : ∀ n, F (n + K) = 2 * F n) (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) :
    ∀ n, Y (n + S) = 3 * Y n + F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n K with h | h
    · exact hrec n h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + K := ⟨n - K, by omega⟩
      rw [show m + K + S = m + S + K by omega, hYd (m + S), ih m (by omega), hYd m, hFd m]
      ring

/-! ### Forcing bounds (two levels: `F ∈ {1,2}` on ranks) -/

/-- Ordinary forcing of `E`: `|F_j - 2F_{j+1} + F_{j+2}| ≤ 2` when `j + 3 ≤ K`. -/
theorem f_ord {K : ℕ} {F : ℕ → ℤ} (hF : ∀ r < K, F r = 1 ∨ F r = 2) {r : ℕ}
    (hr : r + 3 ≤ K) : -2 ≤ dif (dif F) r ∧ dif (dif F) r ≤ 2 := by
  have h0 := hF r (by omega)
  have h1 := hF (r + 1) (by omega)
  have h2 := hF (r + 1 + 1) (by omega)
  show -2 ≤ (F (r + 1 + 1) - F (r + 1)) - (F (r + 1) - F r) ∧
    (F (r + 1 + 1) - F (r + 1)) - (F (r + 1) - F r) ≤ 2
  omega

/-- Forcing of `E` at rank `-2`: `F_{-2} - 2F_{-1} + 2F_0 ∈ [-1, 4]`. -/
theorem f_wrap2 {K : ℕ} {F : ℕ → ℤ} (hFd : ∀ n, F (n + K) = 2 * F n)
    (hF : ∀ r < K, F r = 1 ∨ F r = 2) {r : ℕ} (hr : r + 2 = K) :
    -1 ≤ dif (dif F) r ∧ dif (dif F) r ≤ 4 := by
  have hA : F (r + 1 + 1) = 2 * F 0 := by
    rw [show r + 1 + 1 = 0 + K by omega]; exact hFd 0
  have h0 := hF r (by omega)
  have h1 := hF (r + 1) (by omega)
  have h2 := hF 0 (by omega)
  show -1 ≤ (F (r + 1 + 1) - F (r + 1)) - (F (r + 1) - F r) ∧
    (F (r + 1 + 1) - F (r + 1)) - (F (r + 1) - F r) ≤ 4
  omega

/-- Forcing of `E` at rank `-1`: `F_{-1} - 4F_0 + 2F_1 ∈ [-5, 2]`. -/
theorem f_wrap1 {K : ℕ} {F : ℕ → ℤ} (hFd : ∀ n, F (n + K) = 2 * F n)
    (hF : ∀ r < K, F r = 1 ∨ F r = 2) {r : ℕ} (hr : r + 1 = K) (hK : 2 ≤ K) :
    -5 ≤ dif (dif F) r ∧ dif (dif F) r ≤ 2 := by
  have hA : F (r + 1) = 2 * F 0 := by
    rw [show r + 1 = 0 + K by omega]; exact hFd 0
  have hB : F (r + 1 + 1) = 2 * F 1 := by
    rw [show r + 1 + 1 = 1 + K by omega]; exact hFd 1
  have h0 := hF r (by omega)
  have h1 := hF 0 (by omega)
  have h2 := hF 1 (by omega)
  show -5 ≤ (F (r + 1 + 1) - F (r + 1)) - (F (r + 1) - F r) ∧
    (F (r + 1 + 1) - F (r + 1)) - (F (r + 1) - F r) ≤ 2
  omega

/-- Ordinary forcing of `G`: `|F_j - F_{j+1} - F_{j+2} + F_{j+3}| ≤ 2` when `j + 4 ≤ K`. -/
theorem g_ord {K : ℕ} {F : ℕ → ℤ} (hF : ∀ r < K, F r = 1 ∨ F r = 2) {r : ℕ}
    (hr : r + 4 ≤ K) : -2 ≤ sm (dif (dif F)) r ∧ sm (dif (dif F)) r ≤ 2 := by
  have h0 := hF r (by omega)
  have h1 := hF (r + 1) (by omega)
  have h2 := hF (r + 1 + 1) (by omega)
  have h3 := hF (r + 1 + 1 + 1) (by omega)
  show -2 ≤ ((F (r + 1 + 1 + 1) - F (r + 1 + 1)) - (F (r + 1 + 1) - F (r + 1))) +
      ((F (r + 1 + 1) - F (r + 1)) - (F (r + 1) - F r)) ∧
    ((F (r + 1 + 1 + 1) - F (r + 1 + 1)) - (F (r + 1 + 1) - F (r + 1))) +
      ((F (r + 1 + 1) - F (r + 1)) - (F (r + 1) - F r)) ≤ 2
  omega

/-! ### The travel orbit on ranks -/

theorem iter_lt {K S : ℕ} (hK : 0 < K) {a : ℕ} (ha : a < K) : ∀ i, (tr K S)^[i] a < K
  | 0 => ha
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact Nat.mod_lt _ hK

theorem iter_eq {K S : ℕ} {a : ℕ} (ha : a < K) : ∀ i, (tr K S)^[i] a = (a + i * S) % K
  | 0 => by simp [Nat.mod_eq_of_lt ha]
  | i + 1 => by
    rw [Function.iterate_succ_apply', iter_eq ha i]
    unfold tr
    rw [Nat.mod_add_mod, show a + (i + 1) * S = a + i * S + S by ring]

/-- For `gcd(S,K) = 1` the travel step is one cycle through all ranks. -/
theorem cyclic {K S : ℕ} (hK : 0 < K) (hcop : Nat.Coprime S K) {a c : ℕ} (ha : a < K)
    (hc : c < K) : ∃ i, (tr K S)^[i] a = c := by
  obtain ⟨t, ht⟩ : ∃ t, Nat.totient K = t + 1 :=
    ⟨Nat.totient K - 1, by have := Nat.totient_pos.2 hK; omega⟩
  have hpow := Nat.ModEq.pow_totient hcop
  rw [ht] at hpow
  refine ⟨S ^ t * (c + K - a), ?_⟩
  rw [iter_eq ha]
  have e : a + S ^ t * (c + K - a) * S = a + (c + K - a) * S ^ (t + 1) := by
    rw [pow_succ]; ring
  rw [e]
  have h1 : a + (c + K - a) * S ^ (t + 1) ≡ a + (c + K - a) * 1 [MOD K] :=
    Nat.ModEq.add_left a (Nat.ModEq.mul_left _ hpow)
  rw [show a + (c + K - a) * 1 = c + K by omega] at h1
  unfold Nat.ModEq at h1
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

/-- A property that holds at `a` and fails later on the orbit fails right after some point. -/
theorem run_end {f : ℕ → ℕ} (P : ℕ → Prop) {a n : ℕ} (ha : P a) (hn : ¬ P (f^[n] a)) :
    ∃ i, P (f^[i] a) ∧ ¬ P (f^[i + 1] a) := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  apply hn
  clear hn
  induction n with
  | zero => exact ha
  | succ n ih => exact h n ih

theorem mod_two_cases {K u c : ℕ} (hK : 0 < K) (hu : u < 2 * K) (h : u % K = c) :
    u = c ∨ u = c + K := by
  rcases lt_or_ge u K with h1 | h1
  · left
    rw [Nat.mod_eq_of_lt h1] at h
    exact h
  · right
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (show u - K < K by omega)] at h
    omega

/-- The chain of `L` ranks ending at `c0 + S` starts `(L-1)(K-1)` steps after `c0`. -/
theorem chain_end {K S L c0 : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) :
    (c0 + (L + (L - 1) * (K - 1)) * S) % K = (c0 + S) % K := by
  obtain ⟨k1, rfl⟩ : ∃ k1, K = k1 + 1 := ⟨K - 1, by omega⟩
  obtain ⟨l1, rfl⟩ : ∃ l1, L = l1 + 1 := ⟨L - 1, by omega⟩
  have e : c0 + (l1 + 1 + (l1 + 1 - 1) * (k1 + 1 - 1)) * S = c0 + S + (k1 + 1) * (l1 * S) := by
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; ring
  rw [e]
  exact Nat.add_mul_mod_self_left _ _ _

/-- The spacing hypothesis keeps the `L` ranks of that chain away from the cuts `-2, -1`
(`c0 = 0` for `E_B`, `c0 = K - 3` for `E_{B-3}`). -/
theorem chain_rank_ord {K S L c0 : ℕ} (hK : 3 ≤ K) (hc0 : c0 = 0 ∨ c0 + 3 = K)
    (hsp : ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K) {i : ℕ} (hi : i < L) :
    (c0 + (i + (L - 1) * (K - 1)) * S) % K + 3 ≤ K := by
  have hKpos : 0 < K := by omega
  obtain ⟨m, hm⟩ : ∃ m, L = i + m + 1 := ⟨L - i - 1, by omega⟩
  have key : (c0 + (i + (L - 1) * (K - 1)) * S + m * S) % K = c0 := by
    obtain ⟨k1, hk1⟩ : ∃ k1, K = k1 + 1 := ⟨K - 1, by omega⟩
    have e : c0 + (i + (L - 1) * (K - 1)) * S + m * S = c0 + K * ((i + m) * S) := by
      rw [hm, hk1, Nat.add_sub_cancel, Nat.add_sub_cancel]; ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show c0 < K by omega)]
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · rw [hm0, zero_mul, add_zero] at key
    rw [key]
    omega
  · have hs := hsp m hm0 (by omega)
    obtain ⟨y, hy⟩ : ∃ y, m * S % K = y := ⟨_, rfl⟩
    obtain ⟨x, hxd⟩ : ∃ x, (c0 + (i + (L - 1) * (K - 1)) * S) % K = x := ⟨_, rfl⟩
    rw [Nat.add_mod, hxd, hy] at key
    rw [hy] at hs
    rw [hxd]
    have hx : x < K := by rw [← hxd]; exact Nat.mod_lt _ hKpos
    have h2 := mod_two_cases hKpos (show x + y < 2 * K by omega) key
    omega

/-! ### Zeros of `E` -/

/-- A zero of `E` after `L` ordinary travel steps (none starting at the cuts `-2, -1`): all of
them have `E = 0` and zero forcing for `D`. -/
theorem zero_chain {K S : ℕ} {Y F : ℕ → ℤ}
    (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hEd : ∀ n, dif (dif Y) (n + K) = 2 * dif (dif Y) n)
    (hE : ∀ n, dif (dif Y) (n + S) = 3 * dif (dif Y) n + dif (dif F) n) :
    ∀ L p, (∀ i < L, (tr K S)^[i] p + 3 ≤ K) → dif (dif Y) ((tr K S)^[L] p) = 0 →
      dif (dif Y) p = 0 ∧ ∀ k < L, dif F ((tr K S)^[k] p) = 0 := by
  intro L
  induction L with
  | zero =>
    intro p _ h0
    exact ⟨h0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ L ih =>
    intro p hord h0
    rw [Function.iterate_succ_apply] at h0
    obtain ⟨hz, hc⟩ := ih (tr K S p) (fun i hi => by
      have h := hord (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at h) h0
    have hp : p + 3 ≤ K := hord 0 (by omega)
    have hrelE := rank_rel hEd hE p
    rw [hz, mul_zero] at hrelE
    have hf := f_ord hF hp
    have hEp : dif (dif Y) p = 0 := by omega
    have hcF : dif F p = 0 := by
      have h0' := hF p (by omega)
      have h1 := hF (p + 1) (by omega)
      have h2 := hF (p + 1 + 1) (by omega)
      have hz2 : dif (dif F) p = 0 := by omega
      change (F (p + 1 + 1) - F (p + 1)) - (F (p + 1) - F p) = 0 at hz2
      change F (p + 1) - F p = 0
      omega
    refine ⟨hEp, fun k hk => ?_⟩
    rcases k with _ | k
    · exact hcF
    · rw [Function.iterate_succ_apply]
      exact hc k (by omega)

/-- `E ≠ 0` at the end `q = (c0 + S) mod K` of a chain of `L` ordinary ranks. -/
theorem e_ne_of_chain {K S L c0 q : ℕ} (hK3 : 3 ≤ K) {Y F : ℕ → ℤ}
    (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hDd : ∀ n, dif Y (n + K) = 2 * dif Y n)
    (hD : ∀ n, dif Y (n + S) = 3 * dif Y n + dif F n)
    (hEd : ∀ n, dif (dif Y) (n + K) = 2 * dif (dif Y) n)
    (hE : ∀ n, dif (dif Y) (n + S) = 3 * dif (dif Y) n + dif (dif F) n)
    (hL : 1 ≤ L) (hc0 : c0 = 0 ∨ c0 + 3 = K)
    (hsp : ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K)
    (hq : (c0 + S) % K = q) (hDne : dif Y q ≠ 0) (hDL : |dif Y q| < 3 ^ L) :
    dif (dif Y) q ≠ 0 := by
  intro h0
  have hK : 0 < K := by omega
  have hc0K : c0 < K := by omega
  have hend : (tr K S)^[L] ((tr K S)^[(L - 1) * (K - 1)] c0) = q := by
    rw [← Function.iterate_add_apply, iter_eq hc0K, chain_end hL (by omega), hq]
  have hord : ∀ i < L, (tr K S)^[i] ((tr K S)^[(L - 1) * (K - 1)] c0) + 3 ≤ K := by
    intro i hi
    rw [← Function.iterate_add_apply, iter_eq hc0K]
    exact chain_rank_ord hK3 hc0 hsp hi
  obtain ⟨p0, hp0⟩ : ∃ p0, (tr K S)^[(L - 1) * (K - 1)] c0 = p0 := ⟨_, rfl⟩
  rw [hp0] at hend hord
  obtain ⟨-, hc⟩ := zero_chain hF hEd hE L p0 hord (by rw [hend]; exact h0)
  have hstep : ∀ k < L, 2 ^ (((tr K S)^[k] p0 + S) / K) * dif Y ((tr K S)^[k + 1] p0) =
      3 * dif Y ((tr K S)^[k] p0) := by
    intro k hk
    have h := rank_rel hDd hD ((tr K S)^[k] p0)
    rw [hc k hk, add_zero] at h
    rw [Function.iterate_succ_apply']
    exact h
  have hdvd := TwoLevelZeroBound.pow3_dvd (d := fun k => dif Y ((tr K S)^[k] p0))
    (b := fun k => ((tr K S)^[k] p0 + S) / K) hstep L le_rfl
  have hdvd' : (3 : ℤ) ^ L ∣ dif Y q := by
    rw [← hend]
    exact hdvd
  exact hDne (Int.eq_zero_of_abs_lt_dvd hdvd' hDL)

/-! ### The two wrap transitions -/

/-- If `E` takes both signs, a positive run ends at rank `-1`: `E_{-1} = 1`, `E_{B-1} = 0`. -/
theorem pos_end {K S : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K) (hcop : Nat.Coprime S K)
    {Y F : ℕ → ℤ} (hFd : ∀ n, F (n + K) = 2 * F n) (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hEd : ∀ n, dif (dif Y) (n + K) = 2 * dif (dif Y) n)
    (hE : ∀ n, dif (dif Y) (n + S) = 3 * dif (dif Y) n + dif (dif F) n)
    {a c : ℕ} (ha : a < K) (hc : c < K) (hEa : 0 < dif (dif Y) a)
    (hEc : dif (dif Y) c < 0) :
    dif (dif Y) (K - 1) = 1 ∧ dif (dif Y) (S - K - 1) = 0 := by
  have hK : 0 < K := by omega
  obtain ⟨n, hn⟩ := cyclic hK hcop ha hc
  obtain ⟨i, hi1, hi2⟩ := run_end (f := tr K S) (fun r => 1 ≤ dif (dif Y) r) (a := a) (n := n)
    (show 1 ≤ dif (dif Y) a by omega)
    (show ¬ 1 ≤ dif (dif Y) ((tr K S)^[n] a) by rw [hn]; omega)
  have hi1' : 1 ≤ dif (dif Y) ((tr K S)^[i] a) := hi1
  have hi2' : ¬ 1 ≤ dif (dif Y) (tr K S ((tr K S)^[i] a)) := by
    have h := hi2
    rw [Function.iterate_succ_apply'] at h
    exact h
  have hr : (tr K S)^[i] a < K := iter_lt hK ha i
  obtain ⟨r, hrdef⟩ : ∃ r, (tr K S)^[i] a = r := ⟨_, rfl⟩
  rw [hrdef] at hi1' hi2' hr
  rcases (show r + 3 ≤ K ∨ r + 2 = K ∨ r + 1 = K by omega) with h | h | h
  · exfalso
    exact hi2' (TwoLevelSignCore.sign_pos_persist (rank_rel hEd hE r)
      (abs_le.mpr (f_ord hF h)) hi1')
  · exfalso
    have hrel := wrap_rel hEd hE (r := r) (by omega) (by omega)
    have hf := f_wrap2 hFd hF h
    omega
  · obtain rfl : r = K - 1 := by omega
    have hrel := wrap_rel hEd hE (r := K - 1) (by omega) (by omega)
    have hw := TwoLevelSignCore.wrap_neg_one_forced hrel (f_wrap1 hFd hF (r := K - 1) (by omega) (by omega))
      hi1' (by omega)
    rwa [tr_wrap (show 2 * K ≤ K - 1 + S by omega) (show K - 1 + S < 3 * K by omega),
      show K - 1 + S - 2 * K = S - K - 1 by omega] at hw

/-- If `E` takes both signs, a negative run ends at rank `-2`: `E_{-2} = -1`, `E_{B-2} = 0`. -/
theorem neg_end {K S : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K) (hcop : Nat.Coprime S K)
    {Y F : ℕ → ℤ} (hFd : ∀ n, F (n + K) = 2 * F n) (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hEd : ∀ n, dif (dif Y) (n + K) = 2 * dif (dif Y) n)
    (hE : ∀ n, dif (dif Y) (n + S) = 3 * dif (dif Y) n + dif (dif F) n)
    {a c : ℕ} (ha : a < K) (hc : c < K) (hEa : 0 < dif (dif Y) a)
    (hEc : dif (dif Y) c < 0) :
    dif (dif Y) (K - 2) = -1 ∧ dif (dif Y) (S - K - 2) = 0 := by
  have hK : 0 < K := by omega
  obtain ⟨n, hn⟩ := cyclic hK hcop hc ha
  obtain ⟨i, hi1, hi2⟩ := run_end (f := tr K S) (fun r => dif (dif Y) r ≤ -1) (a := c) (n := n)
    (show dif (dif Y) c ≤ -1 by omega)
    (show ¬ dif (dif Y) ((tr K S)^[n] c) ≤ -1 by rw [hn]; omega)
  have hi1' : dif (dif Y) ((tr K S)^[i] c) ≤ -1 := hi1
  have hi2' : ¬ dif (dif Y) (tr K S ((tr K S)^[i] c)) ≤ -1 := by
    have h := hi2
    rw [Function.iterate_succ_apply'] at h
    exact h
  have hr : (tr K S)^[i] c < K := iter_lt hK hc i
  obtain ⟨r, hrdef⟩ : ∃ r, (tr K S)^[i] c = r := ⟨_, rfl⟩
  rw [hrdef] at hi1' hi2' hr
  rcases (show r + 3 ≤ K ∨ r + 2 = K ∨ r + 1 = K by omega) with h | h | h
  · exfalso
    exact hi2' (TwoLevelSignCore.sign_neg_persist (rank_rel hEd hE r)
      (abs_le.mpr (f_ord hF h)) hi1')
  · obtain rfl : r = K - 2 := by omega
    have hrel := wrap_rel hEd hE (r := K - 2) (by omega) (by omega)
    have hw := TwoLevelSignCore.wrap_neg_two_forced hrel (f_wrap2 hFd hF (r := K - 2) (by omega))
      hi1' (by omega)
    rwa [tr_wrap (show 2 * K ≤ K - 2 + S by omega) (show K - 2 + S < 3 * K by omega),
      show K - 2 + S - 2 * K = S - K - 2 by omega] at hw
  · exfalso
    have hrel := wrap_rel hEd hE (r := r) (by omega) (by omega)
    have hf := f_wrap1 hFd hF h (by omega)
    omega

/-- `G = (A + I) E` stays nonzero along the travel orbit from `s` until the orbit reaches `-2`,
given `G ≠ 0` at `T(-3)` and `T(-1)` (where its forcing is not bounded by `2`). -/
theorem g_along {K S : ℕ} (hK : 0 < K) {Y F : ℕ → ℤ} (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hGd : ∀ n, sm (dif (dif Y)) (n + K) = 2 * sm (dif (dif Y)) n)
    (hG : ∀ n, sm (dif (dif Y)) (n + S) = 3 * sm (dif (dif Y)) n + sm (dif (dif F)) n)
    (h3 : sm (dif (dif Y)) (tr K S (K - 3)) ≠ 0) (h1 : sm (dif (dif Y)) (tr K S (K - 1)) ≠ 0)
    {s : ℕ} (hs : s < K) (hgs : sm (dif (dif Y)) s ≠ 0) :
    ∀ j, (∀ i < j, (tr K S)^[i] s + 2 ≠ K) → sm (dif (dif Y)) ((tr K S)^[j] s) ≠ 0 := by
  intro j
  induction j with
  | zero => intro _; exact hgs
  | succ j ih =>
    intro hav
    have hprev := ih (fun i hi => hav i (by omega))
    rw [Function.iterate_succ_apply']
    have hp : (tr K S)^[j] s < K := iter_lt hK hs j
    have hp2 := hav j (by omega)
    obtain ⟨p, hpdef⟩ : ∃ p, (tr K S)^[j] s = p := ⟨_, rfl⟩
    rw [hpdef] at hprev hp hp2 ⊢
    rcases (show p + 4 ≤ K ∨ p + 3 = K ∨ p + 1 = K by omega) with h | h | h
    · intro h0
      have hrel := rank_rel hGd hG p
      rw [h0, mul_zero] at hrel
      have hg := g_ord hF h
      omega
    · obtain rfl : p = K - 3 := by omega
      exact h3
    · obtain rfl : p = K - 1 := by omega
      exact h1

/-! ### Main theorems -/

/-- **One weak sign of `E` for two-level cycles** (paper result: @alfredrossi part 29 §2,
n-87a4d9ef0f; checked in n-6e854c492b). Rank vectors with the doubling wrap, two levels
`F_j ∈ {1,2}`, `K + 3 ≤ S < 2K` (`B = S - K ≥ 3`, `σ < 2`), `gcd(S,K) = 1` and `D_j ≠ 0`
(distinct odd parts). The hypotheses `hDL` (`|D_j| < 3^L`, the note's `3^L > 4Z ≥ |D|`) and `hsp`
(`dist(l S, K ℤ) > 2` for `1 ≤ l ≤ L`) replace the range `10^10 ≤ K ≤ 10^200`. Conclusion: `E`
has one weak sign on a lap, the hypothesis `hs` of @svenullrich's `TwoLevelConvex.E_nonneg`. -/
theorem one_weak_sign {K S L : ℕ} {Y F : ℕ → ℤ}
    (hKS : K + 3 ≤ S) (hS2 : S < 2 * K) (hcop : Nat.Coprime S K)
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r)
    (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hDne : ∀ r < K, TwoLevelConvex.D Y r ≠ 0) (hDL : ∀ r < K, |TwoLevelConvex.D Y r| < 3 ^ L)
    (hsp : ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K) :
    (∀ j < K, 0 ≤ TwoLevelConvex.E Y j) ∨ (∀ j < K, TwoLevelConvex.E Y j ≤ 0) := by
  have hK : 0 < K := by omega
  have hDne' : ∀ r < K, dif Y r ≠ 0 := hDne
  have hDL' : ∀ r < K, |dif Y r| < 3 ^ L := hDL
  have hall := rec_all hK hYd hFd hrec
  have hD := dif_rec hall
  have hE := dif_rec hD
  have hG := sm_rec hE
  have hDd := dif_dbl hYd
  have hEd := dif_dbl hDd
  have hGd := sm_dbl hEd
  have hL : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · exfalso
      have h1 := hDL' 0 hK
      rw [h, pow_zero] at h1
      have h2 := abs_lt.mp h1
      exact hDne' 0 hK (by omega)
    · exact h
  have hEB : dif (dif Y) (S - K) ≠ 0 :=
    e_ne_of_chain (c0 := 0) (by omega) hF hDd hD hEd hE hL (Or.inl rfl) hsp
      (by rw [zero_add, Nat.mod_eq_sub_mod (show K ≤ S by omega),
        Nat.mod_eq_of_lt (show S - K < K by omega)])
      (hDne' _ (by omega)) (hDL' _ (by omega))
  have hEB3 : dif (dif Y) (S - K - 3) ≠ 0 :=
    e_ne_of_chain (c0 := K - 3) (by omega) hF hDd hD hEd hE hL (Or.inr (by omega)) hsp
      ((tr_wrap (K := K) (S := S) (r := K - 3) (by omega) (by omega)).trans (by omega))
      (hDne' _ (by omega)) (hDL' _ (by omega))
  by_cases hpos : ∃ a < K, 0 < dif (dif Y) a
  · by_cases hneg : ∃ c < K, dif (dif Y) c < 0
    · exfalso
      obtain ⟨a, ha, hEa⟩ := hpos
      obtain ⟨c, hc, hEc⟩ := hneg
      obtain ⟨hm1, hb1⟩ := pos_end hKS hS2 hcop hFd hF hEd hE ha hc hEa hEc
      obtain ⟨hm2, hb2⟩ := neg_end hKS hS2 hcop hFd hF hEd hE ha hc hEa hEc
      have hG2 : sm (dif (dif Y)) (K - 2) = 0 := by
        show dif (dif Y) (K - 2 + 1) + dif (dif Y) (K - 2) = 0
        rw [show K - 2 + 1 = K - 1 by omega, hm1, hm2]
        norm_num
      have hGs : sm (dif (dif Y)) (tr K S (K - 1)) ≠ 0 := by
        rw [tr_wrap (show 2 * K ≤ K - 1 + S by omega) (show K - 1 + S < 3 * K by omega),
          show K - 1 + S - 2 * K = S - K - 1 by omega]
        show dif (dif Y) (S - K - 1 + 1) + dif (dif Y) (S - K - 1) ≠ 0
        rw [show S - K - 1 + 1 = S - K by omega, hb1, add_zero]
        exact hEB
      have hG3 : sm (dif (dif Y)) (tr K S (K - 3)) ≠ 0 := by
        rw [tr_wrap (show 2 * K ≤ K - 3 + S by omega) (show K - 3 + S < 3 * K by omega),
          show K - 3 + S - 2 * K = S - K - 3 by omega]
        show dif (dif Y) (S - K - 3 + 1) + dif (dif Y) (S - K - 3) ≠ 0
        rw [show S - K - 3 + 1 = S - K - 2 by omega, hb2, zero_add]
        exact hEB3
      have hsK : tr K S (K - 1) < K := Nat.mod_lt _ hK
      obtain ⟨n, hn⟩ := cyclic hK hcop hsK (show K - 2 < K by omega)
      have hex : ∃ n, (tr K S)^[n] (tr K S (K - 1)) = K - 2 := ⟨n, hn⟩
      have hmin : ∀ i < Nat.find hex, (tr K S)^[i] (tr K S (K - 1)) + 2 ≠ K := by
        intro i hi heq
        exact Nat.find_min hex hi (by omega)
      have hfin := g_along hK hF hGd hG hG3 hGs hsK hGs (Nat.find hex) hmin
      rw [Nat.find_spec hex] at hfin
      exact hfin hG2
    · left
      intro j hj
      have h := hneg
      simp only [not_exists, not_and, not_lt] at h
      exact h j hj
  · right
    intro j hj
    have h := hpos
    simp only [not_exists, not_and, not_lt] at h
    exact h j hj

/-- **Convexity across ranks for two-level cycles**: `E ≥ 0` on every rank and
`0 < D_0 ≤ D_j ≤ 2 D_0` for `j ≤ K` (part 29 §2, with `Y_0 > 0`), from `one_weak_sign` and
@svenullrich's `TwoLevelConvex.D_bounds`. Numeric hypotheses as in `one_weak_sign`. -/
theorem two_level_convexity {K S L : ℕ} {Y F : ℕ → ℤ}
    (hKS : K + 3 ≤ S) (hS2 : S < 2 * K) (hcop : Nat.Coprime S K)
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r)
    (hF : ∀ r < K, F r = 1 ∨ F r = 2) (hY0 : 0 < Y 0)
    (hDne : ∀ r < K, TwoLevelConvex.D Y r ≠ 0) (hDL : ∀ r < K, |TwoLevelConvex.D Y r| < 3 ^ L)
    (hsp : ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K) :
    (∀ j < K, 0 ≤ TwoLevelConvex.E Y j) ∧ 0 < TwoLevelConvex.D Y 0 ∧
      ∀ j ≤ K, TwoLevelConvex.D Y 0 ≤ TwoLevelConvex.D Y j ∧
        TwoLevelConvex.D Y j ≤ 2 * TwoLevelConvex.D Y 0 := by
  have hK : 0 < K := by omega
  have hs := one_weak_sign hKS hS2 hcop hYd hFd hrec hF hDne hDL hsp
  exact ⟨TwoLevelConvex.E_nonneg hK hYd hY0 hs, TwoLevelConvex.D_bounds hK hYd hY0 hs⟩

end CollatzConjecture.TwoLevelOneSign
