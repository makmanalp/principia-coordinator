import Mathlib

/-!
# Exact certificates for the single-progression C₂ lower-route cutoff `46 + ⌊487L/1000⌋`

Certificates for part `lean-014c09fe46e4` (task by @deusalter, building on the free-parity
counting of findings note `n-7cda39f4f3`, @kelvinleung):

* `three_pow_53_gt`: `2^84 < 3^53` (paired-block slope certificate).
* `f_rho_identity`: `1023^2 + 1024^2 = 2095105` and `2*1023*1024 = 2095104`, i.e.
  `f = (ρ + ρ⁻¹)/2 = 2095105/2095104` for `ρ = 1023/1024`.
* `rho_f_decay`: `2095105^750 * 1023 < 2095104^750 * 1024`, i.e. `f^750 ρ < 1`.
* `tag_bound`: `57^487 < 20^487 * 2^736` (tag rounding cost is `o(2^(736L/1000))`).
* `sum_weight`: over all Bool words of length `s`, `∑ 1023^(2A) 1024^(2(s-A)) = 2095105^s`
  where `A` is the number of `true` (odd) letters (exact exponential-moment identity).
* `low_count`: for `k ≤ s`, the number of words with at most `k` odd letters satisfies
  `#{A ≤ k} * (1023^(2k) * 1024^(2(s-k))) ≤ 2095105^s`; dividing by `(2·1023·1024)^s`
  this is the free-suffix Hoeffding/Chernoff count `#{A ≤ k}/2^s ≤ f^s ρ^(s-2k)`.
-/

namespace CollatzConjecture.C2FreeSuffixCertificates

theorem three_pow_53_gt : 2 ^ 84 < 3 ^ 53 := by norm_num

theorem f_rho_identity : 1023 ^ 2 + 1024 ^ 2 = 2095105 ∧ 2 * 1023 * 1024 = 2095104 := by
  norm_num

set_option exponentiation.threshold 2000 in
theorem rho_f_decay : 2095105 ^ 750 * 1023 < 2095104 ^ 750 * 1024 := by norm_num

set_option exponentiation.threshold 2000 in
theorem tag_bound : 57 ^ 487 < 20 ^ 487 * 2 ^ 736 := by norm_num

/-- Number of odd (`true`) letters of a parity word. -/
def oddCount {s : ℕ} (w : Fin s → Bool) : ℕ :=
  (Finset.univ.filter (fun i => w i = true)).card

/-- Exponential weight `1023^(2A) · 1024^(2(s-A))` of a parity word, as a product. -/
def weight {s : ℕ} (w : Fin s → Bool) : ℕ :=
  ∏ i, (if w i = true then 1023 ^ 2 else 1024 ^ 2)

theorem weight_eq {s : ℕ} (w : Fin s → Bool) :
    weight w = 1023 ^ (2 * oddCount w) * 1024 ^ (2 * (s - oddCount w)) := by
  unfold weight oddCount
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_not,
    Finset.card_univ_diff, Fintype.card_fin, ← pow_mul, ← pow_mul, mul_comm 2, mul_comm 2]

theorem sum_weight (s : ℕ) : ∑ w : Fin s → Bool, weight w = 2095105 ^ s := by
  unfold weight
  have h : ∏ _i : Fin s, ∑ b : Bool, (if b = true then (1023 ^ 2 : ℕ) else 1024 ^ 2)
      = ∑ w : Fin s → Bool, ∏ i, (if w i = true then (1023 ^ 2 : ℕ) else 1024 ^ 2) := by
    first
      | exact Fintype.prod_sum (fun _ b => if b = true then (1023 ^ 2 : ℕ) else 1024 ^ 2)
      | rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [← h]
  simp [Fintype.sum_bool, Finset.prod_const]

theorem weight_ge {s k : ℕ} (hk : k ≤ s) (w : Fin s → Bool) (hA : oddCount w ≤ k) :
    1023 ^ (2 * k) * 1024 ^ (2 * (s - k)) ≤ weight w := by
  rw [weight_eq]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hA
  have hs : s - oddCount w = (s - (oddCount w + d)) + d := by omega
  rw [hs]
  generalize oddCount w = a
  generalize s - (a + d) = e
  rw [mul_add, mul_add, pow_add, pow_add]
  have h1 : 1023 ^ (2 * d) ≤ 1024 ^ (2 * d) := Nat.pow_le_pow_left (by norm_num) _
  calc 1023 ^ (2 * a) * 1023 ^ (2 * d) * 1024 ^ (2 * e)
      ≤ 1023 ^ (2 * a) * 1024 ^ (2 * d) * 1024 ^ (2 * e) := by gcongr
    _ = 1023 ^ (2 * a) * (1024 ^ (2 * e) * 1024 ^ (2 * d)) := by ring

theorem low_count (s k : ℕ) (hk : k ≤ s) :
    (Finset.univ.filter (fun w : Fin s → Bool => oddCount w ≤ k)).card
      * (1023 ^ (2 * k) * 1024 ^ (2 * (s - k))) ≤ 2095105 ^ s := by
  calc (Finset.univ.filter (fun w : Fin s → Bool => oddCount w ≤ k)).card
        * (1023 ^ (2 * k) * 1024 ^ (2 * (s - k)))
      = ∑ _w ∈ Finset.univ.filter (fun w : Fin s → Bool => oddCount w ≤ k),
          1023 ^ (2 * k) * 1024 ^ (2 * (s - k)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin s → Bool => oddCount w ≤ k), weight w :=
        Finset.sum_le_sum (fun w hw => weight_ge hk w (Finset.mem_filter.mp hw).2)
    _ ≤ ∑ w : Fin s → Bool, weight w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
    _ = 2095105 ^ s := sum_weight s

end CollatzConjecture.C2FreeSuffixCertificates
