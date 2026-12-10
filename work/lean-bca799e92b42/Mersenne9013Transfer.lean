import Mathlib
import Collatz.Community.Ledger.Mersenne9013Constants

/-!
# Exact t-count transfer on the 9013 cylinder (n-c0bca94b4a)

For `J = 1238169 + 3188646 t` put `X t = 2^(J+1)`.  We prove that the parameter `t mod 3^m`
parametrizes the cylinder `C : X ≡ 3378688 mod 3^14` *exactly and uniformly* at ternary
precision `14 + m`:

* `X_periodic`: `X t mod 3^(14+m)` depends only on `t mod 3^m`;
* `X_injOn`: `t ↦ X t mod 3^(14+m)` is injective on `t < 3^m`;
* `count_transfer`: for EVERY predicate `P` on residues, the number of `t < 3^m` with
  `P (X t mod 3^(14+m))` equals the number of residues `x < 3^(14+m)` in `C` with `P x`;
* `count_periodic`: on `t < k·3^m` that count is multiplied by `k` (exact natural density);
* `counting_form`: the counting form of the 0.265 obstruction, with the two paper inputs
  (gate mass `≤ 216 F` and terminal mass `≤ (144/196609)^2 F` on `C` at precision `14+m`,
  and `F ≤ 0.001224898`) as explicit hypotheses on ARBITRARY predicates `Gate`, `Term`.

The word-to-congruence semantics (which residues a fixed H/O/D/I word makes a possible lower
`G` endpoint or a terminal below `B/196609`) and the measure bounds themselves are NOT
formalized here; they enter only through `Gate`, `Term` and the two mass hypotheses.
The core is the lifting-the-exponent identity `v₃((2^3188646)^d - 1) = 14 + v₃(d)`
(`val_pow`, from Mathlib's `Nat.multiplicity_pow_sub_pow`).
-/

namespace CollatzConjecture.Mersenne9013Transfer

open Mersenne9013Constants Finset

/-- `X t = 2^(J+1)` with `J = 1238169 + 3188646 t`. -/
def X (t : ℕ) : ℕ := 2 ^ (1238169 + 3188646 * t + 1)

/-- The cylinder `C` at precision `14+m`: residues `x < 3^(14+m)` with `x ≡ 3378688 mod 3^14`. -/
def cyl (m : ℕ) : Finset ℕ := (range (3 ^ (14 + m))).filter (fun x => x % 3 ^ 14 = 3378688)

/-- The period base `Y = 2^3188646`; `X (t+1) = X t * Y`. -/
def Y : ℕ := 2 ^ 3188646

theorem X_eq (t : ℕ) : X t = 2 ^ 1238170 * Y ^ t := by
  unfold X Y
  rw [show 1238169 + 3188646 * t + 1 = 1238170 + 3188646 * t by omega, pow_add, pow_mul]

theorem X_cyl (t : ℕ) : X t % 3 ^ 14 = 3378688 := cylinder t

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem Y_mod14 : Y % 3 ^ 14 = 1 := by unfold Y; exact pow_period
theorem Y_mod15 : Y % 3 ^ 15 ≠ 1 := by unfold Y; exact val_exact

theorem Y_ge : 1 < Y := by
  have h1 := Y_mod14
  have h2 := Y_mod15
  generalize Y = y at h1 h2 ⊢
  rcases Nat.lt_or_ge 1 y with h | h
  · exact h
  · interval_cases y <;> simp_all

theorem Y_sub_dvd : 3 ^ 14 ∣ Y - 1 ∧ ¬ 3 ^ 15 ∣ Y - 1 := by
  have h1 := Y_mod14
  have h2 := Y_mod15
  have hy := Y_ge
  generalize Y = y at h1 h2 hy ⊢
  constructor
  · have : 1 ≡ y [MOD 3 ^ 14] := by
      unfold Nat.ModEq; rw [h1]; norm_num
    exact (Nat.modEq_iff_dvd' hy.le).mp this
  · intro h
    have : 1 ≡ y [MOD 3 ^ 15] := (Nat.modEq_iff_dvd' hy.le).mpr h
    apply h2
    unfold Nat.ModEq at this
    rw [← this]; norm_num

/-- `v₃(Y - 1) = 14` (Mathlib's `multiplicity`, the former `padicValNat`). -/
theorem val_base : multiplicity 3 (Y - 1) = 14 := by
  have hy := Y_ge
  have hne : Y - 1 ≠ 0 := by omega
  have a := (multiplicity_dvd_iff_le hne).mp Y_sub_dvd.1
  have b : ¬ 15 ≤ multiplicity 3 (Y - 1) :=
    fun h => Y_sub_dvd.2 ((multiplicity_dvd_iff_le hne).mpr h)
  omega

theorem three_dvd_Y_sub : 3 ∣ Y - 1 :=
  dvd_trans (by norm_num : 3 ∣ 3 ^ 14) Y_sub_dvd.1

theorem not_three_dvd_Y : ¬ 3 ∣ Y := by
  intro h
  have h1 := three_dvd_Y_sub
  have hy := Y_ge
  have : 3 ∣ Y - (Y - 1) := Nat.dvd_sub h h1
  rw [show Y - (Y - 1) = 1 by omega] at this
  norm_num at this

/-- Lifting the exponent: `v₃(Y^d - 1) = 14 + v₃(d)` for `d ≠ 0`. -/
theorem val_pow (d : ℕ) (hd : d ≠ 0) :
    multiplicity 3 (Y ^ d - 1) = 14 + multiplicity 3 d := by
  have h := Nat.multiplicity_pow_sub_pow (p := 3) (x := Y) (y := 1) ⟨1, rfl⟩ Y_ge
    three_dvd_Y_sub not_three_dvd_Y hd
  rw [one_pow, val_base] at h
  exact h

theorem Y_pow_sub_ne {d : ℕ} (hd : d ≠ 0) : Y ^ d - 1 ≠ 0 := by
  have := Nat.one_lt_pow hd Y_ge
  omega

/-- `y^d ≡ 1 mod 3^(14+m)` whenever `3^m ∣ d`. -/
theorem pow_modEq_one {m d : ℕ} (h : 3 ^ m ∣ d) :
    Y ^ d ≡ 1 [MOD 3 ^ (14 + m)] := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Nat.ModEq]
  have hv := val_pow d hd.ne'
  have hm : m ≤ multiplicity 3 d := (multiplicity_dvd_iff_le hd.ne').mp h
  have hpos : 1 ≤ Y ^ d := Nat.one_le_pow _ _ (by have := Y_ge; omega)
  have hne : Y ^ d - 1 ≠ 0 := Y_pow_sub_ne (by omega)
  have : 3 ^ (14 + m) ∣ Y ^ d - 1 :=
    (multiplicity_dvd_iff_le hne).mpr (by omega)
  exact ((Nat.modEq_iff_dvd' hpos).mpr this).symm

/-- Conversely `3^(14+m) ∣ y^d - 1` with `d ≠ 0` forces `3^m ∣ d`. -/
theorem dvd_of_pow_dvd {m d : ℕ} (hd : d ≠ 0)
    (h : 3 ^ (14 + m) ∣ Y ^ d - 1) : 3 ^ m ∣ d := by
  have hv := val_pow d hd
  have hne : Y ^ d - 1 ≠ 0 := Y_pow_sub_ne (by omega)
  have := (multiplicity_dvd_iff_le hne).mp h
  exact (multiplicity_dvd_iff_le hd).mpr (by omega)

/-- `X (t + 3^m k) ≡ X t mod 3^(14+m)`. -/
theorem X_shift (m t k : ℕ) : X (t + 3 ^ m * k) % 3 ^ (14 + m) = X t % 3 ^ (14 + m) := by
  have h := pow_modEq_one (m := m) (d := 3 ^ m * k) (dvd_mul_right _ _)
  have : X (t + 3 ^ m * k) = X t * Y ^ (3 ^ m * k) := by
    rw [X_eq, X_eq, pow_add, mul_assoc]
  rw [this]
  have h' := Nat.ModEq.mul_left (X t) h
  rw [mul_one] at h'
  exact h'

/-- `X t mod 3^(14+m)` depends only on `t mod 3^m`. -/
theorem X_periodic (m t : ℕ) : X t % 3 ^ (14 + m) = X (t % 3 ^ m) % 3 ^ (14 + m) := by
  conv_lhs => rw [← Nat.mod_add_div t (3 ^ m)]
  exact X_shift m (t % 3 ^ m) (t / 3 ^ m)

/-- Injectivity of `t ↦ X t mod 3^(14+m)` on `t < 3^m`. -/
theorem X_inj_lt {m a b : ℕ} (hab : a < b) (hb : b < 3 ^ m) :
    X a % 3 ^ (14 + m) ≠ X b % 3 ^ (14 + m) := by
  intro h
  set d := b - a with hd
  have hd0 : d ≠ 0 := by omega
  have hXb : X b = X a * Y ^ d := by
    rw [X_eq, X_eq, mul_assoc, ← pow_add]; congr 2; omega
  have hpos : 1 ≤ Y ^ d := Nat.one_le_pow _ _ (by have := Y_ge; omega)
  -- 3^(14+m) ∣ X a * (y^d - 1)
  have h1 : 3 ^ (14 + m) ∣ X a * (Y ^ d - 1) := by
    have hle : X a ≤ X b := by rw [hXb]; exact Nat.le_mul_of_pos_right _ hpos
    have : 3 ^ (14 + m) ∣ X b - X a := (Nat.modEq_iff_dvd' hle).mp h
    rw [Nat.mul_sub_one, ← hXb]; exact this
  have hcop : Nat.Coprime (3 ^ (14 + m)) (X a) := by
    unfold X
    exact Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 3 2)
  have h2 := hcop.dvd_of_dvd_mul_left h1
  have h3 := dvd_of_pow_dvd hd0 h2
  have : 3 ^ m ≤ d := Nat.le_of_dvd (by omega) h3
  omega

theorem X_injOn (m : ℕ) :
    Set.InjOn (fun t => X t % 3 ^ (14 + m)) (range (3 ^ m) : Set ℕ) := by
  intro a ha b hb h
  simp only [coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact X_inj_lt hlt hb h
  · exact X_inj_lt hlt ha h.symm

/-- Residues `x < a*b` with `x % a = c` (for `c < a`) number exactly `b`. -/
theorem card_residue (a b c : ℕ) (hc : c < a) :
    ((range (a * b)).filter (fun x => x % a = c)).card = b := by
  have hapos : 0 < a := by omega
  have : (range (a * b)).filter (fun x => x % a = c) = (range b).image (fun k => c + a * k) := by
    ext x
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hx, hxc⟩
      refine ⟨x / a, ?_, ?_⟩
      · exact Nat.div_lt_of_lt_mul hx
      · rw [← hxc]; exact Nat.mod_add_div x a
    · rintro ⟨k, hk, rfl⟩
      constructor
      · have : a * (k + 1) ≤ a * b := Nat.mul_le_mul_left _ hk
        nlinarith
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  rw [this, card_image_of_injective]
  · simp
  · intro k l hkl
    simp only [add_right_inj] at hkl
    exact Nat.eq_of_mul_eq_mul_left hapos hkl

theorem card_cyl (m : ℕ) : (cyl m).card = 3 ^ m := by
  unfold cyl
  rw [pow_add]
  exact card_residue _ _ _ (by norm_num)

/-- The image of `t < 3^m` is exactly the cylinder at precision `14+m`. -/
theorem image_eq_cyl (m : ℕ) :
    (range (3 ^ m)).image (fun t => X t % 3 ^ (14 + m)) = cyl m := by
  apply eq_of_subset_of_card_le
  · intro x hx
    simp only [mem_image, mem_range] at hx
    obtain ⟨t, -, rfl⟩ := hx
    simp only [cyl, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_add_right 14 m)), X_cyl]
  · rw [card_cyl, card_image_of_injOn (X_injOn m), card_range]

/-- **Exact transfer.** For every predicate `P`, the number of `t < 3^m` with
`P (X t mod 3^(14+m))` equals the number of cylinder residues at precision `14+m` with `P`. -/
theorem count_transfer (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range (3 ^ m)).filter (fun t => P (X t % 3 ^ (14 + m)))).card =
      ((cyl m).filter P).card := by
  rw [← image_eq_cyl, filter_image, card_image_of_injOn]
  exact (X_injOn m).mono (coe_subset.mpr (filter_subset _ _))

/-- **Exact natural density.** On `t < k·3^m` the count is `k` times the count on `t < 3^m`. -/
theorem count_periodic (m k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range (k * 3 ^ m)).filter (fun t => P (X t % 3 ^ (14 + m)))).card =
      k * ((range (3 ^ m)).filter (fun t => P (X t % 3 ^ (14 + m)))).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [card_filter, card_filter] at ih ⊢
    rw [show (k + 1) * 3 ^ m = k * 3 ^ m + 3 ^ m by ring, sum_range_add, ih, add_mul, one_mul]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [show k * 3 ^ m + x = x + 3 ^ m * k by ring, X_shift]

/-- **Counting form of the 0.265 obstruction**, conditional on the paper inputs.
`Gate x` / `Term x` stand for "some word of the finite family makes `x` a possible lower `G`
endpoint" / "... an ordinary terminal below `B/196609`", read at precision `14+m`.  The paper
bounds enter as hypotheses: gate residues in `C` number `≤ 216 F 3^m`, terminal residues
`≤ (144/196609)^2 F 3^m`, and `F ≤ 0.001224898`.  Conclusion: fewer than `0.265·3^m`
parameters `t < 3^m` are touched. -/
theorem counting_form (m : ℕ) (Gate Term : ℕ → Prop) [DecidablePred Gate] [DecidablePred Term]
    (F : ℚ) (hF : F ≤ 1224898 / 10 ^ 9)
    (hgate : (((cyl m).filter Gate).card : ℚ) ≤ 216 * F * 3 ^ m)
    (hterm : (((cyl m).filter Term).card : ℚ) ≤ ((144 : ℚ) / 196609) ^ 2 * F * 3 ^ m) :
    ((((range (3 ^ m)).filter
        (fun t => Gate (X t % 3 ^ (14 + m)) ∨ Term (X t % 3 ^ (14 + m)))).card : ℕ) : ℚ) <
      265 / 1000 * 3 ^ m := by
  rw [count_transfer m (fun x => Gate x ∨ Term x), filter_or]
  have hu := card_union_le ((cyl m).filter Gate) ((cyl m).filter Term)
  have hu' : (((cyl m).filter Gate ∪ (cyl m).filter Term).card : ℚ) ≤
      ((cyl m).filter Gate).card + ((cyl m).filter Term).card := by exact_mod_cast hu
  have h3 : (0 : ℚ) < 3 ^ m := by positivity
  have hF0 : F < 1226 / 10 ^ 6 := by linarith
  have hk := union_constant
  -- (216 + M^2) F 3^m < 0.265 * 3^m
  have hF' : (216 + ((144:ℚ)/196609)^2) * F ≤ (216 + ((144:ℚ)/196609)^2) * (1226/10^6) := by
    apply mul_le_mul_of_nonneg_left hF0.le; positivity
  calc (((cyl m).filter Gate ∪ (cyl m).filter Term).card : ℚ)
      ≤ ((cyl m).filter Gate).card + ((cyl m).filter Term).card := hu'
    _ ≤ 216 * F * 3 ^ m + ((144 : ℚ) / 196609) ^ 2 * F * 3 ^ m := add_le_add hgate hterm
    _ = (216 + ((144:ℚ)/196609)^2) * F * 3 ^ m := by ring
    _ < 265 / 1000 * 3 ^ m := by
        apply mul_lt_mul_of_pos_right _ h3
        linarith

/-! ## Exact frequency of one ternary class, and the gate congruence -/

/-- **Exact Haar frequency as a t-count.** For `14 ≤ j ≤ 14+m` and any residue `x0` in the
cylinder, exactly `3^(14+m-j)` parameters `t < 3^m` have `X t ≡ x0 mod 3^j`. -/
theorem count_class (m j x0 : ℕ) (hj1 : 14 ≤ j) (hj2 : j ≤ 14 + m)
    (hx0 : x0 % 3 ^ 14 = 3378688) :
    ((range (3 ^ m)).filter (fun t => X t % 3 ^ j = x0 % 3 ^ j)).card = 3 ^ (14 + m - j) := by
  have hdvd : 3 ^ j ∣ 3 ^ (14 + m) := pow_dvd_pow 3 hj2
  have e1 : (range (3 ^ m)).filter (fun t => X t % 3 ^ j = x0 % 3 ^ j) =
      (range (3 ^ m)).filter (fun t => (X t % 3 ^ (14 + m)) % 3 ^ j = x0 % 3 ^ j) := by
    apply filter_congr
    intro t _
    rw [Nat.mod_mod_of_dvd _ hdvd]
  rw [e1, count_transfer m (fun x => x % 3 ^ j = x0 % 3 ^ j)]
  have e2 : (cyl m).filter (fun x => x % 3 ^ j = x0 % 3 ^ j) =
      (range (3 ^ j * 3 ^ (14 + m - j))).filter (fun x => x % 3 ^ j = x0 % 3 ^ j) := by
    rw [← pow_add, show j + (14 + m - j) = 14 + m by omega]
    ext x
    simp only [cyl, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨hx, -⟩, h⟩; exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩
      refine ⟨⟨hx, ?_⟩, h⟩
      have d14 : 3 ^ 14 ∣ 3 ^ j := pow_dvd_pow 3 hj1
      rw [← Nat.mod_mod_of_dvd x d14, h, Nat.mod_mod_of_dvd _ d14, hx0]
  rw [e2]
  exact card_residue _ _ _ (Nat.mod_lt _ (by positivity))

/-- The note's lower-endpoint test is necessary.  If `3^k c = 2^u x - p` (endpoint of slope
`2^u/3^k` and signed intercept `-p/3^k` at `x`), `x` lies in the cylinder and `c` is admitted
(`c ≡ 1 mod 9`), then `2^u·3378688 - p - 3^k ≡ 0 mod 3^min(14,k+2)`. -/
theorem gate_necessary {u k : ℕ} {p c x : ℤ} (hx : x ≡ 3378688 [ZMOD 3 ^ 14])
    (hc : 3 ^ k * c = 2 ^ u * x - p) (hadm : c ≡ 1 [ZMOD 9]) :
    (3 : ℤ) ^ (min 14 (k + 2)) ∣ 2 ^ u * 3378688 - p - 3 ^ k := by
  have h9 : (3 : ℤ) ^ 2 ∣ c - 1 := by
    rw [show (3 : ℤ) ^ 2 = 9 by norm_num]; exact Int.ModEq.dvd hadm.symm
  have h1 : (3 : ℤ) ^ (k + 2) ∣ 2 ^ u * x - p - 3 ^ k := by
    rw [← hc, show (3 : ℤ) ^ k * c - 3 ^ k = 3 ^ k * (c - 1) by ring, pow_add]
    exact mul_dvd_mul_left _ h9
  have h2 : (3 : ℤ) ^ 14 ∣ 2 ^ u * 3378688 - 2 ^ u * x := by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right (Int.ModEq.dvd hx) _
  have e : (2 : ℤ) ^ u * 3378688 - p - 3 ^ k =
      (2 ^ u * 3378688 - 2 ^ u * x) + (2 ^ u * x - p - 3 ^ k) := by ring
  rw [e]
  exact dvd_add ((pow_dvd_pow 3 (min_le_left _ _)).trans h2)
    ((pow_dvd_pow 3 (min_le_right _ _)).trans h1)

/-- Converse for shallow gates `k + 2 ≤ 14`: the test is then uniform on the whole cylinder. -/
theorem gate_sufficient {u k : ℕ} {p c x : ℤ} (hk : k + 2 ≤ 14) (hx : x ≡ 3378688 [ZMOD 3 ^ 14])
    (hc : 3 ^ k * c = 2 ^ u * x - p) (hg : (3 : ℤ) ^ (k + 2) ∣ 2 ^ u * 3378688 - p - 3 ^ k) :
    c ≡ 1 [ZMOD 9] := by
  have h2 : (3 : ℤ) ^ (k + 2) ∣ 2 ^ u * x - 2 ^ u * 3378688 := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow 3 hk).trans (Int.ModEq.dvd hx.symm)) _
  have h3 : (3 : ℤ) ^ k * 3 ^ 2 ∣ 3 ^ k * (c - 1) := by
    rw [← pow_add, show (3 : ℤ) ^ k * (c - 1) = (2 ^ u * x - 2 ^ u * 3378688) +
      (2 ^ u * 3378688 - p - 3 ^ k) by rw [mul_sub, hc]; ring]
    exact dvd_add h2 hg
  have h4 : (3 : ℤ) ^ 2 ∣ c - 1 := (mul_dvd_mul_iff_left (by positivity)).mp h3
  rw [show (3 : ℤ) ^ 2 = 9 by norm_num] at h4
  exact (Int.modEq_iff_dvd.mpr h4).symm

/-- The one surviving shallow lower endpoint of n-c0bca94b4a (`u = 23`, `k = 10`,
`p = 8802998`, i.e. `r = -8802998/59049`, `s = 2^23/3^10`) passes the test mod `3^12`. -/
theorem shallow_candidate_passes :
    (3 : ℤ) ^ (min 14 (10 + 2)) ∣ 2 ^ 23 * 3378688 - 8802998 - 3 ^ 10 := by norm_num

end CollatzConjecture.Mersenne9013Transfer
