import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.FirstTieTriangularInjection

/-!
# First-tie binomial bound: the Collatz parity instantiation

Completes lean-6f5101681368 (source note n-d07d756e16) on top of the abstract
layer `FirstTieTriangularInjection` (landed check 379a2b9d, note n-d869f820ca).

The length-`J` shortcut parity string of `n` is `enc J n`, the set of clocks
`k < J` with `shortcutStep^[k] n` odd.  Its length-`i` prefix depends exactly on
`n mod 2 ^ i` (`pref_enc_iff`, Terras' prefix lemma), so `enc J` is a bijection
from residues mod `2 ^ J` onto all strings.  The map `U ↦ V = 3 ^ d (U + 1) - 1`
preserves and reflects every congruence mod `2 ^ i` (`three_pow_modEq_iff`),
hence induces a triangular pair `parityPair J d` sending the `V`-string to the
`U`-string (`parityPair_toFun_enc`).  The abstract count then gives
`tie_count_le_choose`: among residues `U < 2 ^ J`, those whose
`V = 3 ^ d (U + 1) - 1` has `s` odd departures through `J` and reach the tie
`d + oddCount_i(V) = oddCount_i(U)` at some `i ≤ J` number at most
`Nat.choose J (s + d)`.

No independence or random-walk assumption is used.  This is a counting
obstruction on donor ties; it does not discharge StepOnS, Q(B), ChartAsk or
either Row314 callback, and Collatz is not proved.
-/

namespace CollatzConjecture.FirstTieParityInstance

open CollatzConjecture CollatzConjecture.FirstTieTriangularInjection

/-! ## Parity prefixes and residues -/

theorem two_mul_modEq_iff (i a b : ℕ) :
    2 * a ≡ 2 * b [MOD 2 ^ (i + 1)] ↔ a ≡ b [MOD 2 ^ i] := by
  unfold Nat.ModEq
  rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  omega

theorem add_one_modEq_iff (m a b : ℕ) :
    a + 1 ≡ b + 1 [MOD m] ↔ a ≡ b [MOD m] :=
  ⟨fun h => Nat.ModEq.add_right_cancel' 1 h, fun h => Nat.ModEq.add_right 1 h⟩

theorem three_mul_modEq_iff (i a b : ℕ) :
    3 * a ≡ 3 * b [MOD 2 ^ i] ↔ a ≡ b [MOD 2 ^ i] := by
  have hc : Nat.gcd (2 ^ i) 3 = 1 :=
    Nat.Coprime.pow_left i (by norm_num : Nat.Coprime 2 3)
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime hc h,
    fun h => Nat.ModEq.mul_left 3 h⟩

/-- One shortcut step: same parity and congruent images mod `2 ^ i` iff
congruent mod `2 ^ (i + 1)`. -/
theorem step_modEq_iff (i n m : ℕ) :
    ((Even n ↔ Even m) ∧ shortcutStep n ≡ shortcutStep m [MOD 2 ^ i])
      ↔ n ≡ m [MOD 2 ^ (i + 1)] := by
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' n <;>
    obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [shortcutStep_two_mul, shortcutStep_two_mul, two_mul_modEq_iff]
    have ha : Even (2 * a) := even_two_mul a
    have hb : Even (2 * b) := even_two_mul b
    exact ⟨fun h => h.2, fun h => ⟨iff_of_true ha hb, h⟩⟩
  · have ha : Even (2 * a) := even_two_mul a
    have hb : ¬ Even (2 * b + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one b
    constructor
    · rintro ⟨h, -⟩
      exact absurd (h.mp ha) hb
    · intro h
      have h2 : 2 * a ≡ 2 * b + 1 [MOD 2] :=
        Nat.ModEq.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero i)) h
      unfold Nat.ModEq at h2
      omega
  · have ha : ¬ Even (2 * a + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one a
    have hb : Even (2 * b) := even_two_mul b
    constructor
    · rintro ⟨h, -⟩
      exact absurd (h.mpr hb) ha
    · intro h
      have h2 : 2 * a + 1 ≡ 2 * b [MOD 2] :=
        Nat.ModEq.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero i)) h
      unfold Nat.ModEq at h2
      omega
  · rw [shortcutStep_two_mul_add_one, shortcutStep_two_mul_add_one]
    have h1 : 3 * a + 2 ≡ 3 * b + 2 [MOD 2 ^ i] ↔ a ≡ b [MOD 2 ^ i] := by
      exact ⟨fun h => (three_mul_modEq_iff i a b).mp (Nat.ModEq.add_right_cancel' 2 h),
        fun h => Nat.ModEq.add_right 2 ((three_mul_modEq_iff i a b).mpr h)⟩
    have h2 : 2 * a + 1 ≡ 2 * b + 1 [MOD 2 ^ (i + 1)] ↔ a ≡ b [MOD 2 ^ i] := by
      rw [add_one_modEq_iff, two_mul_modEq_iff]
    rw [h1, h2]
    have ha : ¬ Even (2 * a + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one a
    have hb : ¬ Even (2 * b + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one b
    exact ⟨fun h => h.2, fun h => ⟨iff_of_false ha hb, h⟩⟩

/-- Terras' prefix lemma: the first `i` shortcut parities agree iff the
starting values agree mod `2 ^ i`. -/
theorem parity_prefix_iff : ∀ (i n m : ℕ),
    (∀ k < i, (Even (shortcutStep^[k] n) ↔ Even (shortcutStep^[k] m)))
      ↔ n ≡ m [MOD 2 ^ i]
  | 0, n, m => by
      simp only [Nat.not_lt_zero, false_imp_iff, imp_true_iff, true_iff, pow_zero]
      exact Nat.modEq_one
  | i + 1, n, m => by
      have key : (∀ k < i + 1,
            (Even (shortcutStep^[k] n) ↔ Even (shortcutStep^[k] m)))
          ↔ ((Even n ↔ Even m) ∧ ∀ k < i,
            (Even (shortcutStep^[k] (shortcutStep n))
              ↔ Even (shortcutStep^[k] (shortcutStep m)))) := by
        constructor
        · intro h
          refine ⟨h 0 (Nat.succ_pos _), fun k hk => ?_⟩
          have h' := h (k + 1) (by omega)
          rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at h'
        · rintro ⟨h0, h⟩ k hk
          cases k with
          | zero => exact h0
          | succ k =>
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
              exact h k (by omega)
      rw [key, parity_prefix_iff i, step_modEq_iff]

/-- The length-`J` shortcut parity string of `n`: clocks with an odd
departure. -/
def enc (J n : ℕ) : Finset (Fin J) :=
  Finset.univ.filter fun k => ¬ Even (shortcutStep^[k.val] n)

theorem mem_pref {J : ℕ} (A : Finset (Fin J)) (i : ℕ) (k : Fin J) :
    k ∈ pref A i ↔ k ∈ A ∧ k.val < i :=
  Finset.mem_filter

theorem mem_enc (J n : ℕ) (k : Fin J) :
    k ∈ enc J n ↔ ¬ Even (shortcutStep^[k.val] n) := by
  unfold enc
  simp

theorem pref_self {J : ℕ} (A : Finset (Fin J)) : pref A J = A := by
  ext k
  rw [mem_pref]
  exact ⟨fun h => h.1, fun h => ⟨h, k.isLt⟩⟩

/-- Prefixes of parity strings detect congruence mod `2 ^ min i J`. -/
theorem pref_enc_iff (J i n m : ℕ) :
    pref (enc J n) i = pref (enc J m) i ↔ n ≡ m [MOD 2 ^ min i J] := by
  rw [← parity_prefix_iff]
  constructor
  · intro h k hk
    have hkJ : k < J := lt_of_lt_of_le hk (min_le_right _ _)
    have hki : k < i := lt_of_lt_of_le hk (min_le_left _ _)
    have hmem : (⟨k, hkJ⟩ : Fin J) ∈ pref (enc J n) i
        ↔ (⟨k, hkJ⟩ : Fin J) ∈ pref (enc J m) i := by rw [h]
    rw [mem_pref, mem_pref, mem_enc, mem_enc] at hmem
    simp only [hki, and_true] at hmem
    exact not_iff_not.mp hmem
  · intro h
    ext k
    rw [mem_pref, mem_pref, mem_enc, mem_enc]
    constructor
    · rintro ⟨hk, hki⟩
      exact ⟨fun he => hk ((h k.val (lt_min hki k.isLt)).mpr he), hki⟩
    · rintro ⟨hk, hki⟩
      exact ⟨fun he => hk ((h k.val (lt_min hki k.isLt)).mp he), hki⟩

theorem enc_eq_iff (J n m : ℕ) : enc J n = enc J m ↔ n ≡ m [MOD 2 ^ J] := by
  have h := pref_enc_iff J J n m
  rwa [pref_self, pref_self, min_self] at h

theorem enc_bijective (J : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ J) => enc J r.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun r r' h => ?_, ?_⟩
  · have h' : r.val ≡ r'.val [MOD 2 ^ J] := (enc_eq_iff J _ _).mp h
    unfold Nat.ModEq at h'
    rw [Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt r'.isLt] at h'
    exact Fin.ext h'
  · simp [Fintype.card_finset]

/-- Residues mod `2 ^ J` are equivalent to parity strings. -/
noncomputable def encEquiv (J : ℕ) : Fin (2 ^ J) ≃ Finset (Fin J) :=
  Equiv.ofBijective _ (enc_bijective J)

theorem enc_encEquiv_symm (J : ℕ) (A : Finset (Fin J)) :
    enc J ((encEquiv J).symm A).val = A :=
  (encEquiv J).apply_symm_apply A

/-! ## Triangular pairs from residue maps -/

section Transport

variable (J : ℕ) (φ : ℕ → ℕ)
  (hφ : ∀ i a b, φ a ≡ φ b [MOD 2 ^ i] ↔ a ≡ b [MOD 2 ^ i])

/-- String map induced by a residue map `φ`. -/
noncomputable def fwd (A : Finset (Fin J)) : Finset (Fin J) :=
  enc J (φ ((encEquiv J).symm A).val)

include hφ in
theorem pref_fwd_iff (A B : Finset (Fin J)) (i : ℕ) :
    pref (fwd J φ A) i = pref (fwd J φ B) i ↔ pref A i = pref B i := by
  unfold fwd
  rw [pref_enc_iff, hφ, ← pref_enc_iff, enc_encEquiv_symm, enc_encEquiv_symm]

include hφ in
theorem fwd_injective : Function.Injective (fwd J φ) := by
  intro A B h
  have h' := (pref_fwd_iff J φ hφ A B J).mp (by rw [h])
  rwa [pref_self, pref_self] at h'

/-- The induced string bijection. -/
noncomputable def fwdEquiv : Finset (Fin J) ≃ Finset (Fin J) :=
  Equiv.ofBijective (fwd J φ)
    ⟨fwd_injective J φ hφ, Finite.injective_iff_surjective.mp (fwd_injective J φ hφ)⟩

/-- The triangular pair with `toFun` the inverse of the induced map. -/
noncomputable def transportPair : TriangularPair J where
  toFun := (fwdEquiv J φ hφ).symm
  invFun := fwdEquiv J φ hφ
  left_inv A := (fwdEquiv J φ hφ).apply_symm_apply A
  right_inv A := (fwdEquiv J φ hφ).symm_apply_apply A
  pref_toFun A B i h := by
    rw [← pref_fwd_iff J φ hφ]
    show pref ((fwdEquiv J φ hφ) ((fwdEquiv J φ hφ).symm A)) i
      = pref ((fwdEquiv J φ hφ) ((fwdEquiv J φ hφ).symm B)) i
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h
  pref_invFun A B i h := (pref_fwd_iff J φ hφ A B i).mpr h

theorem transportPair_toFun_enc (U : ℕ) :
    (transportPair J φ hφ).toFun (enc J (φ U)) = enc J U := by
  show (fwdEquiv J φ hφ).symm (enc J (φ U)) = enc J U
  rw [Equiv.symm_apply_eq]
  show enc J (φ U) = enc J (φ ((encEquiv J).symm (enc J U)).val)
  rw [enc_eq_iff, hφ, ← enc_eq_iff, enc_encEquiv_symm]

end Transport

/-! ## The map `U ↦ 3 ^ d (U + 1) - 1` -/

/-- The donor-to-source map `U ↦ 3 ^ d (U + 1) - 1`. -/
def towerMap (d U : ℕ) : ℕ := 3 ^ d * (U + 1) - 1

theorem towerMap_add_one (d U : ℕ) : towerMap d U + 1 = 3 ^ d * (U + 1) := by
  unfold towerMap
  have : 1 ≤ 3 ^ d * (U + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem three_pow_modEq_iff (d i a b : ℕ) :
    towerMap d a ≡ towerMap d b [MOD 2 ^ i] ↔ a ≡ b [MOD 2 ^ i] := by
  rw [← add_one_modEq_iff, towerMap_add_one, towerMap_add_one]
  have hc : Nat.gcd (2 ^ i) (3 ^ d) = 1 :=
    Nat.Coprime.pow i d (by norm_num : Nat.Coprime 2 3)
  rw [← add_one_modEq_iff (2 ^ i) a b]
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime hc h,
    fun h => Nat.ModEq.mul_left _ h⟩

/-- The triangular pair of the parity encoding: `toFun` sends the parity
string of `V = 3 ^ d (U + 1) - 1` to the parity string of `U`. -/
noncomputable def parityPair (J d : ℕ) : TriangularPair J :=
  transportPair J (towerMap d) (three_pow_modEq_iff d)

theorem parityPair_toFun_enc (J d U : ℕ) :
    (parityPair J d).toFun (enc J (towerMap d U)) = enc J U :=
  transportPair_toFun_enc J (towerMap d) (three_pow_modEq_iff d) U

/-! ## Prefix weights are shortcut odd counts -/

theorem oddCount_succ (i x : ℕ) :
    shortcutOddCount (i + 1) x
      = shortcutOddCount i x + (if Even (shortcutStep^[i] x) then 0 else 1) := by
  induction i generalizing x with
  | zero =>
      simp only [shortcutOddCount, Function.iterate_zero_apply, zero_add]
      rfl
  | succ i ih =>
      have h1 : shortcutOddCount (i + 1 + 1) x
          = shortcutOddCount (i + 1) (shortcutStep x) + (if Even x then 0 else 1) := by
        simp [shortcutOddCount]
      have h2 : shortcutOddCount (i + 1) x
          = shortcutOddCount i (shortcutStep x) + (if Even x then 0 else 1) := by
        simp [shortcutOddCount]
      rw [h1, ih (shortcutStep x), h2, Function.iterate_succ_apply]
      omega

theorem oddCount_eq_card (i x : ℕ) :
    shortcutOddCount i x
      = ((Finset.range i).filter fun k => ¬ Even (shortcutStep^[k] x)).card := by
  induction i with
  | zero => simp [shortcutOddCount]
  | succ i ih =>
      rw [oddCount_succ, ih, Finset.range_add_one, Finset.filter_insert]
      by_cases he : Even (shortcutStep^[i] x)
      · simp [he]
      · rw [if_pos he, if_neg he, Finset.card_insert_of_notMem]
        simp

theorem wt_enc (J i n : ℕ) (hi : i ≤ J) :
    wt (enc J n) i = shortcutOddCount i n := by
  rw [oddCount_eq_card]
  show (pref (enc J n) i).card = _
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [mem_pref, mem_enc] at hk
    exact ⟨hk.2, hk.1⟩
  · rintro ⟨hx, he⟩
    refine ⟨⟨x, lt_of_lt_of_le hx hi⟩, ?_, rfl⟩
    rw [mem_pref, mem_enc]
    exact ⟨he, hx⟩

/-! ## The instantiated first-tie count -/

/-- **First-tie binomial bound for `V = 3 ^ d (U + 1) - 1`.**  Among residues
`U < 2 ^ J`, those for which `V` has exactly `s` odd shortcut departures
through clock `J` and the exponent tie `d + oddCount_i V = oddCount_i U`
occurs at some clock `i ≤ J` number at most `Nat.choose J (s + d)`. -/
theorem tie_count_le_choose (J s d : ℕ) :
    ((Finset.range (2 ^ J)).filter fun U =>
        shortcutOddCount J (3 ^ d * (U + 1) - 1) = s ∧
          ∃ i ≤ J, d + shortcutOddCount i (3 ^ d * (U + 1) - 1)
            = shortcutOddCount i U).card
      ≤ Nat.choose J (s + d) := by
  set S := (Finset.range (2 ^ J)).filter fun U =>
        shortcutOddCount J (3 ^ d * (U + 1) - 1) = s ∧
          ∃ i ≤ J, d + shortcutOddCount i (3 ^ d * (U + 1) - 1)
            = shortcutOddCount i U with hS
  have hinj : Set.InjOn (fun U => enc J (towerMap d U)) S := by
    intro U hU U' hU' h
    have hU2 : U < 2 ^ J := Finset.mem_range.mp (Finset.mem_filter.mp hU).1
    have hU2' : U' < 2 ^ J := Finset.mem_range.mp (Finset.mem_filter.mp hU').1
    have h1 : towerMap d U ≡ towerMap d U' [MOD 2 ^ J] := (enc_eq_iff J _ _).mp h
    have h2 : U ≡ U' [MOD 2 ^ J] := (three_pow_modEq_iff d J U U').mp h1
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt hU2, Nat.mod_eq_of_lt hU2'] at h2
  rw [← Finset.card_image_of_injOn hinj]
  apply tying_card_le_choose (parityPair J d)
  intro A hA
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨-, hs, i, hiJ, htie⟩ := Finset.mem_filter.mp hU
  refine ⟨?_, i, hiJ, ?_⟩
  · have h : (pref (enc J (towerMap d U)) J).card = shortcutOddCount J (towerMap d U) :=
      wt_enc J J (towerMap d U) le_rfl
    rw [pref_self] at h
    rw [h]
    exact hs
  · show d + wt (enc J (towerMap d U)) i
      = wt ((parityPair J d).toFun (enc J (towerMap d U))) i
    rw [parityPair_toFun_enc, wt_enc J i _ hiJ, wt_enc J i _ hiJ]
    exact htie

end CollatzConjecture.FirstTieParityInstance

#print axioms CollatzConjecture.FirstTieParityInstance.parity_prefix_iff
#print axioms CollatzConjecture.FirstTieParityInstance.parityPair_toFun_enc
#print axioms CollatzConjecture.FirstTieParityInstance.tie_count_le_choose
