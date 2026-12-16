import Mathlib
import Mathlib.Data.Nat.Size
import Collatz.Community.Ledger.C2LowerArmForced
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-!
# Exact arm coalescence on the C₂ binary class (part think-3c958a140837)

Constructs explicit binary congruence classes inside `B ≡ 1370 (mod 4096)` — both
directly from clock 12 (`r901 mod 2^901`) and strictly extending the 160-clock prefix
of `n-40065a1fe4` (`r2001 mod 2^2001`) — on which:

1. **Exact arm coalescence:** `shortcutStep^[J] B = shortcutStep^[J] (9 * B - 1)`
   identically for every `B ≡ rJ (mod 2^J)`.
2. **Strict prefix floors:** for every `j ≤ J`, `B < 196609 * shortcutStep^[j] B`
   and `4 * B - 1 < shortcutStep^[j] (9 * B - 1)`.
3. **Row-0 liveness implies no forward check:** for every `B ≡ rJ (mod 2^J)` with
   `drops (4 * B - 1) (Nat.size (4 * B - 1)) (4 * B - 1) = false`, both
   `forwardCheck B B = false` and `forwardCheck B (9 * B - 1) = false`.
4. **Arbitrary paired block libraries after coalescence:** once the arms coalesce at
   clock `J`, any binary word `w` (and hence any interchangeable library of rising
   blocks concatenated in any order) is realized identically on both arms with the
   same odd count increment.
-/

namespace CollatzConjecture.C2ArmCoalescence
open Function C2LowerArm

/-- Explicit residue `r901 < 2^901` with `r901 ≡ 1370 (mod 4096)` coalescing `B` and `9B - 1` at clock 901. -/
def r901 : ℕ := 0x1713e8b4530fbe7aa81b25f8ef8d7345776f1cfd37f898a1a59f22af23efe4f7b89a565447b1fa949919a164b0e7e1bed87f9d75681a9bc55569eeca86c18a07bbd5334ac4a274fece68d589751e527a8f1742ffab7d6ff9aaea29a4c7957856eafb8a3b2e63d5efed0c9fb6d111cdf55a

/-- Explicit residue `r2001 < 2^2001` extending the 160-clock prefix of `n-40065a1fe4` and coalescing `B` and `9B - 1` at clock 2001. -/
def r2001 : ℕ := 0x1db09641178265cf3eac1d73934550aba093326338219804ada6cae81991d2c22bcc29eaa63ab447a3d00601380d0670d9819e23fbcfc6e5e4fb629a2e6a8803e33194fa6b6f2b435d88a17153b5b6b6201a2063e4ba8e2e010de26d044ce6825987ba8b428c46b48e202db393fabe3bbe38e9a3081631bc65e41c7b4df935334184a706497eab8592fb64f8ed59a6481844759b50c1eb1b89c0489d5d96c0d278459e272f6384afd6bd6e78cd3ba43f9b158f49d174a38d1221e556f71ba9855ff34268f4a82f69c3649eb7abc37397d2c964fa801e7b417350b47af1d99fb081fa32c844b7753103081c17d0c5e69254f107a51a8fae938c55a

/-- Single-pass checker verifying strict lower and upper floors for `j = 0..J` and
exact coalescence `(x = y ∧ a = b + 2)` at `j = J`. -/
def checkTrace (r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, y, a, b, pow2, pow3a, pow3b =>
      decide (r < 196609 * x) &&
      decide (pow2 < 196609 * pow3a) &&
      decide (4 * r - 1 < y) &&
      decide (4 * pow2 < 9 * pow3b) &&
      decide (x = y) &&
      decide (a = b + 2)
  | n + 1, x, y, a, b, pow2, pow3a, pow3b =>
      decide (r < 196609 * x) &&
      decide (pow2 < 196609 * pow3a) &&
      decide (4 * r - 1 < y) &&
      decide (4 * pow2 < 9 * pow3b) &&
      let x' := shortcutStep x
      let y' := shortcutStep y
      let a' := if x % 2 = 1 then a + 1 else a
      let b' := if y % 2 = 1 then b + 1 else b
      let pow3a' := if x % 2 = 1 then 3 * pow3a else pow3a
      let pow3b' := if y % 2 = 1 then 3 * pow3b else pow3b
      checkTrace r n x' y' a' b' (2 * pow2) pow3a' pow3b'

theorem oc_add (m n x : ℕ) : oc (m + n) x = oc m x + oc n (shortcutStep^[m] x) := by
  induction m generalizing x with
  | zero => simp [oc]
  | succ m ih =>
    rw [Nat.succ_add, oc, iterate_succ_apply, ih, oc]
    omega

theorem oc_shift (n : ℕ) : ∀ x k : ℕ, oc n (x + 2 ^ n * k) = oc n x := by
  induction n with
  | zero => intro x k; simp [oc]
  | succ n ih =>
    intro x k
    rw [oc, oc, step_shift, ih]
    have hp : (x + 2 ^ (n + 1) * k) % 2 = x % 2 := by
      have : 2 ^ (n + 1) * k = 2 * (2 ^ n * k) := by ring
      rw [this]; omega
    rw [hp]

theorem checkTrace_sound (r : ℕ) :
    ∀ n x y a b pow2 pow3a pow3b,
      checkTrace r n x y a b pow2 pow3a pow3b = true →
      pow3a = 3 ^ a → pow3b = 3 ^ b →
      (∀ j ≤ n,
        r < 196609 * shortcutStep^[j] x ∧
        pow2 * 2 ^ j < 196609 * 3 ^ (a + oc j x) ∧
        4 * r - 1 < shortcutStep^[j] y ∧
        4 * (pow2 * 2 ^ j) < 9 * 3 ^ (b + oc j y)) ∧
      shortcutStep^[n] x = shortcutStep^[n] y ∧
      a + oc n x = b + oc n y + 2
  | 0, x, y, a, b, pow2, pow3a, pow3b, h, h3a, h3b => by
    simp only [checkTrace, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨?_, h5, by simpa [oc] using h6⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    subst h3a; subst h3b
    simpa [oc] using ⟨h1, h2, h3, h4⟩
  | n + 1, x, y, a, b, pow2, pow3a, pow3b, h, h3a, h3b => by
    simp only [checkTrace, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hrec⟩
    have h3a' : (if x % 2 = 1 then 3 * pow3a else pow3a) =
        3 ^ (if x % 2 = 1 then a + 1 else a) := by
      split_ifs <;> simp [h3a, pow_succ, Nat.mul_comm]
    have h3b' : (if y % 2 = 1 then 3 * pow3b else pow3b) =
        3 ^ (if y % 2 = 1 then b + 1 else b) := by
      split_ifs <;> simp [h3b, pow_succ, Nat.mul_comm]
    obtain ⟨hstep, hcoal, hoc⟩ := checkTrace_sound r n _ _ _ _ _ _ _ hrec h3a' h3b'
    have h_a_eq : ∀ j, (if x % 2 = 1 then a + 1 else a) + oc j (shortcutStep x) =
        a + oc (j + 1) x := by
      intro j; simp only [oc]; split_ifs <;> omega
    have h_b_eq : ∀ j, (if y % 2 = 1 then b + 1 else b) + oc j (shortcutStep y) =
        b + oc (j + 1) y := by
      intro j; simp only [oc]; split_ifs <;> omega
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        subst h3a; subst h3b
        simpa [oc] using ⟨h1, h2, h3, h4⟩
      | succ j =>
        obtain ⟨s1, s2, s3, s4⟩ := hstep j (by omega)
        rw [iterate_succ_apply, iterate_succ_apply]
        rw [h_a_eq j] at s2
        rw [h_b_eq j] at s4
        have ep : 2 * pow2 * 2 ^ j = pow2 * 2 ^ (j + 1) := by ring
        rw [ep] at s2 s4
        exact ⟨s1, s2, s3, s4⟩
    · rw [iterate_succ_apply, iterate_succ_apply]; exact hcoal
    · rw [← h_a_eq n, ← h_b_eq n]; exact hoc

theorem check_r901 : checkTrace r901 901 r901 (9 * r901 - 1) 0 0 1 1 1 = true := by
  decide +kernel

theorem check_r2001 : checkTrace r2001 2001 r2001 (9 * r2001 - 1) 0 0 1 1 1 = true := by
  decide +kernel

theorem r901_mod_4096 : r901 % 4096 = 1370 := by decide +kernel

theorem r2001_mod_prefix160 :
    r2001 % 2 ^ 160 = 474207271444895518937225504814470172282694714714 := by
  decide +kernel

/-- General coalescence and prefix-floor theorem from a verified trace. -/
theorem coalesce_of_trace {r J : ℕ} (hr : 1 ≤ r)
    (ht : checkTrace r J r (9 * r - 1) 0 0 1 1 1 = true)
    (B : ℕ) (hB : B % 2 ^ J = r) :
    shortcutStep^[J] B = shortcutStep^[J] (9 * B - 1) ∧
    oc J B = oc J (9 * B - 1) + 2 ∧
    (∀ j ≤ J, B < 196609 * shortcutStep^[j] B ∧ 4 * B - 1 < shortcutStep^[j] (9 * B - 1)) := by
  obtain ⟨hfl, hcoal, hoc⟩ := checkTrace_sound r J r (9 * r - 1) 0 0 1 1 1 ht rfl rfl
  simp only [Nat.zero_add, Nat.one_mul] at hfl hoc
  have hdiv : B = r + 2 ^ J * (B / 2 ^ J) := by
    have := Nat.mod_add_div B (2 ^ J); rw [hB] at this; exact this.symm
  set m := B / 2 ^ J
  have h9 : 9 * B - 1 = (9 * r - 1) + 2 ^ J * (9 * m) := by
    have h1 : 9 * B = 9 * r + 2 ^ J * (9 * m) := by rw [hdiv]; ring
    omega
  have hcoalB : shortcutStep^[J] B = shortcutStep^[J] (9 * B - 1) := by
    rw [h9, hdiv, affine, affine, hcoal, hoc]
    have h3 : 3 ^ (oc J (9 * r - 1) + 2) = 3 ^ oc J (9 * r - 1) * 9 := by ring
    rw [h3]; ring
  have hocB : oc J B = oc J (9 * B - 1) + 2 := by
    rw [h9, hdiv, oc_shift, oc_shift]
    exact hoc
  refine ⟨hcoalB, hocB, ?_⟩
  intro j hj
  obtain ⟨f1, f2, f3, f4⟩ := hfl j hj
  have hpow : 2 ^ J = 2 ^ j * 2 ^ (J - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have hBsplit : B = r + 2 ^ j * (2 ^ (J - j) * m) := by
    rw [hdiv, hpow]; ring
  have h9split : 9 * B - 1 = (9 * r - 1) + 2 ^ j * (9 * (2 ^ (J - j) * m)) := by
    rw [h9, hpow]; ring
  constructor
  · rw [hBsplit, affine]
    have hmul : 2 ^ j * (2 ^ (J - j) * m) ≤ 196609 * (3 ^ oc j r * (2 ^ (J - j) * m)) := by
      have : 2 ^ j ≤ 196609 * 3 ^ oc j r := Nat.le_of_lt f2
      calc 2 ^ j * (2 ^ (J - j) * m)
          ≤ (196609 * 3 ^ oc j r) * (2 ^ (J - j) * m) := Nat.mul_le_mul_right _ this
        _ = 196609 * (3 ^ oc j r * (2 ^ (J - j) * m)) := by ring
    nlinarith
  · rw [h9split, affine]
    have h4B : 4 * B - 1 = (4 * r - 1) + 4 * (2 ^ j * (2 ^ (J - j) * m)) := by
      have h1 : 4 * B = 4 * r + 4 * (2 ^ j * (2 ^ (J - j) * m)) := by rw [hBsplit]; ring
      omega
    rw [h4B]
    have hmul : 4 * (2 ^ j * (2 ^ (J - j) * m)) ≤
        3 ^ oc j (9 * r - 1) * (9 * (2 ^ (J - j) * m)) := by
      have : 4 * 2 ^ j ≤ 9 * 3 ^ oc j (9 * r - 1) := Nat.le_of_lt f4
      calc 4 * (2 ^ j * (2 ^ (J - j) * m))
          = (4 * 2 ^ j) * (2 ^ (J - j) * m) := by ring
        _ ≤ (9 * 3 ^ oc j (9 * r - 1)) * (2 ^ (J - j) * m) := Nat.mul_le_mul_right _ this
        _ = 3 ^ oc j (9 * r - 1) * (9 * (2 ^ (J - j) * m)) := by ring
    omega

/-- Coalescence at clock 901 directly inside \`B ≡ 1370 (mod 4096)\`. -/
theorem coalesce_901 (B : ℕ) (hB : B % 2 ^ 901 = r901) :
    B % 4096 = 1370 ∧
    shortcutStep^[901] B = shortcutStep^[901] (9 * B - 1) ∧
    oc 901 B = oc 901 (9 * B - 1) + 2 ∧
    (∀ j ≤ 901, B < 196609 * shortcutStep^[j] B ∧ 4 * B - 1 < shortcutStep^[j] (9 * B - 1)) := by
  have hmod : B % 4096 = 1370 := by
    have hd : 4096 ∣ 2 ^ 901 := ⟨2 ^ 889, by rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]⟩
    have := Nat.mod_mod_of_dvd B hd
    rw [hB, r901_mod_4096] at this
    exact this.symm
  exact ⟨hmod, coalesce_of_trace (by decide +kernel) check_r901 B hB⟩

/-- Coalescence at clock 2001 strictly extending the 160-clock prefix of \`n-40065a1fe4\`. -/
theorem coalesce_2001 (B : ℕ) (hB : B % 2 ^ 2001 = r2001) :
    B % 2 ^ 160 = 474207271444895518937225504814470172282694714714 ∧
    B % 4096 = 1370 ∧
    shortcutStep^[2001] B = shortcutStep^[2001] (9 * B - 1) ∧
    oc 2001 B = oc 2001 (9 * B - 1) + 2 ∧
    (∀ j ≤ 2001, B < 196609 * shortcutStep^[j] B ∧ 4 * B - 1 < shortcutStep^[j] (9 * B - 1)) := by
  have h160 : B % 2 ^ 160 = 474207271444895518937225504814470172282694714714 := by
    have hd : 2 ^ 160 ∣ 2 ^ 2001 := ⟨2 ^ 1841, by rw [← pow_add]⟩
    have := Nat.mod_mod_of_dvd B hd
    rw [hB, r2001_mod_prefix160] at this
    exact this.symm
  have h4096 : B % 4096 = 1370 := by
    have hd : 4096 ∣ 2 ^ 160 := ⟨2 ^ 148, by rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]⟩
    have := Nat.mod_mod_of_dvd B hd
    rw [h160] at this
    have hc : (474207271444895518937225504814470172282694714714 : ℕ) % 4096 = 1370 := by decide
    rw [hc] at this
    exact this.symm
  exact ⟨h160, h4096, coalesce_of_trace (by decide +kernel) check_r2001 B hB⟩

theorem drops_false_ge (n : ℕ) :
    ∀ f x, TriplingOneFamilySparseRequests.drops n f x = false →
      ∀ k ≤ f, 0 < shortcutStep^[k] x → n ≤ shortcutStep^[k] x
  | 0, x, h, k, hk, hpos => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [TriplingOneFamilySparseRequests.drops, decide_eq_false_iff_not, not_and, not_lt] at h
    exact h hpos
  | f + 1, x, h, k, hk, hpos => by
    simp only [TriplingOneFamilySparseRequests.drops, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, not_and, not_lt] at h
    cases k with
    | zero => exact h.1 hpos
    | succ k =>
      rw [iterate_succ_apply] at hpos ⊢
      exact drops_false_ge n f (shortcutStep x) h.2 k (by omega) hpos

theorem two_steps_source (B : ℕ) (hB : 1 ≤ B) :
    shortcutStep^[2] (4 * B - 1) = 9 * B - 1 := by
  have h1 : shortcutStep (4 * B - 1) = 6 * B - 1 := by
    have hodd : ¬ Even (4 * B - 1) := by rw [Nat.even_iff]; omega
    unfold shortcutStep; rw [ite_eq_right hodd]; omega
  have h2 : shortcutStep (6 * B - 1) = 9 * B - 1 := by
    have hodd : ¬ Even (6 * B - 1) := by rw [Nat.even_iff]; omega
    unfold shortcutStep; rw [ite_eq_right hodd]; omega
  simp [iterate_succ_apply, h1, h2]

theorem size_four_mul_sub_one_ge (B : ℕ) (hmod : B % 4096 = 1370) :
    B.log2 + 3 ≤ Nat.size (4 * B - 1) := by
  have hBpos : 0 < B := by omega
  have hge : 2 ^ B.log2 ≤ B := Nat.log2_self_le hBpos.ne'
  have hne : B ≠ 2 ^ B.log2 := by
    intro heq
    have h16 : B % 16 = 10 := by omega
    have hge4 : 4 ≤ B.log2 := by
      have : 2 ^ 4 ≤ B := by omega
      exact (Nat.le_log2 hBpos.ne').mpr this
    have hdvd : 16 ∣ 2 ^ B.log2 := ⟨2 ^ (B.log2 - 4), by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, Nat.add_sub_of_le hge4]⟩
    have h0 : B % 16 = 0 := by rw [heq]; exact Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hlt : 2 ^ B.log2 < B := lt_of_le_of_ne hge (Ne.symm hne)
  have h4 : 2 ^ (B.log2 + 2) ≤ 4 * B - 1 := by
    rw [pow_add]; norm_num; omega
  by_contra hlt_size
  have hle_size : Nat.size (4 * B - 1) ≤ B.log2 + 2 := by omega
  have hlt4 : 4 * B - 1 < 2 ^ (B.log2 + 2) := Nat.size_le.mp hle_size
  omega

/-- On any coalesced cylinder inside \`B ≡ 1370 (mod 4096)\`, row-0 liveness
automatically forces BOTH \`forwardCheck B B = false\` and \`forwardCheck B (9 * B - 1) = false\`. -/
theorem forwardCheck_false_of_coalesced_live {r J : ℕ} (hr : 1 ≤ r)
    (ht : checkTrace r J r (9 * r - 1) 0 0 1 1 1 = true)
    (B : ℕ) (hB : B % 2 ^ J = r) (hmod : B % 4096 = 1370)
    (hlive : TriplingOneFamilySparseRequests.drops (4 * B - 1) (Nat.size (4 * B - 1)) (4 * B - 1) = false) :
    ResistantTwoBlockNative.forwardCheck B B = false ∧
    ResistantTwoBlockNative.forwardCheck B (9 * B - 1) = false := by
  obtain ⟨hcoal, _, hfl⟩ := coalesce_of_trace hr ht B hB
  have hsize := size_four_mul_sub_one_ge B hmod
  have hB1 : 1 ≤ B := by omega
  have hsrc : ∀ i, shortcutStep^[i + 2] (4 * B - 1) = shortcutStep^[i] (9 * B - 1) := by
    intro i
    rw [Function.iterate_add_apply, two_steps_source B hB1]
  have hagree : ∀ i, J ≤ i → shortcutStep^[i] B = shortcutStep^[i] (9 * B - 1) := by
    intro i hi
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_add_apply, hcoal]
  constructor
  · cases hf : ResistantTwoBlockNative.forwardCheck B B with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨i, hi, hpos, hle⟩ := (ResistantTwoBlockNative.forwardCheck_true B B).mp hf
      by_cases hij : i ≤ J
      · exact absurd hle (not_le_of_gt (hfl i hij).1)
      · have hgt : J ≤ i := by omega
        rw [hagree i hgt, ← hsrc i] at hpos hle
        have hdrop := drops_false_ge (4 * B - 1) (Nat.size (4 * B - 1)) (4 * B - 1)
          hlive (i + 2) (by omega) hpos
        omega
  · cases hf : ResistantTwoBlockNative.forwardCheck B (9 * B - 1) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨i, hi, hpos, hle⟩ := (ResistantTwoBlockNative.forwardCheck_true B (9 * B - 1)).mp hf
      by_cases hij : i ≤ J
      · have := (hfl i hij).2; omega
      · rw [← hsrc i] at hpos hle
        have hdrop := drops_false_ge (4 * B - 1) (Nat.size (4 * B - 1)) (4 * B - 1)
          hlive (i + 2) (by omega) hpos
        omega

/-- Parity word of length \`m\` starting at \`x\`. -/
def parityWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | m + 1, x => decide (x % 2 = 1) :: parityWord m (shortcutStep x)

theorem parityWord_length (m x : ℕ) : (parityWord m x).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [parityWord, ih]

theorem parityWord_count_true (m x : ℕ) : (parityWord m x).count true = oc m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [parityWord, oc, List.count_cons, ih]
    by_cases h : x % 2 = 1
    · simp [h]; omega
    · simp [h]

theorem parityWord_shift (m : ℕ) : ∀ x k : ℕ, parityWord m (x + 2 ^ m * k) = parityWord m x := by
  induction m with
  | zero => intro x k; rfl
  | succ m ih =>
    intro x k
    simp only [parityWord, step_shift]
    have hp : (x + 2 ^ (m + 1) * k) % 2 = x % 2 := by
      have : 2 ^ (m + 1) * k = 2 * (2 ^ m * k) := by ring
      rw [this]; omega
    rw [hp, ih]

/-- For any odd stride \`s\`, any start \`x\`, and any target word \`w\`, there is a lift
\`t < 2 ^ w.length\` realizing \`w\` from \`x + s * t\`. -/
theorem exists_lift_word (w : List Bool) :
    ∀ x s : ℕ, s % 2 = 1 → ∃ t < 2 ^ w.length, parityWord w.length (x + s * t) = w := by
  induction w with
  | nil =>
    intro x s _
    exact ⟨0, by norm_num, rfl⟩
  | cons b ws ih =>
    intro x s hs
    let bit0 : ℕ := if decide (x % 2 = 1) = b then 0 else 1
    have hpar : decide ((x + s * bit0) % 2 = 1) = b := by
      dsimp [bit0]
      cases b <;> by_cases hx : x % 2 = 1 <;> simp [hx] <;> omega
    let s' : ℕ := if (x + s * bit0) % 2 = 1 then 3 * s else s
    have hs' : s' % 2 = 1 := by
      dsimp [s']; split_ifs <;> omega
    obtain ⟨t', ht', hw'⟩ := ih (shortcutStep (x + s * bit0)) s' hs'
    refine ⟨bit0 + 2 * t', ?_, ?_⟩
    · dsimp [bit0]; split_ifs <;> simp [pow_succ] <;> omega
    · simp only [List.length_cons, parityWord]
      have harg : x + s * (bit0 + 2 * t') = (x + s * bit0) + 2 ^ (0 + 1) * (s * t') := by ring
      have hpar2 : decide ((x + s * (bit0 + 2 * t')) % 2 = 1) = b := by
        rw [harg]
        have : ((x + s * bit0) + 2 ^ (0 + 1) * (s * t')) % 2 = (x + s * bit0) % 2 := by
          simp only [Nat.zero_add, pow_one]; omega
        rw [this]; exact hpar
      rw [hpar2, harg, step_shift]
      have hstep : shortcutStep (x + s * bit0) + 2 ^ 0 *
          (if (x + s * bit0) % 2 = 1 then 3 * (s * t') else s * t') =
          shortcutStep (x + s * bit0) + s' * t' := by
        dsimp [s']; split_ifs <;> ring
      rw [hstep, hw']

/-- **Arbitrary paired block library theorem after coalescence.**
Given any verified coalescence residue \`r mod 2^J\` and ANY binary word \`w\` of length \`m\`
(in particular, any concatenation of interchangeable rising blocks in any order),
there exists a residue \`r' < 2^(J + m)\` with \`r' % 2^J = r\` such that for EVERY
\`B ≡ r' (mod 2^(J + m))\`, BOTH arms execute the exact same word \`w\` after clock \`J\`,
remain coalesced at clock \`J + m\`, and increment their odd counts identically by \`w.count true\`. -/
theorem arbitrary_paired_word_after_coalescence {r J : ℕ} (hr : 1 ≤ r) (hrlt : r < 2 ^ J)
    (ht : checkTrace r J r (9 * r - 1) 0 0 1 1 1 = true) (w : List Bool) :
    ∃ r' < 2 ^ (J + w.length), r' % 2 ^ J = r ∧
      ∀ B, B % 2 ^ (J + w.length) = r' →
        parityWord w.length (shortcutStep^[J] B) = w ∧
        parityWord w.length (shortcutStep^[J] (9 * B - 1)) = w ∧
        shortcutStep^[J + w.length] B = shortcutStep^[J + w.length] (9 * B - 1) ∧
        oc (J + w.length) B = oc J r + w.count true ∧
        oc (J + w.length) (9 * B - 1) = oc J (9 * r - 1) + w.count true := by
  have hodd : 3 ^ oc J r % 2 = 1 := by
    have : Odd (3 ^ oc J r) := Odd.pow (by decide)
    exact Nat.odd_iff.mp this
  obtain ⟨t, htlt, hwt⟩ := exists_lift_word w (shortcutStep^[J] r) (3 ^ oc J r) hodd
  let r' := r + 2 ^ J * t
  have hr'lt : r' < 2 ^ (J + w.length) := by
    dsimp [r']
    rw [pow_add]
    have h1 : 2 ^ J * t + 2 ^ J ≤ 2 ^ J * 2 ^ w.length := by
      have : t + 1 ≤ 2 ^ w.length := htlt
      calc 2 ^ J * t + 2 ^ J = 2 ^ J * (t + 1) := by ring
        _ ≤ 2 ^ J * 2 ^ w.length := Nat.mul_le_mul_left _ this
    omega
  have hr'mod : r' % 2 ^ J = r := by
    dsimp [r']
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
  refine ⟨r', hr'lt, hr'mod, ?_⟩
  intro B hB
  have hBJ : B % 2 ^ J = r := by
    have hd : 2 ^ J ∣ 2 ^ (J + w.length) := ⟨2 ^ w.length, by rw [pow_add]⟩
    have := Nat.mod_mod_of_dvd B hd
    rw [hB, hr'mod] at this
    exact this.symm
  obtain ⟨hcoal, hocB, _⟩ := coalesce_of_trace hr ht B hBJ
  set q := B / 2 ^ (J + w.length)
  have hBdiv : B = r' + 2 ^ (J + w.length) * q := by
    have := Nat.mod_add_div B (2 ^ (J + w.length)); rw [hB] at this; exact this.symm
  have hBsplit : B = r + 2 ^ J * (t + 2 ^ w.length * q) := by
    rw [hBdiv]; dsimp [r']; rw [pow_add]; ring
  have hstepJ : shortcutStep^[J] B =
      (shortcutStep^[J] r + 3 ^ oc J r * t) +
        2 ^ w.length * (3 ^ oc J r * q) := by
    rw [hBsplit, affine]; ring
  have hwordB : parityWord w.length (shortcutStep^[J] B) = w := by
    rw [hstepJ, parityWord_shift, hwt]
  have hword9 : parityWord w.length (shortcutStep^[J] (9 * B - 1)) = w := by
    rw [← hcoal]; exact hwordB
  have hcoal2 : shortcutStep^[J + w.length] B = shortcutStep^[J + w.length] (9 * B - 1) := by
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_add_apply, hcoal]
  have hocB2 : oc (J + w.length) B = oc J r + w.count true := by
    rw [oc_add, ← parityWord_count_true w.length (shortcutStep^[J] B), hwordB]
    set m := B / 2 ^ J
    have hdivJ : B = r + 2 ^ J * m := by
      have := Nat.mod_add_div B (2 ^ J); rw [hBJ] at this; exact this.symm
    rw [hdivJ, oc_shift]
  have hoc92 : oc (J + w.length) (9 * B - 1) = oc J (9 * r - 1) + w.count true := by
    rw [oc_add, ← parityWord_count_true w.length (shortcutStep^[J] (9 * B - 1)), hword9]
    set m := B / 2 ^ J
    have hdivJ : B = r + 2 ^ J * m := by
      have := Nat.mod_add_div B (2 ^ J); rw [hBJ] at this; exact this.symm
    have h9 : 9 * B - 1 = (9 * r - 1) + 2 ^ J * (9 * m) := by
      have h1 : 9 * B = 9 * r + 2 ^ J * (9 * m) := by rw [hdivJ]; ring
      omega
    rw [h9, oc_shift]
  exact ⟨hwordB, hword9, hcoal2, hocB2, hoc92⟩

#print axioms coalesce_901
#print axioms coalesce_2001
#print axioms forwardCheck_false_of_coalesced_live
#print axioms arbitrary_paired_word_after_coalescence

end CollatzConjecture.C2ArmCoalescence
