import Collatz.Ledger.MixedResidues

/-!
# Affine certificates for smaller-orbit mergers

Equality of two shortcut iterates on affine progressions supplies a certificate
for the ordinary Collatz map. The checks on each numerical certificate are
finite, and the affine translation identities extend them to every start in
the stated residue class.
-/

namespace CollatzConjecture

open Function

/-- The shortcut takes one ordinary step on even inputs and two on odd inputs. -/
def shortcutStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

theorem exists_collatzIterate_eq_shortcutIterate (k n : ℕ) :
    ∃ i, collatzStep^[i] n = shortcutStep^[k] n := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ := ih
    let x := shortcutStep^[k] n
    have hstep : ∃ j, collatzStep^[j] x = shortcutStep x := by
      by_cases he : Even x
      · exact ⟨1, by simp [collatzStep, shortcutStep, he]⟩
      · refine ⟨2, ?_⟩
        rw [shortcutStep, ite_eq_right he]
        exact iterate_collatzStep_of_odd_affine (k := 1) he (by
          rw [Nat.even_iff] at he
          norm_num
          omega)
    obtain ⟨j, hj⟩ := hstep
    exact ⟨j + i, by rw [iterate_add_apply, hi, iterate_succ_apply']; exact hj⟩

/-- The factor gained by translating a start by one full parity period. -/
def shortcutSlope : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => (if Even n then 1 else 3) * shortcutSlope k (shortcutStep n)

private theorem shortcutStep_add_double (r t : ℕ) :
    shortcutStep (r + 2 * t) = shortcutStep r + (if Even r then 1 else 3) * t := by
  have he : Even (r + 2 * t) ↔ Even r := by simp only [Nat.even_iff]; omega
  simp only [shortcutStep, he]
  split_ifs <;> omega

theorem shortcutIterate_add_pow (k r t : ℕ) :
    shortcutStep^[k] (r + 2 ^ k * t) =
      shortcutStep^[k] r + shortcutSlope k r * t := by
  induction k generalizing r t with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ,
      show r + 2 ^ k * 2 * t = r + 2 * (2 ^ k * t) by ring,
      shortcutStep_add_double]
    rw [show (if Even r then 1 else 3) * (2 ^ k * t) =
      2 ^ k * ((if Even r then 1 else 3) * t) by ring]
    rw [ih, shortcutSlope, iterate_succ_apply]
    ring

/-- The two affine progressions share a shortcut iterate at fixed respective clocks. -/
theorem meetsSmaller_of_affine_shortcut_merger
    (f i A B r s : ℕ) (hs : 0 < s) (hsr : s < r)
    (hsize : 2 ^ i * B ≤ 2 ^ f * A)
    (hbase : shortcutStep^[f] r = shortcutStep^[i] s)
    (hslope : shortcutSlope f r * A = shortcutSlope i s * B) (t : ℕ) :
    MeetsSmaller (r + (2 ^ f * A) * t) := by
  let n := r + (2 ^ f * A) * t
  let a := s + (2 ^ i * B) * t
  have hlt : a < n := Nat.add_lt_add_of_lt_of_le hsr (Nat.mul_le_mul_right t hsize)
  have hmeet : shortcutStep^[f] n = shortcutStep^[i] a := by
    dsimp [n, a]
    rw [Nat.mul_assoc, Nat.mul_assoc, shortcutIterate_add_pow, shortcutIterate_add_pow,
      hbase, ← Nat.mul_assoc, ← Nat.mul_assoc, hslope]
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate f n
  obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate i a
  exact ⟨a, j, k, lt_of_lt_of_le hs (Nat.le_add_right _ _), hlt, hj.trans (hmeet.trans hk.symm)⟩

/-- Numerical data for a merger with visitor stride equal to its full parity period. -/
structure ShortcutMergerCertificate where
  targetSteps : ℕ
  visitorSteps : ℕ
  targetFactor : ℕ
  residue : ℕ
  visitor : ℕ

def ShortcutMergerCertificate.modulus (c : ShortcutMergerCertificate) : ℕ :=
  2 ^ c.targetSteps * c.targetFactor

def ShortcutMergerCertificate.Valid (c : ShortcutMergerCertificate) : Prop :=
  0 < c.visitor ∧ c.visitor < c.residue ∧ 2 ^ c.visitorSteps ≤ c.modulus ∧
    shortcutStep^[c.targetSteps] c.residue = shortcutStep^[c.visitorSteps] c.visitor ∧
    shortcutSlope c.targetSteps c.residue * c.targetFactor =
      shortcutSlope c.visitorSteps c.visitor

instance (c : ShortcutMergerCertificate) : Decidable c.Valid := by
  unfold ShortcutMergerCertificate.Valid
  infer_instance

theorem ShortcutMergerCertificate.meetsSmaller (c : ShortcutMergerCertificate)
    (hc : c.Valid) {n : ℕ} (hm : n % c.modulus = c.residue) : MeetsSmaller n := by
  obtain ⟨hs, hsr, hsize, hbase, hslope⟩ := hc
  have hrep : c.residue + c.modulus * (n / c.modulus) = n := by
    rw [← hm]
    exact Nat.mod_add_div n c.modulus
  rw [← hrep]
  exact meetsSmaller_of_affine_shortcut_merger c.targetSteps c.visitorSteps c.targetFactor 1
    c.residue c.visitor hs hsr (by simpa [ShortcutMergerCertificate.modulus] using hsize)
    hbase (by simpa using hslope) _

/-- Target clock, visitor clock, target factor, least target residue, and visitor. -/
def additionalShortcutMergers : List ShortcutMergerCertificate :=
  [⟨6, 5, 1, 15, 7⟩, ⟨4, 10, 81, 1275, 1007⟩, ⟨5, 11, 81, 2247, 1775⟩,
   ⟨0, 9, 729, 433, 303⟩, ⟨0, 9, 729, 604, 423⟩, ⟨6, 12, 81, 303, 239⟩,
   ⟨1, 10, 729, 273, 191⟩, ⟨4, 13, 729, 6891, 4839⟩, ⟨4, 13, 729, 8907, 6255⟩,
   ⟨4, 13, 729, 10251, 7199⟩, ⟨0, 11, 2187, 325, 303⟩, ⟨0, 11, 2187, 919, 859⟩,
   ⟨0, 11, 2187, 991, 927⟩, ⟨0, 11, 2187, 1000, 935⟩, ⟨0, 11, 2187, 1090, 1019⟩,
   ⟨0, 11, 2187, 1171, 1095⟩, ⟨0, 11, 2187, 2170, 2031⟩,
   ⟨1, 12, 2187, 111, 103⟩, ⟨1, 12, 2187, 1213, 1135⟩, ⟨1, 12, 2187, 1623, 1519⟩]

theorem valid_of_mem_additionalShortcutMergers (c : ShortcutMergerCertificate)
    (hc : c ∈ additionalShortcutMergers) : c.Valid := by
  have hall : (additionalShortcutMergers.all fun a => decide a.Valid) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall c hc)

theorem meetsSmaller_of_mod64_fifteen {n : ℕ} (hn : n % 64 = 15) : MeetsSmaller n := by
  let c : ShortcutMergerCertificate := ⟨6, 5, 1, 15, 7⟩
  exact c.meetsSmaller (by decide) hn

/-- The certificate for class 15 modulo 64 arrives while all six target states exceed the start. -/
theorem shortcutGrowth_mod64_fifteen (t : ℕ) (j : Fin 6) :
    15 + 64 * t < shortcutStep^[j.val + 1] (15 + 64 * t) := by
  have hbase : ∀ b : Fin 6, 15 < shortcutStep^[b.val + 1] 15 := by decide
  have hslope : ∀ b : Fin 6, 2 ^ (b.val + 1) ≤ shortcutSlope (b.val + 1) 15 := by decide
  have hp : (64 : ℕ) = 2 ^ (j.val + 1) * 2 ^ (6 - (j.val + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : j.val + 1 ≤ 6)]
    rfl
  rw [hp, Nat.mul_assoc, shortcutIterate_add_pow]
  exact Nat.add_lt_add_of_lt_of_le (hbase j) (Nat.mul_le_mul_right _ (hslope j))

/-- A forward descent through a bounded number of shortcut steps. -/
def HasShortShortcutDescent (K r : ℕ) : Prop :=
  ∃ j : Fin (K + 1), 0 < shortcutStep^[j.val] r ∧ shortcutStep^[j.val] r < r ∧
    shortcutSlope j.val r ≤ 2 ^ j.val

theorem meetsSmaller_of_shortShortcutDescent {K n : ℕ}
    (h : HasShortShortcutDescent K (n % 2 ^ K)) : MeetsSmaller n := by
  obtain ⟨j, hpos, hlt, hslope⟩ := h
  let r := n % 2 ^ K
  let a := shortcutStep^[j.val] r
  let A := 2 ^ (K - j.val)
  have hA : 2 ^ j.val * A = 2 ^ K := by
    dsimp [A]
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]
  have hrep : r + (2 ^ j.val * A) * (n / 2 ^ K) = n := by
    rw [hA]
    exact Nat.mod_add_div n (2 ^ K)
  rw [← hrep]
  exact meetsSmaller_of_affine_shortcut_merger j.val 0 A (shortcutSlope j.val r * A)
    r a hpos hlt (by simpa using Nat.mul_le_mul_right A hslope) rfl (by simp [shortcutSlope]) _

/-- The remaining residue conditions after applying the certified shortcuts. -/
def MixedShortcutCandidate (n : ℕ) : Prop :=
  MixedResidueCandidate n ∧ ¬HasShortShortcutDescent 12 (n % 4096) ∧
    ∀ c ∈ additionalShortcutMergers, n % c.modulus ≠ c.residue

theorem meetsSmaller_of_not_mixedShortcutCandidate {n : ℕ} (hn : 1 < n)
    (hc : ¬MixedShortcutCandidate n) : MeetsSmaller n := by
  by_contra h
  apply hc
  refine ⟨?_, ?_, ?_⟩
  · by_contra hpre
    exact h (meetsSmaller_of_not_mixedResidueCandidate hn hpre)
  · exact fun hd => h (meetsSmaller_of_shortShortcutDescent hd)
  · intro c hmem hm
    exact h (c.meetsSmaller (valid_of_mem_additionalShortcutMergers c hmem) hm)

theorem collatz_of_mixedShortcutCandidates
    (h : ∀ n : ℕ, 1 < n → MixedShortcutCandidate n → MeetsSmaller n)
    (n : ℕ) (hn : 0 < n) : ∃ i, collatzStep^[i] n = 1 := by
  apply collatz_of_mixed_descent _ n hn
  intro a ha
  by_cases hc : MixedShortcutCandidate a
  · exact h a ha hc
  · exact meetsSmaller_of_not_mixedShortcutCandidate ha hc

end CollatzConjecture
