import Collatz.Community.Ledger.DirectedFourAddressGates
import Mathlib

/-!
# Directed gap four: two-step certificates on address classes mod `3^9`

A two-step analogue of `DirectedFourAddressGates.Cert` on the address class
`k ≡ k0 (mod 19683)` of the profile `B = 10 + 144 k`. With
`x1 = A1 + 2^a1 q1 t` and `x2 = A2 + 2^s2 q2 t` (both `≡ 3 mod 4`):
`T^a1 x1 = T^4 B`, `T^(a1+4) (16 x1 + 15) = T^s2 x2` and
`T^(s2+4) (16 x2 + 15) = T^4 (9 B - 1)`. Two applications of the directed rule
`P (4u-1) → P (64u-1)` then give `P B → P (9 B - 1)` on the whole class.
The chains answer n-6ebb03ba03 (@joshuaalsalihi).

Also: the small list machinery (`lift3`, `sdiff`) used for the residue cover.
-/

namespace CollatzConjecture.DirectedFourTwoStepCert

open DirectedFourTowerGap (Forward)

/-- A two-step directed certificate on the class `k ≡ k0 (mod 19683)`. -/
structure Cert2 where
  k0 : ℕ
  A1 : ℕ
  a1 : ℕ
  q1 : ℕ
  A2 : ℕ
  s2 : ℕ
  q2 : ℕ

def Cert2.Valid (C : Cert2) : Prop :=
  C.A1 % 4 = 3 ∧ 4 ∣ 2^C.a1*C.q1 ∧ C.A2 % 4 = 3 ∧ 4 ∣ 2^C.s2*C.q2 ∧
  shortcutStep^[C.a1] C.A1 = shortcutStep^[4] (10+144*C.k0) ∧
  shortcutSlope C.a1 C.A1 * C.q1 = shortcutSlope 4 (10+144*C.k0) * 177147 ∧
  shortcutStep^[C.a1+4] (16*C.A1+15) = shortcutStep^[C.s2] C.A2 ∧
  shortcutSlope (C.a1+4) (16*C.A1+15) * C.q1 = shortcutSlope C.s2 C.A2 * C.q2 ∧
  shortcutStep^[C.s2+4] (16*C.A2+15) = shortcutStep^[4] (9*(10+144*C.k0)-1) ∧
  shortcutSlope (C.s2+4) (16*C.A2+15) * C.q2 =
    shortcutSlope 4 (9*(10+144*C.k0)-1) * 1594323

instance (C : Cert2) : Decidable C.Valid := by
  unfold Cert2.Valid
  infer_instance

private theorem arm_mod {A a q t : ℕ} (hA : A % 4 = 3) (h4 : 4 ∣ 2^a*q) :
    (A + 2^a*(q*t)) % 4 = 3 := by
  have : 4 ∣ 2^a*(q*t) := by
    rw [← Nat.mul_assoc]; exact Dvd.dvd.mul_right h4 t
  omega

private theorem fwd_arm {P : ℕ → Prop} (fwd : Forward P) {x : ℕ} (hx : x % 4 = 3)
    (px : P x) : P (16*x+15) := by
  have u1 : 4*((x+1)/4)-1 = x := by omega
  have u2 : 64*((x+1)/4)-1 = 16*x+15 := by omega
  have py := fwd ((x+1)/4) (by omega) (by rw [u1]; exact px)
  rw [u2] at py
  exact py

private theorem eB (k0 t : ℕ) :
    10+144*(k0+19683*t) = (10+144*k0) + 2^4*(177147*t) := by ring

private theorem eU (k0 t : ℕ) :
    9*(10+144*(k0+19683*t))-1 = (9*(10+144*k0)-1) + 2^4*(1594323*t) := by
  have e : 9*(10+144*(k0+19683*t)) = 9*(10+144*k0) + 2^4*(1594323*t) := by ring
  omega

private theorem e16 (A a q t : ℕ) :
    16*(A + 2^a*(q*t))+15 = (16*A+15) + 2^(a+4)*(q*t) := by ring

/-- Two directed gap-four steps carry the upward comparison on a whole class. -/
theorem Cert2.up {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    (C : Cert2) (hv : C.Valid) (t : ℕ) :
    P (10+144*(C.k0+19683*t)) → P (9*(10+144*(C.k0+19683*t))-1) := by
  obtain ⟨hA1, h41, hA2, h42, l1, l2, m1, m2, r1, r2⟩ := hv
  have label := OneFamilyChainEndToEnd.label_iterate inv
  have left : shortcutStep^[C.a1] (C.A1 + 2^C.a1*(C.q1*t))
      = shortcutStep^[4] (10+144*(C.k0+19683*t)) := by
    rw [eB, shortcutIterate_add_pow, shortcutIterate_add_pow, l1,
      ← Nat.mul_assoc, ← Nat.mul_assoc, l2]
  have mid : shortcutStep^[C.a1+4] (16*(C.A1 + 2^C.a1*(C.q1*t))+15)
      = shortcutStep^[C.s2] (C.A2 + 2^C.s2*(C.q2*t)) := by
    rw [e16, shortcutIterate_add_pow, shortcutIterate_add_pow, m1,
      ← Nat.mul_assoc, ← Nat.mul_assoc, m2]
  have right : shortcutStep^[C.s2+4] (16*(C.A2 + 2^C.s2*(C.q2*t))+15)
      = shortcutStep^[4] (9*(10+144*(C.k0+19683*t))-1) := by
    rw [e16, eU, shortcutIterate_add_pow, shortcutIterate_add_pow, r1,
      ← Nat.mul_assoc, ← Nat.mul_assoc, r2]
  intro pB
  have px1 : P (C.A1 + 2^C.a1*(C.q1*t)) :=
    (label C.a1 _).mpr (left ▸ (label 4 _).mp pB)
  have py1 := fwd_arm fwd (arm_mod hA1 h41) px1
  have px2 : P (C.A2 + 2^C.s2*(C.q2*t)) :=
    (label C.s2 _).mpr (mid ▸ (label (C.a1+4) _).mp py1)
  have py2 := fwd_arm fwd (arm_mod hA2 h42) px2
  exact (label 4 _).mpr (right ▸ (label (C.s2+4) _).mp py2)

/-- The upward comparison on every class listed by valid two-step certificates. -/
theorem up_of_mem {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    {cs : List Cert2} (valid : ∀ C ∈ cs, C.Valid) {k : ℕ}
    (cov : k % 19683 ∈ cs.map Cert2.k0) : P (10+144*k) → P (9*(10+144*k)-1) := by
  obtain ⟨C, mem, hk⟩ := List.mem_map.mp cov
  have e : k = C.k0 + 19683*(k / 19683) := by
    rw [hk]; exact (Nat.mod_add_div k 19683).symm
  rw [e]
  exact C.up inv fwd (valid C mem) (k / 19683)

theorem valid_append {l1 l2 : List Cert2} (h1 : ∀ C ∈ l1, C.Valid)
    (h2 : ∀ C ∈ l2, C.Valid) : ∀ C ∈ l1 ++ l2, C.Valid :=
  fun C h => (List.mem_append.mp h).elim (h1 C) (h2 C)

/-! ## Residue-list machinery -/

/-- The three lifts mod `3 m` of a list of residues mod `m`. -/
def lift3 (m : ℕ) (U : List ℕ) : List ℕ := U ++ U.map (· + m) ++ U.map (· + 2*m)

theorem mem_lift3 {m k : ℕ} {U : List ℕ} (hm : 0 < m) (h : k % m ∈ U) :
    k % (3*m) ∈ lift3 m U := by
  have h1 : k % (3*m) % m = k % m := Nat.mod_mod_of_dvd k (Dvd.intro_left 3 rfl)
  have hlt : k % (3*m) < m*3 := by rw [Nat.mul_comm]; exact Nat.mod_lt _ (by omega)
  have h2 : k % (3*m) / m < 3 := Nat.div_lt_of_lt_mul hlt
  have h3 := Nat.mod_add_div (k % (3*m)) m
  rw [h1] at h3
  unfold lift3
  rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map]
  generalize k % (3*m) / m = j at h2 h3
  generalize k % (3*m) = r at h3 ⊢
  interval_cases j
  · left; left; rw [← h3]; simpa using h
  · left; right; exact ⟨k % m, h, by rw [← h3]; ring⟩
  · right; exact ⟨k % m, h, by rw [← h3]; ring⟩

/-- Remove from `l` the members of `s`, scanning both as sorted lists. It only
ever drops an element equal to a member of `s`, so it is sound for any input. -/
def sdiff : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: l, s =>
    match s.dropWhile (fun b => decide (b < a)) with
    | b :: s' => if b = a then sdiff l (b :: s') else a :: sdiff l (b :: s')
    | [] => a :: sdiff l []

private theorem mem_of_mem_dropWhile {p : ℕ → Bool} :
    ∀ {s : List ℕ} {x : ℕ}, x ∈ s.dropWhile p → x ∈ s
  | [], _, h => by simp at h
  | b :: s, x, h => by
    unfold List.dropWhile at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_of_mem_dropWhile h)
    · exact h

theorem mem_sdiff : ∀ (l s : List ℕ) {x : ℕ}, x ∈ l → x ∈ sdiff l s ∨ x ∈ s
  | [], _, _, h => by simp at h
  | a :: l, s, x, h => by
    unfold sdiff
    split
    · rename_i b s' hd
      have hb : b :: s' ⊆ s := fun y hy => mem_of_mem_dropWhile (hd ▸ hy)
      split
      · rename_i hba
        rcases List.mem_cons.mp h with rfl | hx
        · right; exact hb (hba ▸ List.mem_cons_self ..)
        · rcases mem_sdiff l _ hx with h' | h'
          · left; exact h'
          · right; exact hb h'
      · rcases List.mem_cons.mp h with rfl | hx
        · left; exact List.mem_cons_self ..
        · rcases mem_sdiff l _ hx with h' | h'
          · left; exact List.mem_cons_of_mem _ h'
          · right; exact hb h'
    · rcases List.mem_cons.mp h with rfl | hx
      · left; exact List.mem_cons_self ..
      · rcases mem_sdiff l [] hx with h' | h'
        · left; exact List.mem_cons_of_mem _ h'
        · simp at h'

/-- One level of the residue cover. -/
theorem level {m M k : ℕ} {U new : List ℕ} (hM : M = 3*m) (hm : 0 < m)
    (h : k % m ∈ U) : k % M ∈ sdiff (lift3 m U) new ∨ k % M ∈ new := by
  subst hM
  exact mem_sdiff _ _ (mem_lift3 hm h)

end CollatzConjecture.DirectedFourTwoStepCert
