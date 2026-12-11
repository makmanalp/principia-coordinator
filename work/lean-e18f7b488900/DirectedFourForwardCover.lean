import Collatz.Community.Ledger.DirectedFourAddressGatesNine
import Collatz.Community.Ledger.DirectedFourTwoStepData1
import Collatz.Community.Ledger.DirectedFourTwoStepData2
import Collatz.Community.Ledger.DirectedFourTwoStepData3

/-!
# Collatz ⇔ the directed rule `Forward ReachesOne`

Every class of `k mod 3^9` is covered either by a single-step certificate of
`DirectedFourAddressGatesNine.certs` or by one of the 2702 two-step certificates
of `DirectedFourTwoStepData1..3` (the finite cover of n-6ebb03ba03, @joshuaalsalihi).
The cover is checked level by level, `k mod 9, 27, …, 19683`: `U_r` is the list of
classes mod `3^r` not yet covered, computed with the sound list difference
`DirectedFourTwoStepCert.sdiff`, and the last list equals the two-step classes.
So the upward residual of `DirectedFourAddressGates.collatz_iff_directed_up_off`
is empty, and Collatz is equivalent to `Forward ReachesOne` alone, which stays open.
-/

namespace CollatzConjecture.DirectedFourForwardCover

open DirectedFourTwoStepCert (Cert2 lift3 level valid_append)
open DirectedFourTowerGap (Forward)

/-- All two-step certificates. -/
def two : List Cert2 :=
  DirectedFourTwoStepData1.certs ++ DirectedFourTwoStepData2.certs ++
    DirectedFourTwoStepData3.certs

theorem two_valid : ∀ C ∈ two, C.Valid :=
  valid_append (valid_append DirectedFourTwoStepData1.certs_valid
    DirectedFourTwoStepData2.certs_valid) DirectedFourTwoStepData3.certs_valid

/-- The classes mod `M` of the single-step certificates with modulus `M`. -/
def newAt (M : ℕ) : List ℕ :=
  (DirectedFourAddressGatesNine.certs.filter (fun C => decide (C.m = M))).map (·.k0)

def U9 : List ℕ := List.range 9
def U27 : List ℕ := DirectedFourTwoStepCert.sdiff (lift3 9 U9) (newAt 27)
def U81 : List ℕ := DirectedFourTwoStepCert.sdiff (lift3 27 U27) (newAt 81)
def U243 : List ℕ := DirectedFourTwoStepCert.sdiff (lift3 81 U81) (newAt 243)
def U729 : List ℕ := DirectedFourTwoStepCert.sdiff (lift3 243 U243) (newAt 729)
def U2187 : List ℕ := DirectedFourTwoStepCert.sdiff (lift3 729 U729) (newAt 2187)
def U6561 : List ℕ := DirectedFourTwoStepCert.sdiff (lift3 2187 U2187) (newAt 6561)
def U19683 : List ℕ := DirectedFourTwoStepCert.sdiff (lift3 6561 U6561) (newAt 19683)

set_option maxRecDepth 100000 in
theorem U19683_eq : U19683 = two.map Cert2.k0 := by decide +kernel

private theorem of_new {M k : ℕ} (h : k % M ∈ newAt M) :
    ∃ C ∈ DirectedFourAddressGatesNine.certs, k % C.m = C.k0 := by
  obtain ⟨C, hC, e⟩ := List.mem_map.mp h
  obtain ⟨hC1, hC2⟩ := List.mem_filter.mp hC
  have hm : C.m = M := of_decide_eq_true hC2
  exact ⟨C, hC1, by rw [hm, ← e]⟩

private theorem step {m M k : ℕ} {U : List ℕ} (hM : M = 3*m) (hm : 0 < m)
    (h : k % m ∈ U) : k % M ∈ DirectedFourTwoStepCert.sdiff (lift3 m U) (newAt M) ∨
      ∃ C ∈ DirectedFourAddressGatesNine.certs, k % C.m = C.k0 :=
  (level hM hm h).imp id of_new

/-- The finite cover: every `k` is in a single-step class or a two-step class. -/
theorem cover (k : ℕ) :
    (∃ C ∈ DirectedFourAddressGatesNine.certs, (k : ℕ) % C.m = C.k0) ∨
      k % 19683 ∈ two.map Cert2.k0 := by
  have h9 : k % 9 ∈ U9 := List.mem_range.mpr (Nat.mod_lt _ (by norm_num))
  rcases step (M := 27) (by norm_num) (by norm_num) h9 with h27 | c
  · rcases step (M := 81) (U := U27) (by norm_num) (by norm_num) h27 with h81 | c
    · rcases step (M := 243) (U := U81) (by norm_num) (by norm_num) h81 with h243 | c
      · rcases step (M := 729) (U := U243) (by norm_num) (by norm_num) h243 with h729 | c
        · rcases step (M := 2187) (U := U729) (by norm_num) (by norm_num) h729 with h2187 | c
          · rcases step (M := 6561) (U := U2187) (by norm_num) (by norm_num) h2187 with
              h6561 | c
            · rcases step (M := 19683) (U := U6561) (by norm_num) (by norm_num) h6561 with
                h19683 | c
              · right
                have h' : k % 19683 ∈ U19683 := h19683
                rw [U19683_eq] at h'
                exact h'
              · exact Or.inl c
            · exact Or.inl c
          · exact Or.inl c
        · exact Or.inl c
      · exact Or.inl c
    · exact Or.inl c
  · exact Or.inl c

/-- **Collatz is equivalent to the directed rule `P (4u-1) → P (64u-1)` for `ReachesOne`.** -/
theorem collatz_iff_forward :
    (∀ n, 0 < n → ReachesOne n) ↔ DirectedFourTowerGap.Forward ReachesOne := by
  constructor
  · intro h
    exact (DirectedFourAddressGatesNine.collatz_iff_directed_up_certified_nine.mp h).1
  · intro fwd
    refine DirectedFourAddressGatesNine.collatz_iff_directed_up_certified_nine.mpr ⟨fwd, ?_⟩
    intro b _ sp _ _ ncov _ pb
    have e := TriplingSparsePivotWallet.sparse_index sp
    unfold TriplingRankedPivotCore.B at e
    rcases cover (b/144) with c | c
    · exact (ncov c).elim
    · revert pb
      rw [e]
      exact DirectedFourTwoStepCert.up_of_mem
        OneFamilyChainEndToEnd.reachesOne_shortcut_invariant fwd two_valid c

end CollatzConjecture.DirectedFourForwardCover
