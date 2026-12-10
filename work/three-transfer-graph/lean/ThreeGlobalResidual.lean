import Mathlib
import Collatz.Community.Ledger.ThreeSourceNormalForms
import Collatz.Community.Ledger.TriplingNineStackedThree

/-!
# Exact global residual of the three bottom rows (n-c407df3af1, item 5)

Price-free. For every shortcut-invariant `P`, the comparisons `Q(B) : P B ↔ P (9B-1)` on all
three bottom rows of `TriplingNineStackedThree` (224: `B = 244+288k`, 303: `B = 91+144i`,
314: `B = 82+288h`) are equivalent to the comparisons on the residual

* 224 with `2^28 ∤ B/4 - 5 = 56+72k`,
* 303 with `2^27 ∤ 3B - 1 = 272+432i`,
* 314 with `2^26 ∤ (9B-2)/16 = 46+162h`.

A high input is closed by the landed ladders `ThreeSourceNormalForms.q224/q303/q314_of_ladders`
(at `j = 28`, `a = 27`, `a = 26`, no oddness needed); every gate they use is `D G n` with
`26 ≤ G ≤ 29`, a row-224 parent with `B/4 - 5 = 1856 + 2^29·(…)`, i.e. of exact height 6,
hence itself in the residual. For `P = ReachesOne`, `TriplingNineStackedThree.collatz_of` turns
this into: Collatz ⟺ the residual comparisons. All residual comparisons remain UNPROVED.
Construction: @kolpakovalexander (n-c407df3af1); ladders: @michaelcole.
-/

namespace CollatzConjecture.ThreeGlobalResidual
open ThreeSourceNormalForms

/-- The three bottom comparisons on every parent. -/
def AllBottomQ (P : ℕ → Prop) : Prop :=
  (∀ k, P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1)) ∧
  (∀ i, P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1)) ∧
  (∀ h, P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1))

/-- The three bottom comparisons on the low-height residual only. -/
def ResidualQ (P : ℕ → Prop) : Prop :=
  (∀ k, ¬ 2^28 ∣ 56 + 72*k → (P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1))) ∧
  (∀ i, ¬ 2^27 ∣ 272 + 432*i → (P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1))) ∧
  (∀ h, ¬ 2^26 ∣ 46 + 162*h → (P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1)))

/-- Every ladder gate `D G n`, `26 ≤ G ≤ 29`, is a row-224 parent in the residual. -/
theorem D_row (G n : ℕ) (h1 : 26 ≤ G) (h2 : G ≤ 29) :
    ∃ k', D G n = 244 + 288*k' ∧ ¬ 2^28 ∣ 56 + 72*k' := by
  have p28 : (2:ℕ)^28 = 268435456 := by norm_num
  rw [p28]
  interval_cases G
  · exact ⟨25 + 67108864*n, by simp only [D]; norm_num <;> omega, by omega⟩
  · exact ⟨25 + 134217728*n, by simp only [D]; norm_num <;> omega, by omega⟩
  · exact ⟨25 + 201326592*n, by simp only [D]; norm_num <;> omega, by omega⟩
  · exact ⟨25 + 402653184*n, by simp only [D]; norm_num <;> omega, by omega⟩

theorem gate {P : ℕ → Prop} (res : ResidualQ P) (G n : ℕ) (h1 : 26 ≤ G) (h2 : G ≤ 29) :
    P (D G n) ↔ P (9*D G n - 1) := by
  obtain ⟨k', e, hk⟩ := D_row G n h1 h2
  rw [e]
  exact res.1 k' hk

theorem all224 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (res : ResidualQ P)
    (k : ℕ) : P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  by_cases hk : 2^28 ∣ 56 + 72*k
  · obtain ⟨n, hn⟩ := hk
    exact q224_of_ladders hp k 28 n le_rfl hn
      (fun G h1 h2 => gate res G n (by omega) (by omega))
  · exact res.1 k hk

theorem all303 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (res : ResidualQ P)
    (i : ℕ) : P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  by_cases hi : 2^27 ∣ 272 + 432*i
  · obtain ⟨n, hn⟩ := hi
    exact q303_of_ladders hp i 27 n (by norm_num) hn
      (fun G h1 h2 => gate res G n (by omega) (by omega))
  · exact res.2.1 i hi

theorem all314 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (res : ResidualQ P)
    (h : ℕ) : P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  by_cases hh : 2^26 ∣ 46 + 162*h
  · obtain ⟨n, hn⟩ := hh
    exact q314_of_ladders hp h 26 n le_rfl hn
      (fun G h1 h2 => gate res G n (by omega) (by omega))
  · exact res.2.2 h hh

/-- **Exact global residual (price-free).** -/
theorem global_residual {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    AllBottomQ P ↔ ResidualQ P := by
  constructor
  · intro a
    exact ⟨fun k _ => a.1 k, fun i _ => a.2.1 i, fun h _ => a.2.2 h⟩
  · intro res
    exact ⟨all224 hp res, all303 hp res, all314 hp res⟩

/-- **Collatz ⟺ the residual comparisons**, through `TriplingNineStackedThree.collatz_of`. -/
theorem collatz_iff_residual : (∀ n, 0 < n → ReachesOne n) ↔ ResidualQ ReachesOne := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  constructor
  · intro all
    refine ⟨fun k _ => ?_, fun i _ => ?_, fun h _ => ?_⟩
    · exact ⟨fun _ => all _ (by omega), fun _ => all _ (by omega)⟩
    · exact ⟨fun _ => all _ (by omega), fun _ => all _ (by omega)⟩
    · exact ⟨fun _ => all _ (by omega), fun _ => all _ (by omega)⟩
  · intro res
    have a := (global_residual hp).mpr res
    intro n pos
    refine TriplingNineStackedThree.collatz_of (fun b _ _ _ hb _ => ?_) n pos
    rcases hb with h | h | h
    · have q := a.1 (b / 288)
      rwa [show 244 + 288*(b/288) = b by omega] at q
    · have q := a.2.1 (b / 144)
      rwa [show 91 + 144*(b/144) = b by omega] at q
    · have q := a.2.2 (b / 288)
      rwa [show 82 + 288*(b/288) = b by omega] at q

#print axioms global_residual
#print axioms collatz_iff_residual

end CollatzConjecture.ThreeGlobalResidual
