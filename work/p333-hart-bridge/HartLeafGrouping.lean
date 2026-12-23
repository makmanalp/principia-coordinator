import Collatz.Community.Ledger.HartLeafSteering

/-!
# Hart Part II §6, #501 L5: leaf grouping (Pandoro333)

The `J`-block steering run (`SteerParams.trackBlocks`) reads only the bits it consumes: one block
reads the low `oneBlockLen st` bits of its input (`oneBlock_mod`, from `runOrd_mod`), and the next
block reads the input shifted by that many bits. Hence two residue classes `h, h'` (mod
`M^J 2^{L₁ J}`) with the same residue mod `M^J` whose class bits agree on the `leafBits J h` bits
read have the same leaf state and the same `leafBits` (`leaf_congr`). This lets the x → leaf bridge
count each leaf once instead of once per residue class.
-/

namespace CollatzConjecture.AffineCriterion

namespace SteerParams

variable {P Q : AffineForm} (sp : SteerParams P Q)

/-- One block reads only the low `oneBlockLen st` bits of its input. -/
theorem oneBlock_mod (J : ℕ) (st : ArmState) (a : ℕ) :
    sp.oneBlock J st (a % 2 ^ sp.oneBlockLen st) = sp.oneBlock J st a := by
  unfold oneBlock oneBlockLen
  by_cases hm : st.merged = true
  · simp [hm]
  · by_cases hs : sp.inSmallSet st = true
    · simp only [hm, hs, ↓reduceIte, Bool.false_eq_true]
      exact runOrd_mod _ _ _ _ _
    · simp only [hm, hs, ↓reduceIte, Bool.false_eq_true]
      unfold usualBlock
      rw [runOrd_mod]

theorem oneBlock_congr (J : ℕ) (st : ArmState) {a a' : ℕ}
    (h : a % 2 ^ sp.oneBlockLen st = a' % 2 ^ sp.oneBlockLen st) :
    sp.oneBlock J st a = sp.oneBlock J st a' := by
  rw [← sp.oneBlock_mod J st a, h, sp.oneBlock_mod]

theorem mod_two_pow_split {a a' L R : ℕ} (h : a % 2 ^ (L + R) = a' % 2 ^ (L + R)) :
    a % 2 ^ L = a' % 2 ^ L ∧ (a / 2 ^ L) % 2 ^ R = (a' / 2 ^ L) % 2 ^ R := by
  have hd : 2 ^ L ∣ 2 ^ (L + R) := pow_dvd_pow 2 (Nat.le_add_right L R)
  refine ⟨?_, ?_⟩
  · rw [← Nat.mod_mod_of_dvd a hd, ← Nat.mod_mod_of_dvd a' hd, h]
  · rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_add, h]

/-- **`trackBlocks` reads only the bits it consumes.** If `a` and `a'` agree modulo
`2^(T - t)`, where `T` is the bit counter after the `m` blocks run on `a`, then the runs on `a`
and `a'` end in the same state with the same bit counter. -/
theorem trackBlocks_congr (J : ℕ) : ∀ (m : ℕ) (st : ArmState) (a a' t : ℕ),
    a % 2 ^ ((sp.trackBlocks J m st a t).2.2 - t) =
      a' % 2 ^ ((sp.trackBlocks J m st a t).2.2 - t) →
    (sp.trackBlocks J m st a' t).1 = (sp.trackBlocks J m st a t).1 ∧
    (sp.trackBlocks J m st a' t).2.2 = (sp.trackBlocks J m st a t).2.2
  | 0, _, _, _, _, _ => ⟨rfl, rfl⟩
  | m + 1, st, a, a', t, h => by
    have e : ∀ b, sp.trackBlocks J (m + 1) st b t = sp.trackBlocks J m (sp.oneBlock J st b)
        (b / 2 ^ sp.oneBlockLen st) (t + sp.oneBlockLen st) := fun _ => rfl
    rw [e a] at h
    rw [e a, e a']
    have hge := (sp.trackBlocks_rest J m (sp.oneBlock J st a) (a / 2 ^ sp.oneBlockLen st)
      (t + sp.oneBlockLen st)).1
    set T := (sp.trackBlocks J m (sp.oneBlock J st a) (a / 2 ^ sp.oneBlockLen st)
      (t + sp.oneBlockLen st)).2.2 with hT
    have hsplit : T - t = sp.oneBlockLen st + (T - (t + sp.oneBlockLen st)) := by omega
    rw [hsplit] at h
    obtain ⟨hlo, hhi⟩ := mod_two_pow_split h
    rw [sp.oneBlock_congr J st hlo.symm]
    exact trackBlocks_congr J m _ _ _ _ hhi
    -- note: `hhi` is stated with `T`, the counter of the run on `a`

/-- **Leaf grouping.** Two residue classes `h, h'` with the same residue mod `M^J` whose
class bits `h / M^J` agree on the `leafBits J h` bits the `J` blocks read have the same leaf
state and the same number of consumed bits. -/
theorem leaf_congr (J h h' : ℕ) (hr : h % sp.D.M ^ J = h' % sp.D.M ^ J)
    (ha : h / sp.D.M ^ J % 2 ^ sp.leafBits J h = h' / sp.D.M ^ J % 2 ^ sp.leafBits J h) :
    sp.leafState J h' = sp.leafState J h ∧ sp.leafBits J h' = sp.leafBits J h := by
  have key := sp.trackBlocks_congr J J (sp.initState J (h % sp.D.M ^ J)) (h / sp.D.M ^ J)
    (h' / sp.D.M ^ J) 0 (by simpa [leafBits] using ha)
  unfold leafState leafBits
  rw [← hr, ← sp.trackBlocks_fst, ← sp.trackBlocks_fst]
  exact key

end SteerParams

end CollatzConjecture.AffineCriterion
