import Collatz.Community.Ledger.LinkReachWall
import Collatz.Community.Ledger.Row314CommonRank

/-!
# What a label-uniform tripling callback proves, on every rank

The tripling line asks, for `b ≡ 1 mod 9`, for the callback
`TriplingAgreementBelowWith W P b → (P b ↔ P (9b-1))`, and the campaign proves callbacks for
**every** shortcut-invariant label `P` (so that they compose on one rank `W`).

`Uniform W b` is that requirement at one caller `b`. This file determines it exactly:

* `uniform_of_meets`: if the shortcut orbits of `b` and `9b-1` meet, the callback holds at `b`
  on every rank (this is the gate-free case).
* `meets_of_uniform`: if the orbits of `c` and `9c-1` meet at every helper site `c` cheaper
  than `b`, then a label-uniform callback at `b` **forces** the orbits of `b` and `9b-1` to
  meet. The witness label is `P := Meets b`.
* `rank_wall`: for every `W : ℕ → ℕ`, if some `b ≡ 1 mod 9` has non-meeting arms, then a
  `W`-minimal such `b` has no label-uniform callback.
* `all_uniform_iff_all_meet`: on every rank, all callbacks hold label-uniformly ⇔ the arms
  `b`, `9b-1` meet for every `b ≡ 1 mod 9`. The right-hand side does not mention `W`.
* `meets_of_collatz`: the meetings follow from Collatz, so this is no obstruction to the
  theorem, only to the method: the content of a full set of label-uniform callbacks is
  exactly "the orbits of `b` and `9b-1` meet", and a gate at a cheaper site can only be
  used where the meeting at that site is already a theorem.
* `row314_callback_forces_meet`: the same at a row-314 caller `82+288h`, in the types of
  `Row314CommonRank`.

Consequence for a search on a fixed rank: a cell of callers is closed by gated words exactly
when the meeting `Meets b (9b-1)` is derivable on it; raising or lowering prices changes which
sites may be called, never what has to be true at the caller.
-/

namespace CollatzConjecture.TriplingRankWall

open LinkReachWall (Meets meets_refl meets_symm meets_trans)
open OneFamilyPaperSourceAdapter

/-- The callback at `b` on the rank `W`, for every shortcut-invariant label. -/
def Uniform (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    TriplingAgreementBelowWith W P b → (P b ↔ P (9 * b - 1))

theorem meets_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a b : ℕ}
    (m : Meets a b) : P a ↔ P b := by
  obtain ⟨s, t, h⟩ := m
  exact ⟨LinkOddSixtyFour.meet_imp inv h, LinkOddSixtyFour.meet_imp inv h.symm⟩

theorem meets_invariant (b n : ℕ) : Meets b n ↔ Meets b (shortcutStep n) :=
  ⟨fun h => meets_trans h (⟨1, 0, rfl⟩ : Meets n (shortcutStep n)),
    fun h => meets_trans h (⟨0, 1, rfl⟩ : Meets (shortcutStep n) n)⟩

theorem uniform_of_meets {W : ℕ → ℕ} {b : ℕ} (m : Meets b (9 * b - 1)) : Uniform W b :=
  fun _ inv _ => meets_label inv m

/-- If the arms meet at every cheaper site, a label-uniform callback forces a meeting. -/
theorem meets_of_uniform {W : ℕ → ℕ} {b : ℕ}
    (below : ∀ c, 0 < c → c % 9 = 1 → W c < W b → Meets c (9 * c - 1))
    (u : Uniform W b) : Meets b (9 * b - 1) :=
  (u (Meets b) (meets_invariant b)
    (fun c cp cr lt =>
      ⟨fun h => meets_trans h (below c cp cr lt),
        fun h => meets_trans h (meets_symm (below c cp cr lt))⟩)).mp (meets_refl b)

theorem uniform_iff_meets {W : ℕ → ℕ} {b : ℕ}
    (below : ∀ c, 0 < c → c % 9 = 1 → W c < W b → Meets c (9 * c - 1)) :
    Uniform W b ↔ Meets b (9 * b - 1) :=
  ⟨meets_of_uniform below, uniform_of_meets⟩

/-- **The wall on every rank.** -/
theorem rank_wall (W : ℕ → ℕ) (h : ∃ b, 0 < b ∧ b % 9 = 1 ∧ ¬ Meets b (9 * b - 1)) :
    ∃ b, 0 < b ∧ b % 9 = 1 ∧ ¬ Meets b (9 * b - 1) ∧
      (∀ c, 0 < c → c % 9 = 1 → W c < W b → Meets c (9 * c - 1)) ∧ ¬ Uniform W b := by
  obtain ⟨b, ⟨bp, br, hb⟩, hmin⟩ :=
    (InvImage.wf W (wellFounded_lt (α := ℕ))).has_min
      {b | 0 < b ∧ b % 9 = 1 ∧ ¬ Meets b (9 * b - 1)} h
  have below : ∀ c, 0 < c → c % 9 = 1 → W c < W b → Meets c (9 * c - 1) := by
    intro c cp cr lt
    by_contra hn
    exact hmin c ⟨cp, cr, hn⟩ lt
  exact ⟨b, bp, br, hb, below, fun u => hb (meets_of_uniform below u)⟩

/-- On every rank: all label-uniform callbacks ⇔ all arms meet. -/
theorem all_uniform_iff_all_meet (W : ℕ → ℕ) :
    (∀ b, 0 < b → b % 9 = 1 → Uniform W b) ↔
      ∀ b, 0 < b → b % 9 = 1 → Meets b (9 * b - 1) := by
  constructor
  · intro u b bp br
    by_contra hb
    obtain ⟨c, cp, cr, _, _, hn⟩ := rank_wall W ⟨b, bp, br, hb⟩
    exact hn (u c cp cr)
  · intro m b bp br
    exact uniform_of_meets (m b bp br)

theorem meets_of_collatz (all : ∀ n, 0 < n → ReachesOne n) (b : ℕ) (bp : 0 < b) :
    Meets b (9 * b - 1) := by
  obtain ⟨s, hs⟩ := (reachesOne_iff_shortcut b).mp (all b bp)
  obtain ⟨t, ht⟩ := (reachesOne_iff_shortcut (9 * b - 1)).mp (all _ (by omega))
  exact ⟨s, t, hs.trans ht.symm⟩

theorem uniform_of_collatz (all : ∀ n, 0 < n → ReachesOne n) (W : ℕ → ℕ) (b : ℕ)
    (bp : 0 < b) : Uniform W b :=
  uniform_of_meets (meets_of_collatz all b bp)

/-- The same at a row-314 caller, in the types of `Row314CommonRank`. -/
theorem row314_callback_forces_meet {W : ℕ → ℕ} {h : ℕ}
    (below : ∀ c, 0 < c → c % 9 = 1 → W c < W (Row314CommonRank.parent h) →
      Meets c (9 * c - 1))
    (callback : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Row314CommonRank.Below W P (Row314CommonRank.parent h) →
      ThreeLowPairRank.Q P (Row314CommonRank.parent h)) :
    Meets (Row314CommonRank.parent h) (9 * Row314CommonRank.parent h - 1) :=
  meets_of_uniform below callback

#print axioms rank_wall
#print axioms all_uniform_iff_all_meet
#print axioms row314_callback_forces_meet

end CollatzConjecture.TriplingRankWall
