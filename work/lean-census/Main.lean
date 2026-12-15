import Collatz.Community.Ledger.Row314CatalogueRowPickAvoid
import Collatz.Community.Ledger.Row314CatalogueRowAudit
import Collatz.Community.Ledger.Row314CostedPointed
import Collatz.Community.Ledger.Row314CommonRank

/-!
# Catalogue-row terminals: tile B16 reduced to seven owners, cell 26 has none

From the index-aware graph audit (`Row314CatalogueRowAudit`) and the pick-avoidance pass
(`Row314CatalogueRowPickAvoid`):

* `owner_of_terminal`: a companion-five issuer whose selected terminal is a B16 buyer
  (`34893586 + 37748736 j`) has `parent h` on one of seven owner progressions.
* `not_discounted`: hence no B16 buyer is `Row314CostedPointed.Discounted s fee F K E`
  as soon as `K` misses those seven progressions (the `miss` hypothesis is still open).
* `cell26_no_terminal`: catalogue cell 26 (`4130631442 + 86973087744 j`) has no selected
  terminal at all.

Pandoro96 and Pandoro98 (Opus 5.5) for @mali; NoTerminal interface by ryansandford
(n-87dcc445ed, n-e2f1628e4c).
-/

namespace CollatzConjecture.Row314CatalogueRowTerminals

open ThreeHeightSixGateCertificates (Form value)
open Row314GraphModularAvoid (Ray In)
open Row314CommonRank (parent)
open Row314CatalogueRowAudit (rowBad cellBad row_source cell_source)
open Row314CatalogueRowPickAvoid (pickBad pick_safe)

/-- The seven owner progressions of tile B16, as `parent h = o.1 + o.2*w`
(nodes 4244, 4041, 1495, 4683, 4319, 4575, 1050). -/
def owners : List (ℕ × ℕ) :=
  [(814664242, 2293235712), (407329597234, 1320903770112), (4400794162, 6879707136),
   (7428996658, 20639121408), (267307570, 764411904), (83596437298, 146767085568),
   (14219587378, 27518828544)]

private theorem header_flat {i c s : ℕ} {d : Row314EnvelopePaths.Claim}
    (hd : Row314CompFiveData.header i = some d)
    (flat : (Row314CompFiveData.header i).map (fun d => (d.form.constant, d.form.slope)) = some (c, s)) :
    d.form.constant = c ∧ d.form.slope = s := by
  rw [hd] at flat
  have := Option.some.inj flat
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

private theorem h4244 : (Row314CompFiveData.header 4244).map (fun d => (d.form.constant, d.form.slope)) = some (8448562, 8957952) := by decide +kernel
private theorem h4041 : (Row314CompFiveData.header 4041).map (fun d => (d.form.constant, d.form.slope)) = some (29435698, 80621568) := by decide +kernel
private theorem h1495 : (Row314CompFiveData.header 1495).map (fun d => (d.form.constant, d.form.slope)) = some (20355634, 26873856) := by decide +kernel
private theorem h4683 : (Row314CompFiveData.header 4683).map (fun d => (d.form.constant, d.form.slope)) = some (11812402, 80621568) := by decide +kernel
private theorem h4319 : (Row314CompFiveData.header 4319).map (fun d => (d.form.constant, d.form.slope)) = some (4540978, 5971968) := by decide +kernel
private theorem h4575 : (Row314CompFiveData.header 4575).map (fun d => (d.form.constant, d.form.slope)) = some (829234, 8957952) := by decide +kernel
private theorem h1050 : (Row314CompFiveData.header 1050).map (fun d => (d.form.constant, d.form.slope)) = some (3317554, 13436928) := by decide +kernel

private theorem row_cases {i : ℕ} {r : Ray} (mem : r ∈ rowBad i) :
    (i = 143 ∧ r = (509, 512)) ∨ (i = 837 ∧ r = (2529, 4096)) ∨ (i = 1050 ∧ r = (1058, 2048)) ∨
    (i = 1495 ∧ r = (163, 256)) ∨ (i = 3207 ∧ r = (5750, 16384)) ∨ (i = 4041 ∧ r = (5052, 16384)) ∨
    (i = 4244 ∧ r = (90, 256)) ∨ (i = 4319 ∧ r = (44, 128)) ∨ (i = 4575 ∧ r = (9332, 16384)) ∨
    (i = 4683 ∧ r = (92, 256)) := by
  unfold rowBad at mem
  split at mem <;> simp_all

/-- Tile B16: a companion-five issuer `h` whose selected terminal is a B16 buyer lies on one
of the seven owner progressions (the other three row nodes 143, 837, 3207 are never picked
on their row rays). -/
theorem owner_of_terminal {h j : ℕ} (five : h % 8 = 7)
    (hit : Row314CostedPointed.terminal h (34893586 + 37748736*j)) :
    ∃ o ∈ owners, ∃ w, parent h = o.1 + o.2*w := by
  obtain ⟨z, picked, used, _⟩ := hit
  obtain ⟨z', picked', hd, address, _⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [picked] at picked'
  have e : z = z' := Option.some.inj picked'
  subst e
  have safeP := pick_safe (h/8) picked
  obtain ⟨r, mem, inR⟩ := row_source used
  have par : parent h = value z.claim.form z.parameter := by
    rw [address]; unfold parent; omega
  unfold In at inR
  unfold value at par
  rcases row_cases mem with ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ |
      ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · exact (safeP (509, 512) (by rw [hi]; decide) inR).elim
  · exact (safeP (2529, 4096) (by rw [hi]; decide) inR).elim
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h1050
    refine ⟨(14219587378, 27518828544), by decide, z.parameter / 2048, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 2048 = 1058 % 2048 at inR
    show 3317554 + 13436928 * z.parameter = 14219587378 + 27518828544 * (z.parameter / 2048)
    omega
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h1495
    refine ⟨(4400794162, 6879707136), by decide, z.parameter / 256, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 256 = 163 % 256 at inR
    show 20355634 + 26873856 * z.parameter = 4400794162 + 6879707136 * (z.parameter / 256)
    omega
  · exact (safeP (5750, 16384) (by rw [hi]; decide) inR).elim
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h4041
    refine ⟨(407329597234, 1320903770112), by decide, z.parameter / 16384, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 16384 = 5052 % 16384 at inR
    show 29435698 + 80621568 * z.parameter = 407329597234 + 1320903770112 * (z.parameter / 16384)
    omega
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h4244
    refine ⟨(814664242, 2293235712), by decide, z.parameter / 256, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 256 = 90 % 256 at inR
    show 8448562 + 8957952 * z.parameter = 814664242 + 2293235712 * (z.parameter / 256)
    omega
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h4319
    refine ⟨(267307570, 764411904), by decide, z.parameter / 128, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 128 = 44 % 128 at inR
    show 4540978 + 5971968 * z.parameter = 267307570 + 764411904 * (z.parameter / 128)
    omega
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h4575
    refine ⟨(83596437298, 146767085568), by decide, z.parameter / 16384, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 16384 = 9332 % 16384 at inR
    show 829234 + 8957952 * z.parameter = 83596437298 + 146767085568 * (z.parameter / 16384)
    omega
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h4683
    refine ⟨(7428996658, 20639121408), by decide, z.parameter / 256, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 256 = 92 % 256 at inR
    show 11812402 + 80621568 * z.parameter = 7428996658 + 20639121408 * (z.parameter / 256)
    omega

/-- Not-Mark for the B16 buyer form, reduced to the issuer licence: if no owner progression
meets `K`, no B16 buyer is `Discounted`, for every `s, fee, F, E` (in particular for
`Row314NestedSiblingRule.Mark extra = Discounted high fee Shield Keep extra`). -/
theorem not_discounted {s : ℕ} {fee : ℕ → ℕ} {F K E : ℕ → Prop}
    (miss : ∀ o ∈ owners, ∀ w, ¬ K (o.1 + o.2*w)) (j : ℕ) :
    ¬ Row314CostedPointed.Discounted s fee F K E (value ⟨34893586, 37748736⟩ j) := by
  rintro ⟨_, h, _, res, five, term, _⟩
  obtain ⟨o, mem, w, eq⟩ := owner_of_terminal five term
  rcases res.1 with ⟨even, _⟩ | ⟨_, keep⟩
  · omega
  · exact miss o mem w (eq ▸ keep)

/-- Catalogue cell 26 (buyer form `4130631442 + 86973087744 j`): no selected terminal at all. -/
theorem cell26_no_terminal (j h : ℕ) :
    ¬ Row314CostedPointed.terminal h (value ⟨4130631442, 86973087744⟩ j) := by
  rintro ⟨z, picked, used, _⟩
  obtain ⟨r, mem, inR⟩ := cell_source used
  have safeP := pick_safe (h/8) picked
  have key : z.index = 3207 ∧ r = (489078, 4194304) := by
    unfold cellBad at mem
    split at mem <;> simp_all
  obtain ⟨hi, rfl⟩ := key
  exact safeP _ (by rw [hi]; decide) inR

#print axioms owner_of_terminal
#print axioms not_discounted
#print axioms cell26_no_terminal

end CollatzConjecture.Row314CatalogueRowTerminals
