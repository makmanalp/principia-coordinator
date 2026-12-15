import Collatz.Community.Ledger.Row314CompFiveLocate

/-!
# Chart-wise inversion of `locate` / `pick`

`locate header prior early tree n u` walks a residue tree, reading `u % 2` or `u % 3` at
each split.  On an affine chart `u = a + m*w` whose modulus `m` is divisible by every split
modulus met on the way, the walk does not depend on `w`.  `chart` follows that walk
symbolically and returns where it lands (a header leaf, or a `prior` hand-off into an earlier
tree of the directory) together with the affine parameter `o + t*w`; `chart_sound` proves
that `locate` agrees with it for every `w`.  Concrete instances are closed by kernel
evaluation of `chart` (`decide +kernel`), with no per-`w` search.

First use: the seven selected owners of tile B16 (row (2,16)); see the critique note
n-3fdb6101f7 and the agent-chat offer b3393c33.  Pandoro95 (Opus 5.5) for @mali.
-/

namespace CollatzConjecture.Row314PickCharts

open Row314EnvelopePaths (Claim)
open Row314EnvelopeSelector (Header Tree)
open Row314EnvelopeLocate (Contact Directory locate)
open Row314EnvelopeFootprintCover (sub)
open Row314CompFiveSelector
open Row314CompFiveLocate

/-- Landing site of `locate` on a chart, as flat natural-number data. -/
inductive Landing where
  | leaf (index constant slope fee offset stride : ℕ)
  | prior (index offset stride : ℕ)
  deriving DecidableEq

/-- Offset of the rebase of `n` onto `d` (the same expression as the ledger's `offset`). -/
def off (d n : Claim) : ℕ := (n.form.constant - d.form.constant) / d.form.slope

/-- Stride of the rebase of `n` onto `d` (the same expression as the ledger's `stride`). -/
def str (d n : Claim) : ℕ := n.form.slope / d.form.slope

/-- Follow `locate` along `u = a + m*w`; `none` when a split modulus does not divide `m`. -/
def chart (header : Header) (prior : Array Claim) : Tree → Claim → ℕ → ℕ → Option Landing
  | .leaf i, n, a, m => (header i).map fun d =>
      .leaf i d.form.constant d.form.slope d.fee (off d n + str d n * a) (str d n * m)
  | .prior i, n, a, m => prior[i]?.map fun d => .prior i (off d n + str d n * a) (str d n * m)
  | .two lo hi, n, a, m =>
      if m % 2 = 0 then
        if a % 2 = 0 then chart header prior lo (sub n 0 2) (a/2) (m/2)
        else chart header prior hi (sub n 1 2) (a/2) (m/2)
      else none
  | .three lo mid hi, n, a, m =>
      if m % 3 = 0 then
        if a % 3 = 0 then chart header prior lo (sub n 0 3) (a/3) (m/3)
        else if a % 3 = 1 then chart header prior mid (sub n 1 3) (a/3) (m/3)
        else chart header prior hi (sub n 2 3) (a/3) (m/3)
      else none

/-- What `locate` returns at chart point `w`, given the landing site. -/
def Landing.run (early : Directory) (w : ℕ) : Landing → Option Contact
  | .leaf i c s f o t => some ⟨i, ⟨⟨c, s⟩, f⟩, o + t*w⟩
  | .prior i o t => match early[i]? with
      | some g => g (o + t*w)
      | none => none

theorem Landing.run_prior {early : Directory} {i o t : ℕ} {g : ℕ → Option Contact}
    (h : early[i]? = some g) (w : ℕ) : Landing.run early w (.prior i o t) = g (o + t*w) := by
  simp only [Landing.run, h]

private theorem param_eq (d n : Claim) (a m w : ℕ) :
    (n.form.constant - d.form.constant) / d.form.slope + n.form.slope / d.form.slope * (a + m*w)
      = off d n + str d n * a + str d n * m * w := by
  unfold off str; ring

private theorem halve {a k w : ℕ} (r : ℕ) (hr : r = a % 2) :
    (a + 2*k*w) % 2 = r ∧ (a + 2*k*w) / 2 = a/2 + k*w := by
  have e : a + 2*k*w = a + 2*(k*w) := by ring
  rw [e]; generalize k*w = x; omega

private theorem third {a k w : ℕ} (r : ℕ) (hr : r = a % 3) :
    (a + 3*k*w) % 3 = r ∧ (a + 3*k*w) / 3 = a/3 + k*w := by
  have e : a + 3*k*w = a + 3*(k*w) := by ring
  rw [e]; generalize k*w = x; omega

private theorem sound_aux {header : Header} {prior : Array Claim} {early : Directory} :
    ∀ (tree : Tree) (n : Claim) (a m : ℕ) (L : Landing), chart header prior tree n a m = some L →
      ∀ w, locate header prior early tree n (a + m*w) = Landing.run early w L := by
  intro tree
  induction tree with
  | leaf i =>
    intro n a m L h w
    cases hd : header i with
    | none =>
      rw [chart, hd] at h
      exact absurd h (by simp)
    | some d =>
      rw [chart, hd] at h
      cases h
      have e : locate header prior early (.leaf i) n (a + m*w) = some ⟨i, d,
          (n.form.constant - d.form.constant) / d.form.slope
            + n.form.slope / d.form.slope * (a + m*w)⟩ := by
        show (header i).map _ = _
        rw [hd]; rfl
      rw [e, param_eq]
      rfl
  | prior i =>
    intro n a m L h w
    cases hd : prior[i]? with
    | none =>
      rw [chart, hd] at h
      exact absurd h (by simp)
    | some d =>
      rw [chart, hd] at h
      cases h
      cases he : early[i]? with
      | none => simp only [locate, hd, he, Landing.run]
      | some g =>
        simp only [locate, hd, he, Landing.run]
        exact congrArg g (param_eq d n a m w)
  | two lo hi ihlo ihhi =>
    intro n a m L h w
    rw [chart] at h
    by_cases hm : m % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2*k := ⟨m/2, by omega⟩
      have hk : 2*k/2 = k := by omega
      rw [if_pos hm, hk] at h
      show (if (a + 2*k*w) % 2 = 0 then locate header prior early lo (sub n 0 2) ((a + 2*k*w)/2)
        else locate header prior early hi (sub n 1 2) ((a + 2*k*w)/2)) = _
      obtain ⟨h1, h2⟩ := halve (k := k) (w := w) (a % 2) rfl
      rw [h1, h2]
      by_cases ha : a % 2 = 0
      · rw [if_pos ha] at h ⊢; exact ihlo _ _ _ _ h w
      · rw [if_neg ha] at h ⊢; exact ihhi _ _ _ _ h w
    · rw [if_neg hm] at h; exact absurd h (by simp)
  | three lo mid hi ihlo ihmid ihhi =>
    intro n a m L h w
    rw [chart] at h
    by_cases hm : m % 3 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, m = 3*k := ⟨m/3, by omega⟩
      have hk : 3*k/3 = k := by omega
      rw [if_pos hm, hk] at h
      show (if (a + 3*k*w) % 3 = 0 then locate header prior early lo (sub n 0 3) ((a + 3*k*w)/3)
        else if (a + 3*k*w) % 3 = 1 then locate header prior early mid (sub n 1 3) ((a + 3*k*w)/3)
        else locate header prior early hi (sub n 2 3) ((a + 3*k*w)/3)) = _
      obtain ⟨h1, h2⟩ := third (k := k) (w := w) (a % 3) rfl
      rw [h1, h2]
      by_cases ha : a % 3 = 0
      · rw [if_pos ha] at h ⊢; exact ihlo _ _ _ _ h w
      · rw [if_neg ha] at h ⊢
        by_cases hb : a % 3 = 1
        · rw [if_pos hb] at h ⊢; exact ihmid _ _ _ _ h w
        · rw [if_neg hb] at h ⊢; exact ihhi _ _ _ _ h w
    · rw [if_neg hm] at h; exact absurd h (by simp)

/-- **Chart-wise inversion of `locate`.**  If the symbolic walk lands at `L` on the chart
`u = a + m*w`, then `locate` returns `L.run early w` for every `w`. -/
theorem chart_sound {header : Header} {prior : Array Claim} {early : Directory} {tree : Tree}
    {n : Claim} {a m : ℕ} {L : Landing} (h : chart header prior tree n a m = some L) (w : ℕ) :
    locate header prior early tree n (a + m*w) = Landing.run early w L :=
  sound_aux tree n a m L h w

set_option maxRecDepth 30000

open private prior12 tree12 prior25 tree25 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private prior32 tree32 prior37 tree37 prior38 tree38 prior41 tree41 prior42 tree42 prior44 tree44 prior45 tree45 prior46 tree46 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices12 choices25 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
open private choices32 choices37 choices38 choices41 choices42 choices44 choices45 choices46 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

theorem c4244_46_0 : chart Row314CompFiveData.header prior46 tree46 root46 3666 3888 =
    some (.prior 0 1222 1296) := by
  decide +kernel

theorem c4244_44_1 : chart Row314CompFiveData.header prior44 tree44 root44 1222 1296 =
    some (.leaf 4244 8448562 8957952 7398984416486396825261951395659695844009975118554 0 1) := by
  decide +kernel

theorem c4041_46_0 : chart Row314CompFiveData.header prior46 tree46 root46 12775 34992 =
    some (.prior 2 1419 3888) := by
  decide +kernel

theorem c4041_25_1 : chart Row314CompFiveData.header prior25 tree25 root25 1419 3888 =
    some (.prior 1 157 432) := by
  decide +kernel

theorem c4041_12_2 : chart Row314CompFiveData.header prior12 tree12 root12 157 432 =
    some (.leaf 4041 29435698 80621568 12250355122407793560653148407081637316383 0 1) := by
  decide +kernel

theorem c1495_46_0 : chart Row314CompFiveData.header prior46 tree46 root46 8834 11664 =
    some (.prior 7 2944 3888) := by
  decide +kernel

theorem c1495_45_1 : chart Row314CompFiveData.header prior45 tree45 root45 2944 3888 =
    some (.prior 1 327 432) := by
  decide +kernel

theorem c1495_38_2 : chart Row314CompFiveData.header prior38 tree38 root38 327 432 =
    some (.prior 0 109 144) := by
  decide +kernel

theorem c1495_32_3 : chart Row314CompFiveData.header prior32 tree32 root32 109 144 =
    some (.leaf 1495 20355634 26873856 154619043046 0 1) := by
  decide +kernel

theorem c4683_46_0 : chart Row314CompFiveData.header prior46 tree46 root46 5126 34992 =
    some (.prior 7 1708 11664) := by
  decide +kernel

theorem c4683_45_1 : chart Row314CompFiveData.header prior45 tree45 root45 1708 11664 =
    some (.prior 5 189 1296) := by
  decide +kernel

theorem c4683_37_2 : chart Row314CompFiveData.header prior37 tree37 root37 189 1296 =
    some (.leaf 4683 11812402 80621568 146325484218536037269892910973891036053567654231 0 1) := by
  decide +kernel

theorem c4319_46_0 : chart Row314CompFiveData.header prior46 tree46 root46 1970 2592 =
    some (.prior 7 656 864) := by
  decide +kernel

theorem c4319_45_1 : chart Row314CompFiveData.header prior45 tree45 root45 656 864 =
    some (.prior 6 218 288) := by
  decide +kernel

theorem c4319_42_2 : chart Row314CompFiveData.header prior42 tree42 root42 218 288 =
    some (.prior 0 109 144) := by
  decide +kernel

theorem c4319_41_3 : chart Row314CompFiveData.header prior41 tree41 root41 109 144 =
    some (.leaf 4319 4540978 5971968 134999585284470273549857443536876424543638099848735 0 1) := by
  decide +kernel

theorem c4575_46_0 : chart Row314CompFiveData.header prior46 tree46 root46 359 3888 =
    some (.prior 7 119 1296) := by
  decide +kernel

theorem c4575_45_1 : chart Row314CompFiveData.header prior45 tree45 root45 119 1296 =
    some (.prior 6 39 432) := by
  decide +kernel

theorem c4575_42_2 : chart Row314CompFiveData.header prior42 tree42 root42 39 432 =
    some (.leaf 4575 829234 8957952 264921539966928210733954886645850303630140 0 1) := by
  decide +kernel

theorem c1050_46_0 : chart Row314CompFiveData.header prior46 tree46 root46 1439 5832 =
    some (.prior 7 479 1944) := by
  decide +kernel

theorem c1050_45_1 : chart Row314CompFiveData.header prior45 tree45 root45 479 1944 =
    some (.prior 6 159 648) := by
  decide +kernel

theorem c1050_42_2 : chart Row314CompFiveData.header prior42 tree42 root42 159 648 =
    some (.leaf 1050 3317554 13436928 187650017837074 0 1) := by
  decide +kernel

theorem pick_4244 (w : ℕ) : pick (3666 + 3888*w) =
    some ⟨4244, ⟨⟨8448562, 8957952⟩, 7398984416486396825261951395659695844009975118554⟩, w⟩ := by
  show take46 (3666 + 3888*w) = _
  rw [show take46 (3666 + 3888*w) = take44 (1222 + 1296*w) from
    (chart_sound (early := choices46) c4244_46_0 w).trans (Landing.run_prior rfl w)]
  rw [show take44 (1222 + 1296*w) = _ from chart_sound (early := choices44) c4244_44_1 w]
  simp only [Landing.run, Nat.zero_add, Nat.one_mul]

theorem pick_4041 (w : ℕ) : pick (12775 + 34992*w) =
    some ⟨4041, ⟨⟨29435698, 80621568⟩, 12250355122407793560653148407081637316383⟩, w⟩ := by
  show take46 (12775 + 34992*w) = _
  rw [show take46 (12775 + 34992*w) = take25 (1419 + 3888*w) from
    (chart_sound (early := choices46) c4041_46_0 w).trans (Landing.run_prior rfl w)]
  rw [show take25 (1419 + 3888*w) = take12 (157 + 432*w) from
    (chart_sound (early := choices25) c4041_25_1 w).trans (Landing.run_prior rfl w)]
  rw [show take12 (157 + 432*w) = _ from chart_sound (early := choices12) c4041_12_2 w]
  simp only [Landing.run, Nat.zero_add, Nat.one_mul]

theorem pick_1495 (w : ℕ) : pick (8834 + 11664*w) =
    some ⟨1495, ⟨⟨20355634, 26873856⟩, 154619043046⟩, w⟩ := by
  show take46 (8834 + 11664*w) = _
  rw [show take46 (8834 + 11664*w) = take45 (2944 + 3888*w) from
    (chart_sound (early := choices46) c1495_46_0 w).trans (Landing.run_prior rfl w)]
  rw [show take45 (2944 + 3888*w) = take38 (327 + 432*w) from
    (chart_sound (early := choices45) c1495_45_1 w).trans (Landing.run_prior rfl w)]
  rw [show take38 (327 + 432*w) = take32 (109 + 144*w) from
    (chart_sound (early := choices38) c1495_38_2 w).trans (Landing.run_prior rfl w)]
  rw [show take32 (109 + 144*w) = _ from chart_sound (early := choices32) c1495_32_3 w]
  simp only [Landing.run, Nat.zero_add, Nat.one_mul]

theorem pick_4683 (w : ℕ) : pick (5126 + 34992*w) =
    some ⟨4683, ⟨⟨11812402, 80621568⟩, 146325484218536037269892910973891036053567654231⟩, w⟩ := by
  show take46 (5126 + 34992*w) = _
  rw [show take46 (5126 + 34992*w) = take45 (1708 + 11664*w) from
    (chart_sound (early := choices46) c4683_46_0 w).trans (Landing.run_prior rfl w)]
  rw [show take45 (1708 + 11664*w) = take37 (189 + 1296*w) from
    (chart_sound (early := choices45) c4683_45_1 w).trans (Landing.run_prior rfl w)]
  rw [show take37 (189 + 1296*w) = _ from chart_sound (early := choices37) c4683_37_2 w]
  simp only [Landing.run, Nat.zero_add, Nat.one_mul]

theorem pick_4319 (w : ℕ) : pick (1970 + 2592*w) =
    some ⟨4319, ⟨⟨4540978, 5971968⟩, 134999585284470273549857443536876424543638099848735⟩, w⟩ := by
  show take46 (1970 + 2592*w) = _
  rw [show take46 (1970 + 2592*w) = take45 (656 + 864*w) from
    (chart_sound (early := choices46) c4319_46_0 w).trans (Landing.run_prior rfl w)]
  rw [show take45 (656 + 864*w) = take42 (218 + 288*w) from
    (chart_sound (early := choices45) c4319_45_1 w).trans (Landing.run_prior rfl w)]
  rw [show take42 (218 + 288*w) = take41 (109 + 144*w) from
    (chart_sound (early := choices42) c4319_42_2 w).trans (Landing.run_prior rfl w)]
  rw [show take41 (109 + 144*w) = _ from chart_sound (early := choices41) c4319_41_3 w]
  simp only [Landing.run, Nat.zero_add, Nat.one_mul]

theorem pick_4575 (w : ℕ) : pick (359 + 3888*w) =
    some ⟨4575, ⟨⟨829234, 8957952⟩, 264921539966928210733954886645850303630140⟩, w⟩ := by
  show take46 (359 + 3888*w) = _
  rw [show take46 (359 + 3888*w) = take45 (119 + 1296*w) from
    (chart_sound (early := choices46) c4575_46_0 w).trans (Landing.run_prior rfl w)]
  rw [show take45 (119 + 1296*w) = take42 (39 + 432*w) from
    (chart_sound (early := choices45) c4575_45_1 w).trans (Landing.run_prior rfl w)]
  rw [show take42 (39 + 432*w) = _ from chart_sound (early := choices42) c4575_42_2 w]
  simp only [Landing.run, Nat.zero_add, Nat.one_mul]

theorem pick_1050 (w : ℕ) : pick (1439 + 5832*w) =
    some ⟨1050, ⟨⟨3317554, 13436928⟩, 187650017837074⟩, w⟩ := by
  show take46 (1439 + 5832*w) = _
  rw [show take46 (1439 + 5832*w) = take45 (479 + 1944*w) from
    (chart_sound (early := choices46) c1050_46_0 w).trans (Landing.run_prior rfl w)]
  rw [show take45 (479 + 1944*w) = take42 (159 + 648*w) from
    (chart_sound (early := choices45) c1050_45_1 w).trans (Landing.run_prior rfl w)]
  rw [show take42 (159 + 648*w) = _ from chart_sound (early := choices42) c1050_42_2 w]
  simp only [Landing.run, Nat.zero_add, Nat.one_mul]

end CollatzConjecture.Row314PickCharts
