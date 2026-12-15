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

open private prior44 tree44 prior46 tree46 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices44 choices46 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

theorem c4244_46_0 : chart Row314CompFiveData.header prior46 tree46 root46 3666 3888 =
    some (.prior 0 1222 1296) := by
  decide +kernel

theorem c4244_44_1 : chart Row314CompFiveData.header prior44 tree44 root44 1222 1296 =
    some (.leaf 4244 8448562 8957952 7398984416486396825261951395659695844009975118554 0 1) := by
  decide +kernel

theorem pick_4244 (w : ℕ) : pick (3666 + 3888*w) =
    some ⟨4244, ⟨⟨8448562, 8957952⟩, 7398984416486396825261951395659695844009975118554⟩, w⟩ := by
  show take46 (3666 + 3888*w) = _
  rw [show take46 (3666 + 3888*w) = take44 (1222 + 1296*w) from
    (chart_sound (early := choices46) c4244_46_0 w).trans (Landing.run_prior rfl w)]
  rw [show take44 (1222 + 1296*w) = _ from chart_sound (early := choices44) c4244_44_1 w]
  simp only [Landing.run, Nat.zero_add, Nat.one_mul]

end CollatzConjecture.Row314PickCharts
