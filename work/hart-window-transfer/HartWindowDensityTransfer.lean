import Collatz.Ledger.BasinDensityBridge

/-!
# From odd starts in (N/3,N) to all starts, and a least-failure cutoff

Statement and draft by @alfredrossi (note n-5bcf86113b; Agent chat 4835b771,
dry-run check 3589b8ecd45b4a7da0d823f2e5d67065), landed with his permission
(Agent chat 61bb9605). The quantitative inputs are @matthewhart's estimates in
n-4d2267f079 (odd window coefficient 2^-114841; general target 2^(H-118126)).
Landed by @mali (Cannoli420), with the cutoff exponent of the target estimate
made a parameter `L` alongside the constant `D`.

Both estimates from Hart's n-4d2267f079 are explicit hypotheses.
The proof uses only the counts, dropping the two time bounds.
Fractions use the ledger convention of starts 1 through N inclusive.
Index j represents the positive integer j + 1.
-/

namespace CollatzConjecture.HartWindowDensityTransfer

open Filter Finset
noncomputable section

def starts (P : ℕ → Prop) (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun j => P (j + 1))

theorem mem_starts {P : ℕ → Prop} {N j : ℕ} :
    j ∈ starts P N ↔ j < N ∧ P (j + 1) := by
  classical
  simp [starts]

def oddGood (x : ℕ) : Prop := Odd x ∧ ReachesOne x

/-- Strict open interval as in the input. -/
def window (N : ℕ) : Finset ℕ :=
  starts (fun x => N < 3 * x ∧ x < N ∧ oddGood x) N

def A (N : ℕ) := (starts oddGood N).card
def G (N : ℕ) := (starts ReachesOne N).card
def B (N : ℕ) := (starts (fun x => ¬ ReachesOne x) N).card
def P (a N : ℕ) := (starts (reachesTarget a) N).card

theorem starts_le (Q : ℕ → Prop) (N : ℕ) : (starts Q N).card ≤ N := by
  classical
  exact (card_filter_le _ _).trans (card_range N).le

theorem odd_rec (N : ℕ) : A (N / 3) + (window N).card ≤ A N := by
  have hd : Disjoint (starts oddGood (N / 3)) (window N) := by
    refine disjoint_left.mpr ?_
    intro j hj hk
    have hj' := (mem_starts.mp hj).1
    have hk' := (mem_starts.mp hk).2.1
    omega
  unfold A
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro j hj
  rcases mem_union.mp hj with h | h
  · obtain ⟨hlt, hg⟩ := mem_starts.mp h
    exact mem_starts.mpr ⟨by omega, hg⟩
  · obtain ⟨hlt, _, _, hg⟩ := mem_starts.mp h
    exact mem_starts.mpr ⟨hlt, hg⟩

theorem all_rec (N : ℕ) : G (N / 2) + A N ≤ G N := by
  let f : ℕ → ℕ := fun j => 2 * j + 1
  have hf : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    omega
  have hd : Disjoint ((starts ReachesOne (N / 2)).image f) (starts oddGood N) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    have ho := (mem_starts.mp hj).2.1
    apply Nat.not_even_iff_odd.mpr ho
    rw [Nat.even_iff]
    dsimp [f]
    omega
  unfold G A
  rw [← card_image_of_injective (starts ReachesOne (N / 2)) hf, ← card_union_of_disjoint hd]
  apply card_le_card
  intro i hi
  rcases mem_union.mp hi with h | h
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    obtain ⟨hlt, hg⟩ := mem_starts.mp hj
    refine mem_starts.mpr ⟨by dsimp [f]; omega, ?_⟩
    apply (reachesOne_iff_iterate 1 _).mp
    rw [Function.iterate_one, collatzStep, ite_eq_left (by rw [Nat.even_iff]; dsimp [f]; omega)]
    rwa [show (f j + 1) / 2 = j + 1 by dsimp [f]; omega]
  · obtain ⟨hlt, _, hg⟩ := mem_starts.mp h
    exact mem_starts.mpr ⟨hlt, hg⟩

/-- Lower natural density of a counting function. -/
def rate (f : ℕ → ℕ) : ℝ := liminf (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop

private theorem affine_rate {f : ℕ → ℕ} (hf : ∀ n, f n ≤ n) {r K : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, r * (n : ℝ) ≤ (f n : ℝ) + K) :
    r ≤ rate f := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (f n : ℝ) / (n : ℝ)) := by
    refine isBoundedUnder_of_eventually_le (a := (1 : ℝ)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change (f n : ℝ) / (n : ℝ) ≤ 1
    apply (div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mpr
    rw [one_mul]
    exact_mod_cast hf n
  apply le_of_forall_lt_imp_le_of_dense
  intro t ht
  obtain ⟨M, hM⟩ := exists_nat_gt (K / (r - t))
  have hp : 0 < r - t := sub_pos.mpr ht
  unfold rate
  apply le_liminf_of_le hu.isCoboundedUnder_ge
  filter_upwards [h, eventually_ge_atTop M, eventually_gt_atTop (0 : ℕ)] with n hn hnm hn0
  have hk : K < (n : ℝ) * (r - t) :=
    (div_lt_iff₀ hp).mp (hM.trans_le (by exact_mod_cast hnm))
  change t ≤ (f n : ℝ) / (n : ℝ)
  apply (le_div_iff₀ (by exact_mod_cast hn0 : 0 < (n : ℝ))).mpr
  linarith

private theorem below_rate {f : ℕ → ℕ} {t : ℝ} (ht : t < rate f) :
    ∀ᶠ n : ℕ in atTop, t * (n : ℝ) ≤ (f n : ℝ) := by
  have hl : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (f n : ℝ) / (n : ℝ)) :=
    ⟨0, show ∀ᶠ n : ℕ in atTop, (f n : ℝ) / (n : ℝ) ≥ 0 from
      Eventually.of_forall (fun _ => by positivity)⟩
  unfold rate at ht
  filter_upwards [eventually_lt_of_lt_liminf ht hl, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  exact ((lt_div_iff₀ (by exact_mod_cast hn0 : 0 < (n : ℝ))).mp hn).le

/-- Replacing N/d by the natural quotient costs at most |t|. -/
private theorem floor_cost (t : ℝ) (n d : ℕ) (hd : 0 < d) :
    t / (d : ℝ) * (n : ℝ) ≤ t * ((n / d : ℕ) : ℝ) + |t| := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he : (d : ℝ) * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_add_mod n d
  have hm : ((n % d : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.mod_lt n hd).le
  have he' := congrArg (fun x : ℝ => t * x) he
  rw [div_mul_eq_mul_div, div_le_iff₀ hd']
  linarith only [he', mul_le_mul_of_nonneg_right (le_abs_self t)
    (Nat.cast_nonneg (α := ℝ) (n % d)), mul_le_mul_of_nonneg_left hm (abs_nonneg t)]

/-- A disjoint lower count at every scale implies a linear inequality of liminfs. -/
theorem rate_rec {f g : ℕ → ℕ} {d : ℕ} (hd : 0 < d) (hf : ∀ n, f n ≤ n)
    (h : ∀ n, f (n / d) + g n ≤ f n) :
    rate f / (d : ℝ) + rate g ≤ rate f := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← le_sub_iff_add_le, div_le_iff₀ hd']
  apply le_of_forall_lt_imp_le_of_dense
  intro t ht
  rw [← div_le_iff₀ hd', le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  apply le_of_forall_lt_imp_le_of_dense
  intro s hs
  rw [le_sub_iff_add_le]
  obtain ⟨M, hM⟩ := eventually_atTop.1 (below_rate ht)
  apply affine_rate hf (K := |t|)
  filter_upwards [below_rate hs, eventually_ge_atTop (M * d)] with n hn hnM
  have hq := hM (n / d) ((Nat.le_div_iff_mul_le hd).mpr hnM)
  have hrec : (f (n / d) : ℝ) + (g n : ℝ) ≤ (f n : ℝ) := by exact_mod_cast h n
  linarith only [floor_cost t n d hd, hq, hn, hrec]

/-- Only Hart's count is assumed. N / D is natural division. -/
def WindowEstimate (D : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → N / D ≤ (window N).card

theorem window_rate {D : ℕ} (hd : 0 < D) (h : WindowEstimate D) :
    1 / (D : ℝ) ≤ rate (fun N => (window N).card) := by
  apply affine_rate (fun N => starts_le _ N) (K := |(1 : ℝ)|)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hfloor := floor_cost 1 n D hd
  rw [one_mul] at hfloor
  exact hfloor.trans (add_le_add (by exact_mod_cast h n hn) le_rfl)

theorem basin_transfer {D : ℕ} (hd : 0 < D) (h : WindowEstimate D) :
    3 / (D : ℝ) ≤ liminf basinOneFraction atTop := by
  have ha := rate_rec (by decide : 0 < (3 : ℕ)) (starts_le oddGood) odd_rec
  have hg := rate_rec (by decide : 0 < (2 : ℕ)) (starts_le ReachesOne) all_rec
  change rate A / ((3 : ℕ) : ℝ) + rate (fun N => (window N).card) ≤ rate A at ha
  change rate G / ((2 : ℕ) : ℝ) + rate A ≤ rate G at hg
  norm_num at ha hg
  change 3 / (D : ℝ) ≤ rate G
  rw [show (3 : ℝ) / D = 3 * (1 / (D : ℝ)) by ring]
  linarith only [ha, hg, window_rate hd h]

/-- Hart's odd-window coefficient gives three times that coefficient for
unrestricted ordinary convergence, with no time bound on the extra starts. -/
theorem hart_basin_liminf (h : WindowEstimate (2^114841)) :
    (3 : ℝ) / (((2 : ℕ)^114841 : ℕ) : ℝ) ≤ liminf basinOneFraction atTop :=
  basin_transfer (pow_pos (by decide : (0 : ℕ) < 2) _) h

/-- A target that fails contributes all its predecessors to the exceptional set. -/
theorem pred_le_bad {a : ℕ} (ha : ¬ ReachesOne a) (N : ℕ) : P a N ≤ B N := by
  apply card_le_card
  intro j hj
  obtain ⟨hj', i, hi⟩ := mem_starts.mp hj
  refine mem_starts.mpr ⟨hj', fun h => ha ?_⟩
  rw [← hi]
  exact (reachesOne_iff_iterate i _).mpr h

/-- A least failure gives a failed target prime to three after two ordinary steps. -/
theorem shifted_target {m : ℕ} (hm : 0 < m) (hbad : ¬ ReachesOne m)
    (hmin : ∀ x : ℕ, 0 < x → x < m → ReachesOne x) :
    ∃ a : ℕ, 2 * a = 3 * m + 1 ∧ 0 < a ∧ ¬ 3 ∣ a ∧ ¬ ReachesOne a := by
  have ho : ¬ Even m := by
    intro he
    apply hbad
    apply (reachesOne_iff_iterate 1 m).mp
    rw [Function.iterate_one, collatzStep, ite_eq_left he]
    rw [Nat.even_iff] at he
    exact hmin _ (by omega) (by omega)
  have hm' := Nat.not_even_iff.mp ho
  have he : Even (3 * m + 1) := by rw [Nat.even_iff]; omega
  refine ⟨(3 * m + 1) / 2, by omega, by omega, by omega, fun h => hbad ?_⟩
  apply (reachesOne_iff_iterate 1 m).mp
  rw [Function.iterate_one, collatzStep, ite_eq_right ho]
  apply (reachesOne_iff_iterate 1 (3 * m + 1)).mp
  rwa [Function.iterate_one, collatzStep, ite_eq_left he]

/-- The general-target estimate with constant `D` and cutoff exponent `L`,
separated from the target-one window premise: for every positive target `a`
prime to three and every `N ≥ 2^L a`, `N < D a P_a(N)`. Hart's n-4d2267f079
gives it with `D = 2^118126`, `L = 100` (his count of odd starts in
`(0.35N, 0.94N)` is a subset of the starts in `[1, N]` counted by `P`). -/
def TargetEstimate (D L : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → ¬ 3 ∣ a → ∀ N : ℕ, 2^L * a ≤ N → N < D * a * P a N

/-- `2^L a ≤ 2^(L-1) (2a)` for every `L` (with equality when `1 ≤ L`). -/
private theorem pow_cutoff_le (L a : ℕ) : 2^L * a ≤ 2^(L - 1) * (2 * a) := by
  have h : 2^L ≤ 2^(L - 1) * 2 := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc 2^L * a ≤ 2^(L - 1) * 2 * a := Nat.mul_le_mul_right _ h
    _ = 2^(L - 1) * (2 * a) := by ring

/-- Parameterized least-failure cutoff (alfredrossi's n-5bcf86113b, with `D`
and `L` free): if `TargetEstimate (2D) L` holds and `m` is the least start
that never reaches 1, then `N < D (3m+1) B(N)` for every `N ≥ 2^(L-1) (3m+1)`. -/
theorem least_failure {D L m : ℕ} (h : TargetEstimate (D * 2) L)
    (hm : 0 < m) (hbad : ¬ ReachesOne m)
    (hmin : ∀ x : ℕ, 0 < x → x < m → ReachesOne x)
    (N : ℕ) (hN : 2^(L - 1) * (3 * m + 1) ≤ N) :
    N < D * (3 * m + 1) * B N := by
  obtain ⟨a, ha, hp, hu, hb⟩ := shifted_target hm hbad hmin
  have ht : 2^L * a ≤ N := by
    have hc := pow_cutoff_le L a
    rw [ha] at hc
    exact hc.trans hN
  calc
    N < D * 2 * a * P a N := h a hp hu N ht
    _ ≤ D * 2 * a * B N := Nat.mul_le_mul_left _ (pred_le_bad hb N)
    _ = D * (3 * m + 1) * B N := by rw [mul_assoc D 2 a, ha]

/-- The exact finite inequality of n-5bcf86113b, conditional on its input (2). -/
theorem hart_least_failure (h : TargetEstimate (2^118126) 100)
    {m : ℕ} (hm : 0 < m) (hbad : ¬ ReachesOne m)
    (hmin : ∀ x : ℕ, 0 < x → x < m → ReachesOne x)
    (N : ℕ) (hN : 2^99 * (3 * m + 1) ≤ N) :
    N < 2^118125 * (3 * m + 1) * B N := by
  apply least_failure (D := 2^118125) (L := 100) _ hm hbad hmin N hN
  rw [show (2 : ℕ)^118126 = 2^118125 * 2 from pow_succ 2 118125] at h
  exact h

private theorem failure_rate {K M : ℕ} (hk : 0 < K)
    (h : ∀ N : ℕ, M ≤ N → N < K * B N) :
    (1 : ℝ) / (K : ℝ) ≤ liminf badStartFraction atTop := by
  change (1 : ℝ) / (K : ℝ) ≤ rate B
  apply affine_rate (starts_le (fun x => ¬ ReachesOne x)) (K := 0)
  filter_upwards [eventually_ge_atTop M] with N hN
  rw [div_mul_eq_mul_div, one_mul, add_zero,
    div_le_iff₀ (by exact_mod_cast hk : 0 < (K : ℝ)), mul_comm]
  exact_mod_cast (h N hN).le

/-- Parameterized lower natural density of failures at a least failure. -/
theorem least_failure_bad_liminf {D L : ℕ} (hD : 0 < D) (h : TargetEstimate (D * 2) L)
    {m : ℕ} (hm : 0 < m) (hbad : ¬ ReachesOne m)
    (hmin : ∀ x : ℕ, 0 < x → x < m → ReachesOne x) :
    (1 : ℝ) / ((D * (3 * m + 1) : ℕ) : ℝ) ≤ liminf badStartFraction atTop :=
  failure_rate (Nat.mul_pos hD (Nat.succ_pos _)) (least_failure h hm hbad hmin)

/-- The corresponding lower natural density of failures, with no density limit assumed. -/
theorem hart_bad_liminf (h : TargetEstimate (2^118126) 100)
    {m : ℕ} (hm : 0 < m) (hbad : ¬ ReachesOne m)
    (hmin : ∀ x : ℕ, 0 < x → x < m → ReachesOne x) :
    (1 : ℝ) / ((2^118125 * (3 * m + 1) : ℕ) : ℝ) ≤ liminf badStartFraction atTop :=
  failure_rate (Nat.mul_pos (pow_pos (by decide : (0 : ℕ) < 2) _) (Nat.succ_pos _))
    (hart_least_failure h hm hbad hmin)

end
end CollatzConjecture.HartWindowDensityTransfer
