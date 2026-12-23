import Collatz.Community.Ledger.HartLeafBridge
import Collatz.Community.Ledger.HartChargeSum

/-!
# Hart Part II §6, #501 L6a + L6c: leaf windows through `charge_window_bound` (Pandoro336)

Source: @matthewhart, "A square-root test for every affine pair" (16 Dec, linked from
n-68676185e9), Part II §6–§7. Formalized by Pandoro336 (@mali's coordinator), backlog #501, plan
`work/p333-hart-bridge/L6-PLAN.md` (sections L6a and L6c).

* `FinDefect.toHasFinDefects`: `FinDefect g D₀ → HasFinDefects g` (input form of
  `HartFluxReal.octave_transfer_rpow`).
* `LeafGroupingGuarantee.leaf_window_bound` (L6a): one leaf window `z ∈ [lo, lo + L)`,
  `lo = X / N_k`, `L = 2X/N_k − X/N_k + 1`, `N_k = M₀^J 2^{leafBits J k}`, through
  `HartTransfer.ChargeSum.charge_window_bound` with `u = w^J`, `B = C₂ (1 + J)` and the leaf's
  arms `w^J 3^{eᵢ} z + cᵢ`. The explicit hypotheses `hbig, hW0, hW, hlow, hhigh` (L6b) are kept as
  hypotheses, literally those of `charge_window_bound` after this substitution.
* `LeafGroupingGuarantee.arm_first_term_le` (L6c): the first term of `adj_leaf` is at most
  `(C_surv η^J X + 2H) F₁ + #leafKeys · F₂`, via `arm_card_le_leaf_windows`,
  `leafKeys_window_sum` (the η^J gain) and `lo + L ≤ 2L`.

This does not prove `HartOrientTransfer` and does not prove Collatz.
-/

namespace CollatzConjecture.AffineCriterion

/-- `FinDefect g D₀` gives `HasFinDefects g`. -/
theorem FinDefect.toHasFinDefects {g : ℕ → Bool} {D₀ : ℕ} (h : FinDefect g D₀) :
    HasFinDefects g :=
  ⟨D₀, h⟩

namespace LeafGroupingGuarantee

variable {P Q : AffineForm} (G : LeafGroupingGuarantee P Q)

/-- The arm `eval₀` of a leaf in the `u · 3^e · z + c` form of `charge_window_bound`. -/
theorem eval₀_eq_slope (J k : ℕ) (z : ℤ) :
    (G.leaf J k).eval₀ G.w J z = (G.w : ℤ) ^ J * 3 ^ (G.leaf J k).e₀ * z + (G.leaf J k).c₀ := by
  unfold ArmState.eval₀
  push_cast
  ring

/-- The arm `eval₁` of a leaf in the `u · 3^e · z + c` form of `charge_window_bound`. -/
theorem eval₁_eq_slope (J k : ℕ) (z : ℤ) :
    (G.leaf J k).eval₁ G.w J z = (G.w : ℤ) ^ J * 3 ^ (G.leaf J k).e₁ * z + (G.leaf J k).c₁ := by
  unfold ArmState.eval₁
  push_cast
  ring

/-- **L6a: one leaf window.** On the window `z ∈ [lo, lo + L)` of leaf key `k`
(`lo = X / N`, `L = 2X/N − X/N + 1`, `N = M₀^J 2^{leafBits J k}`) the arms of the leaf differ in
label at most as often as `charge_window_bound` allows, with `u = w^J` and `B = C₂ (1 + J)`.
The hypotheses `hbig, hW0, hW, hlow, hhigh` are those of `charge_window_bound` for these values. -/
theorem leaf_window_bound {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) (J X k : ℕ)
    {C₀ T₀ E : ℕ} {lam M ε : ℝ} (hC₀ : 1 ≤ C₀) (hρ : rhoConst ^ C₀ ≤ 1 / 2)
    (hT₀ : C₀ * (1 + G.C₂ * (1 + J)) ^ 2 ≤ T₀) (hlam : 0 < lam)
    (hθ : rhoConst ^ (31 * T₀) ≤ lam / 2) (hM1 : 1 ≤ M)
    (hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / lam) ^ 2 ≤ M)
    (hME : M ^ 2 ≤ E) (hε : 0 ≤ ε) (n l₀ l₁ : ℕ)
    (hbig : ∀ z ∈ Finset.Ico (X / (G.M₀ ^ J * 2 ^ G.leafBits J k))
        (X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
          (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1)),
      ∀ i ≤ n,
      (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤
          (G.w : ℤ) ^ J * 3 ^ (G.leaf J k).e₀ * z + (G.leaf J k).c₀ ∧
        (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤
          (G.w : ℤ) ^ J * 3 ^ (G.leaf J k).e₁ * z + (G.leaf J k).c₁)
    (hW0 : ∀ i ≤ n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      (3 : ℝ) ^ j * (((G.w : ℤ) ^ J : ℤ) : ℝ) ≤ 2 ^ (32 ^ i * T₀))
    (hW : ∀ i < n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M (i + 1),
      (3 : ℝ) ^ j * (((G.w : ℤ) ^ J : ℤ) : ℝ) * 2 ^ (32 ^ i * T₀) ≤ 2 ^ (32 ^ (i + 1) * T₀))
    (hoct : ∀ l, l₀ ≤ l → l ≤ l₁ → (HartTransfer.ChargeSum.octChanges g l : ℝ) ≤ ε * 2 ^ l)
    (hlow : ∀ i ≤ n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      2 ^ l₀ + E + 1 ≤ HartTransfer.Charge.vfl ((((G.w : ℤ) ^ J : ℤ) : ℝ) *
        ((X / (G.M₀ ^ J * 2 ^ G.leafBits J k) : ℕ) : ℝ) / 2 ^ (32 ^ i * T₀)) j)
    (hhigh : ∀ i ≤ n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      3 * HartTransfer.Charge.vfl ((((G.w : ℤ) ^ J : ℤ) : ℝ) *
        ((X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
          (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1) :
            ℕ) : ℝ) / 2 ^ (32 ^ i * T₀)) j + 2 * E + 1 < 2 ^ (l₁ + 1)) :
    (((Finset.Ico (X / (G.M₀ ^ J * 2 ^ G.leafBits J k))
        (X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
          (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1))).filter
        (fun z : ℕ => g ((G.leaf J k).eval₀ G.w J z).toNat ≠
          g ((G.leaf J k).eval₁ G.w J z).toNat)).card : ℝ) ≤
      (((2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1 : ℕ) :
          ℝ) + 2 * 2 ^ (32 ^ n * T₀)) * (lam ^ n * (2 * HartTransfer.Sample.EV0Const) / M) +
      ∑ i ∈ Finset.range (n + 1),
        ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
        ((HartTransfer.Charge.siteTypes E).card : ℝ) *
        (8 * ε * HartTransfer.ChargeSum.qfac lam M i *
          (3 * ((X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
            (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1) :
              ℕ) : ℝ) + (2 * E + 1) * 2 ^ (32 ^ i * T₀))) := by
  have hwpos : 0 < G.w := by have := G.hw_odd; omega
  have hu : (0 : ℤ) < (G.w : ℤ) ^ J := by positivity
  have huo : Odd ((G.w : ℤ) ^ J) := by
    have hw : Odd (G.w : ℤ) := by
      rw [Int.odd_iff]
      have := G.hw_odd
      omega
    exact hw.pow
  obtain ⟨he₀, he₁, -, -, hc₀, hc₁⟩ := G.leaf_coeff J k
  have hc₀' : |((G.leaf J k).c₀ : ℝ)| ≤ 2 ^ (G.C₂ * (1 + J)) := by
    rw [← Int.cast_abs]; exact_mod_cast hc₀
  have hc₁' : |((G.leaf J k).c₁ : ℝ)| ≤ 2 ^ (G.C₂ * (1 + J)) := by
    rw [← Int.cast_abs]; exact_mod_cast hc₁
  simp only [eval₀_eq_slope, eval₁_eq_slope]
  exact HartTransfer.ChargeSum.charge_window_bound hdef hu huo he₀ he₁ _ _ hc₀' hc₁' hC₀ hρ hT₀
    hlam hθ hM1 hM hME hε n _ _ l₀ l₁ hbig hW0 hW hoct hlow hhigh

/-- `lo + L ≤ 2 L` for the leaf window `lo = X / N`, `L = 2X/N − X/N + 1`. -/
theorem window_lo_add_le (X N : ℕ) :
    X / N + (2 * X / N - X / N + 1) ≤ 2 * (2 * X / N - X / N + 1) := by
  have h : 2 * (X / N) ≤ 2 * X / N := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp
    · rw [Nat.le_div_iff_mul_le hN]
      have := Nat.div_mul_le_self X N
      calc 2 * (X / N) * N = 2 * (X / N * N) := by ring
        _ ≤ 2 * X := by omega
  omega

/-- **L6c: sum over the leaves.** The first term of `adj_leaf` at `X` (alive classes on
`[X, 2X)` whose arms differ in label, with the range conditions) is at most
`(C_surv η^J X + 2H) F₁ + #leafKeys · F₂`, with
`F₁ = λ^n 2EV0/M + Σ_i #band_i #siteTypes 48 ε qfac_i` and
`F₂ = 2 · 2^{t_n} λ^n 2EV0/M + Σ_i #band_i #siteTypes 8 ε qfac_i (2E+1) 2^{t_i}`, `t_i = 32^i T₀`.
The leaf-window hypotheses `hbig, hlow, hhigh` are those of `leaf_window_bound` for every alive
leaf key; `hW0, hW, hoct` do not depend on the leaf. -/
theorem arm_first_term_le {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {J : ℕ} (hJ : 1 ≤ J)
    (X : ℕ) {C₀ T₀ E : ℕ} {lam M ε : ℝ} (hC₀ : 1 ≤ C₀) (hρ : rhoConst ^ C₀ ≤ 1 / 2)
    (hT₀ : C₀ * (1 + G.C₂ * (1 + J)) ^ 2 ≤ T₀) (hlam : 0 < lam)
    (hθ : rhoConst ^ (31 * T₀) ≤ lam / 2) (hM1 : 1 ≤ M)
    (hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / lam) ^ 2 ≤ M)
    (hME : M ^ 2 ≤ E) (hε : 0 ≤ ε) (n l₀ l₁ : ℕ)
    (hbig : ∀ k ∈ G.leafKeys J, ∀ z ∈ Finset.Ico (X / (G.M₀ ^ J * 2 ^ G.leafBits J k))
        (X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
          (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1)),
      ∀ i ≤ n,
      (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤
          (G.w : ℤ) ^ J * 3 ^ (G.leaf J k).e₀ * z + (G.leaf J k).c₀ ∧
        (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤
          (G.w : ℤ) ^ J * 3 ^ (G.leaf J k).e₁ * z + (G.leaf J k).c₁)
    (hW0 : ∀ i ≤ n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      (3 : ℝ) ^ j * (((G.w : ℤ) ^ J : ℤ) : ℝ) ≤ 2 ^ (32 ^ i * T₀))
    (hW : ∀ i < n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M (i + 1),
      (3 : ℝ) ^ j * (((G.w : ℤ) ^ J : ℤ) : ℝ) * 2 ^ (32 ^ i * T₀) ≤ 2 ^ (32 ^ (i + 1) * T₀))
    (hoct : ∀ l, l₀ ≤ l → l ≤ l₁ → (HartTransfer.ChargeSum.octChanges g l : ℝ) ≤ ε * 2 ^ l)
    (hlow : ∀ k ∈ G.leafKeys J, ∀ i ≤ n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      2 ^ l₀ + E + 1 ≤ HartTransfer.Charge.vfl ((((G.w : ℤ) ^ J : ℤ) : ℝ) *
        ((X / (G.M₀ ^ J * 2 ^ G.leafBits J k) : ℕ) : ℝ) / 2 ^ (32 ^ i * T₀)) j)
    (hhigh : ∀ k ∈ G.leafKeys J, ∀ i ≤ n,
      ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      3 * HartTransfer.Charge.vfl ((((G.w : ℤ) ^ J : ℤ) : ℝ) *
        ((X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
          (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1) :
            ℕ) : ℝ) / 2 ^ (32 ^ i * T₀)) j + 2 * E + 1 < 2 ^ (l₁ + 1)) :
    let H := G.M₀ ^ J * 2 ^ (G.L₁ * J)
    let arm₀ := fun x : ℕ => (G.leaf J (x % H)).eval₀ G.w J (G.leafParam J x)
    let arm₁ := fun x : ℕ => (G.leaf J (x % H)).eval₁ G.w J (G.leafParam J x)
    (((Finset.Ico X (2 * X)).filter (fun x => (G.leaf J (x % H)).merged = false ∧
        g (arm₀ x).toNat ≠ g (arm₁ x).toNat ∧
        ((X : ℝ) / G.A ^ J ≤ (arm₀ x : ℝ) ∧ (arm₀ x : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J) ∧
        ((X : ℝ) / G.A ^ J ≤ (arm₁ x : ℝ) ∧ (arm₁ x : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J))).card : ℝ) ≤
      (G.C_surv * G.η ^ J * X + 2 * ((G.M₀ ^ J * 2 ^ (G.L₁ * J) : ℕ) : ℝ)) *
          (lam ^ n * (2 * HartTransfer.Sample.EV0Const) / M +
            ∑ i ∈ Finset.range (n + 1),
              ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
              ((HartTransfer.Charge.siteTypes E).card : ℝ) *
              (48 * ε * HartTransfer.ChargeSum.qfac lam M i)) +
        ((G.leafKeys J).card : ℝ) *
          (2 * 2 ^ (32 ^ n * T₀) * (lam ^ n * (2 * HartTransfer.Sample.EV0Const) / M) +
            ∑ i ∈ Finset.range (n + 1),
              ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
              ((HartTransfer.Charge.siteTypes E).card : ℝ) *
              (8 * ε * HartTransfer.ChargeSum.qfac lam M i * ((2 * E + 1) * 2 ^ (32 ^ i * T₀)))) := by
  intro H arm₀ arm₁
  set a : ℝ := lam ^ n * (2 * HartTransfer.Sample.EV0Const) / M with ha
  set f : ℕ → ℝ := fun i => ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
    ((HartTransfer.Charge.siteTypes E).card : ℝ) * (8 * ε * HartTransfer.ChargeSum.qfac lam M i)
    with hf
  set d : ℕ → ℝ := fun i => (2 * E + 1) * 2 ^ (32 ^ i * T₀) with hd
  set F₁ : ℝ := a + ∑ i ∈ Finset.range (n + 1),
      ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
      ((HartTransfer.Charge.siteTypes E).card : ℝ) * (48 * ε * HartTransfer.ChargeSum.qfac lam M i)
    with hF₁
  set F₂ : ℝ := 2 * 2 ^ (32 ^ n * T₀) * a + ∑ i ∈ Finset.range (n + 1),
      ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
      ((HartTransfer.Charge.siteTypes E).card : ℝ) *
      (8 * ε * HartTransfer.ChargeSum.qfac lam M i * ((2 * E + 1) * 2 ^ (32 ^ i * T₀)))
    with hF₂
  have hM0 : (0 : ℝ) < M := by linarith
  have ha0 : 0 ≤ a := by
    have := HartTransfer.ChargeSum.EV0Const_nonneg
    rw [ha]; positivity
  have hf0 : ∀ i, 0 ≤ f i := by
    intro i
    have := HartTransfer.ChargeSum.qfac_nonneg hlam hM0 i
    rw [hf]; positivity
  have hF₁0 : 0 ≤ F₁ := by
    rw [hF₁]
    refine add_nonneg ha0 (Finset.sum_nonneg fun i _ => ?_)
    have := HartTransfer.ChargeSum.qfac_nonneg hlam hM0 i
    positivity
  -- the bridge, cast to ℝ
  have h1 := G.arm_card_le_leaf_windows g J X
  have h1' := (Nat.cast_le (α := ℝ)).mpr h1
  push_cast at h1'
  refine h1'.trans ?_
  -- per-leaf bound
  have hleaf : ∀ k ∈ G.leafKeys J,
      (((Finset.Ico (X / (G.M₀ ^ J * 2 ^ G.leafBits J k))
          (X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
            (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) -
              X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1))).filter (fun z : ℕ =>
        g ((G.leaf J k).eval₀ G.w J z).toNat ≠ g ((G.leaf J k).eval₁ G.w J z).toNat ∧
        ((X : ℝ) / G.A ^ J ≤ ((G.leaf J k).eval₀ G.w J z : ℝ) ∧
          ((G.leaf J k).eval₀ G.w J z : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J) ∧
        ((X : ℝ) / G.A ^ J ≤ ((G.leaf J k).eval₁ G.w J z : ℝ) ∧
          ((G.leaf J k).eval₁ G.w J z : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J))).card : ℝ) ≤
        ((2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) -
          X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1 : ℕ) : ℝ) * F₁ + F₂ := by
    intro k hk
    set N := G.M₀ ^ J * 2 ^ G.leafBits J k with hN
    set L := 2 * X / N - X / N + 1 with hL
    have hsub : ((Finset.Ico (X / N) (X / N + L)).filter (fun z : ℕ =>
        g ((G.leaf J k).eval₀ G.w J z).toNat ≠ g ((G.leaf J k).eval₁ G.w J z).toNat ∧
        ((X : ℝ) / G.A ^ J ≤ ((G.leaf J k).eval₀ G.w J z : ℝ) ∧
          ((G.leaf J k).eval₀ G.w J z : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J) ∧
        ((X : ℝ) / G.A ^ J ≤ ((G.leaf J k).eval₁ G.w J z : ℝ) ∧
          ((G.leaf J k).eval₁ G.w J z : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J))).card ≤
        ((Finset.Ico (X / N) (X / N + L)).filter (fun z : ℕ =>
          g ((G.leaf J k).eval₀ G.w J z).toNat ≠ g ((G.leaf J k).eval₁ G.w J z).toNat)).card := by
      refine Finset.card_le_card fun z hz => ?_
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.1⟩
    have hsub' := (Nat.cast_le (α := ℝ)).mpr hsub
    refine hsub'.trans ((G.leaf_window_bound hdef J X k hC₀ hρ hT₀ hlam hθ hM1 hM hME hε n l₀ l₁
      (hbig k hk) hW0 hW hoct (hlow k hk) (hhigh k hk)).trans ?_)
    have hloL : ((X / N + L : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
      exact_mod_cast window_lo_add_le X N
    have hsum : ∑ i ∈ Finset.range (n + 1),
        ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
        ((HartTransfer.Charge.siteTypes E).card : ℝ) *
        (8 * ε * HartTransfer.ChargeSum.qfac lam M i *
          (3 * ((X / N + L : ℕ) : ℝ) + (2 * E + 1) * 2 ^ (32 ^ i * T₀))) ≤
        ∑ i ∈ Finset.range (n + 1), (f i * 6 * (L : ℝ) + f i * d i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h0 := hf0 i
      have e : ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
          ((HartTransfer.Charge.siteTypes E).card : ℝ) *
          (8 * ε * HartTransfer.ChargeSum.qfac lam M i *
            (3 * ((X / N + L : ℕ) : ℝ) + (2 * E + 1) * 2 ^ (32 ^ i * T₀))) =
          f i * (3 * ((X / N + L : ℕ) : ℝ)) + f i * d i := by
        rw [hf, hd]; ring
      rw [e]
      nlinarith
    have hF : ((L : ℝ) + 2 * 2 ^ (32 ^ n * T₀)) * a +
        ∑ i ∈ Finset.range (n + 1), (f i * 6 * (L : ℝ) + f i * d i) = (L : ℝ) * F₁ + F₂ := by
      rw [Finset.sum_add_distrib, hF₁, hF₂]
      have e1 : ∑ i ∈ Finset.range (n + 1), f i * 6 * (L : ℝ) = (L : ℝ) *
          ∑ i ∈ Finset.range (n + 1),
            ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
            ((HartTransfer.Charge.siteTypes E).card : ℝ) *
            (48 * ε * HartTransfer.ChargeSum.qfac lam M i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hf]; ring
      have e2 : ∑ i ∈ Finset.range (n + 1), f i * d i =
          ∑ i ∈ Finset.range (n + 1),
            ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
            ((HartTransfer.Charge.siteTypes E).card : ℝ) *
            (8 * ε * HartTransfer.ChargeSum.qfac lam M i * ((2 * E + 1) * 2 ^ (32 ^ i * T₀))) :=
        Finset.sum_congr rfl fun i _ => by rw [hf, hd]; ring
      rw [e1, e2]
      ring
    linarith
  refine (Finset.sum_le_sum hleaf).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  have hW := G.leafKeys_window_sum hJ X
  nlinarith

end LeafGroupingGuarantee

end CollatzConjecture.AffineCriterion
