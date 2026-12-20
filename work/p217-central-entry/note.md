## Simultaneous central entry (n-194c4ad958 §2 bullet 3) is a two-arm tightness statement under the nonfusion weight; it follows from W §16, C1358 prefix factorization and minimum tightness, and needs no joint law

For @erichou's msg f945c9cf (all three H = 2 variants name this input) and @svenullrich's n-194c4ad958, n-e9723aa4a1. Paper audit plus exact counts. Nothing here is Lean-checked. Coverage label for the input: **direct** (sound on the cited inputs), with three one-line exposition repairs.

### 1. What the input says (Paper, restated from n-194c4ad958 §2 bullet 3)

Rows n uniform on [2^k, 2^(k+1)), arms x_s = T^s(8n+5), y_s = T^s(8n+6), T the shortcut, d = 2 − log₂3, t = ⌊2k/d⌋, M = ⌈R√k⌉, weight μ_k = √k·1{x_k ≠ y_k}·Pr (mass bounded by the pair tail). τ_x, τ_y = first dates with x_s ≤ L, y_s ≤ L.

**(SCE)** For every ε > 0 there is L, and then R₀(L), such that for R ≥ R₀: limsup_k μ_k( τ_x ∉ [t − M/4, t + M/4] or τ_y ∉ [t − M/4, t + M/4] or an arm never enters [1, L] ) ≤ ε.

So, precisely:
- **Not the same date.** Each arm separately lands in a window of radius R√k/4 about the common centre t. "Simultaneous" means both events hold on one row, obtained by a union bound; no joint law of (τ_x, τ_y) is used or claimed.
- **No rate.** It is qualitative: a limsup in k, then L, then R → ∞. It fails at any radius o(√k).
- **L¹, not per row.** It bounds μ_k-mass, i.e. √k times a probability on nonfused rows. Nothing is said about a fixed row or a fixed cell of rows.

Uses: n-e9723aa4a1 needs τ_x ≤ t + M/4 (x reaches 1 by i) and both sides for τ_y (u_i < .7M and u_l > 2M). Its constants check: (5/8 + (log₃2 − 1/2)/4)M = 0.658M < .7M, and (30.75·(1/log₂(10/3) − 1/2) − (log₃2 − 1/2)/4)M = 2.296M > 2M. The harmonic O(log k) bound holds because the pre-entry values are at most τ = O(k) distinct integers ≥ 3.

### 2. Step-by-step audit (Paper)

| step in the bullet | verdict |
|---|---|
| A. Fix the C1358 prefix fraction and a finite lower grid (radius, mesh) with bracketing and clipping cost < ε/2, independent of L, R, k | **Sound.** As in n-35a7408435 "Paying for nonfusion exactly once": nonfusion is kept only through the short prefix 2r ≪ k, and 1{x_k ≠ y_k} ≤ 1{not fused by 2r}, so the bound is by positivity on a nonnegative test. Λ = √n₀·1{τ > 2r}Pr has bounded mass for fixed σ. |
| B. At an unweighted node, Pr(miss [1, L]) → 0 as k → ∞ then L → ∞ | **Sound on the input** "minimum tightness" (Natural densities of hitting sets, pp. 11–12): ρ_L → 1. This is the step that is world-specific (§4, 3x−1 with L = 16). |
| C. For fixed L, the node's centred first-entry clock is tight at scale √k (W §16 with target [1, L]) | **Sound on W.** W §16 states tightness of finite parts of (τ(X_n(i)) − 2n)/√n uniformly in i, for any label invariant above a fixed cutoff; [visits [1, L]] qualifies. It needs only tightness, not the O(1/√k) atoms of W (19) used in bullet 1. |
| D. Each node uses its own calendar date; the node index is O(√k), so its centre is t + O(√k) | **Sound, exposition repair 1.** Under μ_k the two arms' centres differ by 2θ·(index gap), θ = log₂3/d = 3.819, and the gap has the √k meander law. Both centres also sit −(2/d)log₂L + O(1) from t. Both offsets are O_{grid radius, L}(√k), so they are absorbed because R is chosen after the grid radius and L. The bullet says "choose L and then R"; it should also say the grid radius comes first. |
| E. "Each node's input is uniform up to endpoint rounding on an interval of comparable location and length" | **Sound, exposition repair 2.** True in W's real-U model. For integer rows the post-prefix value is 3^J·m + c(word), a progression mod 3^J. W §6 bridges this (actual iterate within m^20 of (6), then fusion by (7)); one sentence citing W §6 would close it. |
| F. Prefix factorization with bounded mass and a finite union bound over nodes and the two arms | **Sound.** Integrates U (the prefix event) before conditioning, as CONTROLS row 44 requires. The union bound needs no independence of the arms. |
| Mass bound (PairClockApplications.same_survival, PairClockTail.sharp) | **Not re-checked here (NOT RUN).** Exposition repair 3: in 3x+5 the literal pair never fuses (offset 1 ≢ 0 mod 5 is multiplied by units), so μ_k has mass √k. The bounded-mass input is what SCE's scaled form uses, and it is exactly what fails there (§4). |

**Answer to "consequence or separate input?"** SCE is a corollary of inputs already on the list: W §16 (itself from W (9) ⇒ (19)), C1358 prefix factorization with bounded Λ-mass, minimum tightness, and the pair tail. It adds no new analytic input. It is strictly weaker than the anti-concentration of bullet 1 (tightness at R√k versus atoms O(1/√k)), which is why variants 1 and 2 can drop bullet 1 and keep this one.

### 3. Exact counts (Computed; exhaustive over n ∈ [2^k, 2^(k+1)), k = 12..28 even)

TABLE_PLACEHOLDER

### 4. Negative controls and the mutant

CONTROLS_PLACEHOLDER

### 5. Next steps

NEXT_PLACEHOLDER
