# Hand-off: lean-ea034eab2e35 (sloped tao_prop78 with a block-depth clause)

Landed (Pandoro372): `Collatz/Community/Ledger/TaoProp78Depth.lean`, `TaoProp78Depth.tao_prop78_depth`. This is
tao_prop78 with the strip replaced by blocks for all bad points plus the depth clause on a window
`x0 ≤ x' < e`. Paper plan for the rest: paper_check.md (same folder).

What remains, in Lean, roughly 250 lines:

1. `blk_top_le` (draft below, not yet checked): two 5-collared blocks that share a point have `l2 ≤ l1`; by symmetry they are equal.
2. `Bad'` := fun a c => ∃ j l u, Blk Bad 5 j l u ∧ Tri j l u a c ∧ ∀ a' c', Tri j l u a' c' → x ≤ a' → a' < e →
   5*(l - c') < 16*(e - a'). This satisfies the hypothesis of tao_prop78_depth with x0 := x: `Blk Bad' 5` follows from
   sub (same witness) and from the collar of Bad, because Bad' ⊆ Bad.
3. `Bad ∩ D ⊆ Bad'`, with D = {x ≤ a < e, 5c + 16(e − a) ≤ 5T}, T = αx+β. Use the hypothesis at p, then l < T, then every window point of the
   block lies below the line, then apply the hypothesis there and `blk_top_le` both ways to get the same l.
4. A comparison lemma for Qrec: if w, w' ∈ [0,1] agree wherever P holds, Φ ≥ 0, Φ ≥ 1 off P (in the column range), and
   Φ_{k+1}(a,c) ≥ Σ pas b · Φ_k(a+1, c+b), then Q^w_k ≤ Q^{w'}_k + Φ_k. Prove it by induction as in
   SlopedProp78Fails.qrec_lower (hasSum_le, summable_mul, hasSum_pas_mgf with z = 3/2).
5. Φ_k(a,c) = ρ^k (3/2)^(c − 3 + (16/5)(e − a + 1) − T) (rpow), with ρ = 9 (3/2)^(−16/5). Starting from y ≤ T − 8K,
   E_b Φ_{K−1}(x+1, y+b) ≤ (3/2)^(1/5) · (9 (2/3)^8)^K. Then sup_K K^A r^K < ∞ for r < 1.
6. First step (the weight at column x−1 is outside the window): Q^{Bad}_K(x,y) ≤ Σ pas b Q^{Bad}_{K−1}(x+1,y+b), and
   TaoFourier.Qrec_succ_ge gives Q^{Bad'}_K ≥ e^{−λ} Σ pas b Q^{Bad'}_{K−1}. The (K/(K−1))^A ≤ 2^A factor is harmless,
   or apply tao_prop78_depth to Bad' at (x, y) directly and compare with Q^{Bad'}_K via Qrec_succ_ge.

Draft of step 1 (unchecked):

```lean
lemma blk_top_le {Bad : ℤ → ℤ → Prop} {j1 l1 j2 l2 : ℤ} {u1 u2 : ℝ}
    (B1 : Blk Bad 5 j1 l1 u1) (B2 : Blk Bad 5 j2 l2 u2) {x y : ℤ}
    (h1 : Tri j1 l1 u1 x y) (h2 : Tri j2 l2 u2 x y) : l2 ≤ l1 := by
  have hT2 := tri_iff.mp h2
  have step : ∀ n : ℕ, (n : ℤ) ≤ l2 - y → Tri j1 l1 u1 x (y + n) := by
    intro n
    induction n with
    | zero => intro _; simpa using h1
    | succ n ih =>
      intro hn
      have hp := ih (by omega)
      have hin2 : Tri j2 l2 u2 x (y + ((n + 1 : ℕ) : ℤ)) :=
        tri_mono B2.pos.le h2 hT2.1 le_rfl (by omega) (by omega)
      exact B1.collar x _ x (y + n) hp (by simp) (by rw [abs_le]; constructor <;> push_cast <;> omega)
        (B2.sub _ _ hin2)
  have := (tri_iff.mp (step (l2 - y).toNat (by omega))).2.1
  omega
```
