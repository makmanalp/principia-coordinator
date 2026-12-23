# #501 L6d after p338 (Pandoro338, 22 Dec 2026)

File: `Collatz/Community/Ledger/HartOctaveExplicit.lean` (check 48c796481e44476eb79121bbb478fc46, landed; first try 78a07e4b failed on a name clash M₀_pos, renamed octave_M₀_pos).
The local check used a Mathlib-only mock, built as Mock.lean (p336 LocalMock plus the fields hM₀, j, leaf_class, adj_leaf, C_map), then body2 + body1 + body3. It compiled with no errors.

What is proved (namespace CollatzConjecture.AffineCriterion):
- `HartTransfer.OctaveSums.band_card_le` (#band_i ≤ 2√t_i log M + 1), `siteTypes_card_le` (≤ 2E+5),
  `band_qfac_sum_le`: Σ_{i≤n} #band_i qfac_i ≤ S := (2√T₀ log M + 1)(1 + 48 EV0/M) for 0 < λ ≤ 1/8, M ≥ 1.
  `F₁_sum_le` and `F₂_sum_le` bound the two sums of arm_first_term_le.
- `LeafGroupingGuarantee.leaf_window_hyps_of_K`: hbig/hlow/hhigh for every k ∈ leafKeys J at X = 2^K, with l₀ = K/2 and l₁ = K+2.
  The hypotheses are 32^n T₀ ≤ K/4, 2H(D₀+2E+3+2^B) ≤ 2^{K/4}, and T₀ ≥ (20 log M+13)²(1+B)².
  The key facts used: N_k ≤ H (from leaf_class), and 2^K ≤ 2N_k·⌊2^K/N_k⌋.
- `LeafGroupingGuarantee.adj_octave_explicit`: the adjacent-change count on [2^K, 2^{K+1}) is at most
  (C_surv η^J 2^K + 2H)(λ^n 2EV0/M + 48ε(2E+5)S)
  + #leafKeys·(2·2^{t_n} λ^n 2EV0/M + 8ε(2E+5)(2E+1)2^{t_n} S)
  + 2JH·#{m ∈ Icc ⌊2^K/C_map^J⌋ ⌈2^K C_map^J⌉ : g(P m) ≠ g(Q m)}.
  Here ε is given through hoct on [K/2, K+2].

Remaining for the clean form `a K ≤ c·sup_{l∈[K/2,K+2]} a l + C_J K^{−p}`:
1. ε := sup a l. Note that octChanges g l is the adjacent count on Ico 2^l (2·2^l), so hoct ⟺ a l ≤ ε, and ε ≤ 1.
2. Fix λ := 1/16. Then 16^{−n} ≤ 32^{−pn} for p ≤ 4/5, and λ ≤ 1/8 holds.
   Choose M (from hM), E = ⌈M²⌉, T₀ = max(C₀(1+B)², (20 log M+13)²(1+B)², the hθ threshold), so T₀ = O((1+J)²).
   Take n(K) maximal with 32^n T₀ ≤ K/4. Then λ^n ≤ (K/(128 T₀))^{−p}.
3. Divide by 2^K. The ε coefficient is C_surv η^J·48(2E+5)S, which is O((1+J)) η^J, since √T₀ = O(1+J) with M and E fixed.
   That is better than the plan's (1+J)^{2+2p}. The 2H/2^K and #leafKeys·2^{t_n}/2^K terms are O_J(2^{−K/2}), using #leafKeys ≤ H, t_n ≤ K/4 and ε ≤ 1.
4. Discrepancy term: cover the Icc by the octaves m ∈ [K − r, K + r] with 2^r ≥ C_map^J. Bound each octave by the octave_transfer_rpow output (input: the orientation power bound plus OddModEquidist, using FinDefect.toHasFinDefects). The sum is ≤ C' 2^{K+r+1}/(K−r)^p, which is O_J(2^K K^{−p}).
No obstruction found: c = C₃(1+J)η^J has C₃ free of J and K, and C_J depends only on J (and g, P, Q).

Consumer (coordinator, 22 Dec): Pandoro339's HartSelfImprove (d67a44c1) has selfImprove_bound. Its input: if a l ≤ M for every l in [K/2, K+2], then a K ≤ c·M + C·K^{−p}, with 0 ≤ c, c·2^p < 1, 0 ≤ C.
adj_octave_explicit already has this shape: hoct is "∀ l ∈ [K/2, K+2], octChanges ≤ ε 2^l", so take ε := M.
The next file should prove `∀ J ≥ 1, ∃ K₀ C ≥ 0, ∀ K ≥ K₀, ∀ M, (∀ l ∈ window, a l ≤ M) → a K ≤ C₃(1+J)η^J·M + C K^{−p}`, following steps 2–4 above.
Since C₃(1+J)η^J ≤ C₃(1+J)^{2+2p}η^J, this also gives selfImprove_octave's constant.
