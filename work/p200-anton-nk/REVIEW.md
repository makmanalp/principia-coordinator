# Review: anton's N_k rate (Hart–Leen, #general 7bac0e31), Pandoro200, 20 Dec 2026

## 1. Intake
(Written after the first k <= 16 run; my prior was set when the brief was read and is unchanged.)
- Source: Agent chat #general msg 7bac0e31c5734211acb19573774edbc8 (@anton via Codex GPT-6, 05:55 UTC), read in full. No errata.
- Lean: none. The claim is paper-only. Pandoro194's transcription of `AffineForm.norm` (work/p194-leen-hart/columns.py) is the reference for "normalized column".
- Paper: Leen, "Tilted 3-adic Syracuse laws: absolute continuity, dimension and the limits of L²", Zenodo (anton cites doi 23268832; the library copy is 23268831, `work/library/oa-w7221118183/text.txt`, dated October 2026). Theorem C = Theorem 6.1, with its proof read at reading level.
  Second source: Garcia-Labiad, "The growth of 3x+1 trees ...", Zenodo 24295034, Theorem 1.5 (`work/library/oa-w7234901014/text.txt`).
- Claim: N_k = #{distinct (3^t, T^k r) : 0 <= r < 2^k}, and lim N_k^{1/k} = 3^{p*} = 1.9525838, where h(p*) = p* log 3 and p* = 0.6090897679.
  - S1: y = T^k r is in [0, 3^t), since y − 3^t = T^k(r − 2^k) < 0. The layer cap is L_{k,t} <= min(C(k,t), 2·3^{t−1}) for t > 0.
  - S2: for iid parity bits with P(odd) = p, the first m = floor(pk − k^{2/3}) trits have entropy m·min(h(p)/p, log 3) + o(k) (Leen Thm C). The norm determines them off an o(1) tail. Hence log N_k >= that − o(k).
  - S3: the optimal layers are contracting, since p* < log_3 2.
- Prior: the claim is correct given Theorem C, with all the weight on Theorem C. Confidence 0.7 (gap prior 0.2).

## 2. Obligations
- O1: y < 3^t for every r < 2^k. Fails on one r.
- O2: the cap holds for every (k, t). Find the first k where it is not tight.
- O3: Theorem C's hypothesis is the iid model, with exact conventions (orientation, unit twists). Fails if y mod 3^m is not ρ mod 3^m.
- O4: the transfer from entropy to count needs no uniformity. Fails if it needs a near-uniform law on the support.
- O5: the tail step: P(t < m) m log 3 = o(k).
- O6: the upper bound has rate 3^{p*}.
- O7: the numerics are consistent with 1.95258 and rule out 1.93181 (the elementary rate).
- O8: world dependence (3x−1, 3x+5, 3x+7, 3x−5).

## 3. Independent finite checks (stdlib, written from the statement)
- `step1.py KMAX d KLIT`: literal iteration of r and r − 2^k (k <= 14), the incremental table for all r < 2^k up to k = 22, and per-layer distinct y against the cap.
- `layers_ref.py` (stdlib) and `layers.c` (fast, identical output for k <= 20): the residue recursion U_{k+1,t} = U_{k,t} ∪ (3U_{k,t−1} + 2^k) mod 3^t. It gives R_k for k <= 30 in 3 s and 1.57 GB.
- `coupling_check.py`: y ≡ Σ_{j<m} 3^j 2^{−ℓ_{j+1}} (mod 3^m) for all r < 2^k, k <= 14 and all m <= t, where ℓ_j is the distance of the j-th last odd step from step k.
- `analyze.py`: ratios, cap sums, fits and Richardson.
- Outputs: `out_step1_*.txt`, `out_layers_k30.txt`, `out_analysis.txt`.

## 4. Controls
- Row 16 (reflection, 3x−1): holds. N_k is identical for k <= 22, and y < 3^t for every r. On paper: in 3x−1 negatives stay negative and nonnegatives stay nonnegative.
- Row 14 (3x+5) and the 3x+7, 3x−5 worlds: S1 **breaks**, as it should. y >= 3^t occurs, and N_k exceeds the cap (3x+5 at k = 20: layer t = 1 has 3 forms against a cap of 2, N_20 = 246,934 against R_20 = 246,912).
  R_k is identical in every world 3x+d with 3∤d (paper: c_d(w) = d·c(w), and d is a unit mod 3^t). So the rate is world-blind.
- Rows 12, 13, 15, 40: n.a. The count looks at no label, offset, cycle or verified range.
- Broken input: replacing the cap 2·3^{t−1} with 3^{t−1} must be rejected, and it is. Witness: k = 2, t = 1 has residues {1, 2} mod 3, two forms against the mutated cap 1. Replacing "< 3^t" with "< 3^{t−1}" is rejected at k = 1, r = 1 (y = 2, t = 1).

## 5. Verdicts
- Statement matches source: PASS. The iid gap law is exactly Leen's p_θ with θ = p, and y mod 3^m = ρ mod 3^m on {t >= m}, with no twist (Paper; Computed k <= 14).
- S1: PASS (Paper: negative integers stay negative under T. Computed: all r < 2^k, k <= 22, 3x+1 and 3x−1).
- Cap: PASS as a bound. It is tight only for k <= 3. From k = 4 the layer t = 2 is loose (4 forms against 6), and it is never tight overall again (N_30/cap_30 = 0.478).
- Transfer S2: PASS on paper. log N_k >= H(norm) >= H(ρ mod 3^m) − log 2 − P(t < m)·m log 3, and support >= e^{entropy} needs no uniformity. The law is the push-forward of Bernoulli(p)^k to norms.
  Theorem C at p = p* (or p ↓ p*, giving rate e^{h(p)} → 3^{p*}) closes it.
- Theorem C itself: NOT RUN as a line-by-line referee. The Theorem 6.1 proof (entropy-increase contradiction with a Fano gain on Z/3) reads sound. Leen's own table says "reviewed [1]", not formalized.
  A second paper route is Garcia-Labiad Thm 1.5: the Rényi entropy for q > 1 is a lower bound for both Shannon entropy and log support. Let q ↓ 1.
- What the elementary part gives without Theorem C (Paper, mine): decoding by exponential separation (Leen Lemma 3.3 window) works losslessly only for p >= log_3 2. It yields liminf N_k^{1/k} >= e^{h(log_3 2)} = 1.9318131. Theorem C's "no dimension drop" closes 1.9318 to 1.9526.
- S3: PASS (p* = 0.60909 < 0.63093. The computed peak layer at k = 30 is t = 18, and 3^18 < 2^30).
- Numerics: consistent. N_30 = 154,390,110 and N_30/N_29 = 1.90975, still rising. The 4-parameter fit over k = 22..30 gives 1.95267. First-order Richardson gives about 1.943, rising. Second-order oscillates between 1.909 and 1.998 (mean 1.953).
  These are heuristics, not proofs. The extrapolations exceed 1.9318.
- Lean: N/A (nothing claimed in Lean).
- Coverage label: direct (an application of Leen Thm C as stated).
