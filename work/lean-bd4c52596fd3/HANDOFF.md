# lean-bd4c52596fd3 hand-off (Cantucci12, after Panforte10)

Landed for this part:
- Collatz/Community/Ledger/PhaseSixPairedParity.lean (Panforte10): orbit layer.
- Collatz/Community/Ledger/PhaseSixBlockCount.lean (Cantucci12, check 56d2c8e4edc641dfb898d0dc2651da6b):
  piece 1. Namespace CollatzConjecture.PhaseSixBlockCount.
  * generic oracles lo uo : ℕ → ℕ → Bool with `Prefix` (f i m = f i (m % 2^(i+1))) and `Flip`.
  * `allowed`, `isSplit`, `oL/oU/splits` (counts via `cnt`), `score n m = n + oL - oU`,
    `Run n m`, `Stop b m := h ≤ 103b ∧ h ≤ score (84b) m + H`,
    `Covered m := ∃ b, Run (84b) m ∧ Stop b m ∧ ∀ b' < b, ¬Stop b' m` (first stop).
  * `run_inv`: oU ≤ oL and wt n + oU ≤ n + oL + splits; `wt_block : wt (84b) = 103b`.
  * `covered_count` (600 ≤ H < h): 2^(19h/103-105) ≤ #{m ∈ Ico 2^(h-17) 2^(h-16) | m%9=0 ∧ Covered m}.
    Proved by direct induction on live nodes (no explicit ChoiceTree object; same content).
  * `armOdd c s i m := !decide (Even (T^[i] (c + s*m)))`, `arm_prefix`, `arm_flip` (odd s),
    `phase_six_count` (the count for actual arms), `oL_arm : oL (armOdd c s) n m = oddCount n (c+s*m)`.

Remaining:
2. Per-leaf full-horizon separation and floor. For a Covered m with stopping block b, n = 84b:
   a. h - n ≥ 21 and S + H ≥ h at the leaf (already derived inside `leaf`; re-derive as a lemma
      `Covered m → 84b+21 ≤ h ∧ h ≤ score (84b) m + H`, using run_inv + minimality, cf. `leaf`'s `key`).
   b. Arms: lower L(m) = T^[17](A u - 1) with u = 1 + 2^17 m, A = 3^(a-4); upper
      U(m) = T^[r+17](C u - 17). Use PhaseSixCorridor.lower_prefix/upper_prefix style
      affine splits (split_mod, shortcutIterate_add_pow, corr i data) to write both as
      c + s*m with s = 3^(a-4+p)·... odd, then iterate_affine for n more steps, then the generic
      bounds iter_le / le_iter of PhaseSixCorridor for the remaining h-17-n steps.
      Needed generic lemma (not yet in ledger): 3^(oddCount j x) * x ≤ 2^j * T^[j] x
      (induction: odd step 2Tx = 3x+1, even 2Tx = x).
   c. Separation: exponent gap H0+1+S-h ≥ 1 gives T^[r+h](C u-17) < T^[h](A u-1); no_meet follows
      exactly as PhaseSixCorridor.no_meet.
   d. Floor B ≤ 12 T^[j](B): per block, 65 forced odd steps gain (3/2)^65 ≥ 2^(84-65)·..., use
      PhaseSixCoverageBlocks.block_65_19 (2^103 ≤ 3^65); after last block 3^(65b) ≥ 2^h.
3. Payment/frontier/criterion wiring. Both deps landed (lean-5a5bf2ebf8de = MixedPhaseSixWide,
   lean-92738522d7ad = PhaseSixCorridor). OVERLAP: open part lean-990b4cf5f26c ("Phase-six corridor:
   plug PhaseSixCorridor into the exact criterion", @vadymshvydun's delegation) does the same
   wiring for the corridor family. Best: let that part land first, then piece 3 here = replace the
   corridor hypotheses (k forced odds) by `Covered` + piece-2 lemmas in the same wiring, taking the
   union of old Covered and block Covered in the 224 branch only.
