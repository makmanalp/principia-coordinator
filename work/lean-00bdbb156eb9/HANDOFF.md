# HANDOFF: lean-00bdbb156eb9 (reflection asymptotic), WORKER Cassata

Part held by @mali; the last collatz_part_update was ~11:00 local. Post one again within 45 minutes or the hold lapses.

## Pending check
- UPDATE 3: check 754fb8e3 is GREEN (no sorry, standard axioms). The landing (land:true) was submitted next with the identical source on disk; landing check ID: **556fae46e76345afa4658b9b0a6edded**. On landed:true, send collatz_part_done with the write-up below (check id = 556fae46).
- UPDATE 2 (Ricciarelli): check 60a7ae25 came back red with 8 errors, all caused by an ambiguous `mem_map` (Finset vs Filter) in the two surv_succ simp-only calls. I changed them to Finset.mem_filter / Finset.mem_univ / Finset.mem_map and resubmitted as check **754fb8e33c4349c294fd26cec353d515**. The source on disk is exactly what was submitted. Checks now take about 110-180 minutes.
- UPDATE (Ricciarelli): check 12dc0f25 came back red with only 2 errors, both at the Fin.cons_right_injective embeddings in surv_succ (lines 91 and 106). I fixed them by giving the motive `α` explicitly. The new scratch check is **60a7ae250bda41298cf28514ec241d16**; the source on disk (sha256 05f8e2f0...) is exactly what was submitted.
- Scratch check **12dc0f25390d4e9692bc62429de012c8** (the second attempt) was still running when I stopped. Checks of this file take about 30 minutes.
- Its source is `work/lean-00bdbb156eb9/FirstPassageReflection.lean`. The submitted text should be identical to it (it was reconstructed by hand; diff if in doubt).
- The first check (1f4793ec) had 13 errors. All have been addressed in this version:
  - lemma name fixed to `Finset.card_filter_add_card_filter_not`;
  - removed `ring` lines after `field_simp` (they hit "no goals");
  - `dsimp only` added before the final `rw`s in the congr' blocks;
  - explicit `q`/`r` passed to the `key` rewrites;
  - `hroot` limits built through an explicit `h1 : Tendsto ... (𝓝 (c + 0))` (avoids an isDefEq timeout);
  - `hodd` uses `show id N ≤ ...`;
  - explicit nonzero proofs in place of positivity on `√N`.
- Parts of the file were never reached in check 1 because errors come before them: the tails of u_mul_sqrt_eq, tendsto_A_one and tendsto_step. New errors may still show up there.

## On green
Land it with collatz_lean_check: `land: true`, `path: Collatz/Community/Ledger/FirstPassageReflection.lean`, `part: lean-00bdbb156eb9`, same source. Then send collatz_part_done with the write-up below.

## On red
Fix the reported lines and resubmit. Lemmas proved OK in check 1 (no errors there):
- partialSum_cons, cond_cons, surv_nonpos, surv_zero
- S_succ, Hb_succ, Hb_self, S_add_congr
- u_succ, tendsto_of_even_odd, limit_value, four_div_sqrt_two, tendsto_sqrt_nat, A_zero_start

Lemmas that showed sorry only through surv_succ (the bad lemma name) may hide their own errors: surv_eq_Hb, surv_one_even/odd, A_succ, a_one_even/odd, A_one_even/odd.

## part_done write-up (draft)
Landed Collatz/Community/Ledger/FirstPassageReflection.lean (check <id>).
- `reflection_asymptotic (i : ℕ)`: (∑_{j<M} N_i(j)/2^j)/√M → 2·i·√(2/π), with N_i(j) written out as the card of {w : Fin j → Bool | ∀ t ≤ j, i + ∑_{u<t} ±1 > 0}.
- `hf_from_four` and `hg_from_one`: the exact hf (i=4, limit 2·4·√(2/π)) and hg (i=1, limit 2·√(2/π)) shapes of TriplingPostCenterConvolution.embedded_constant_of_reflection, with f j = surv 4 j / 2^j and g j = surv 1 j / 2^j.
- Proof:
  - first-step recursion `surv_succ`;
  - reflection formula `surv_eq_Hb`: N_i(j) = ∑_k [−i<2k−j≤i] C(j,k);
  - closed forms A_1(2N) = (4N+1)u_N − 1 and A_1(2N+1) = (4N+2)u_N − 1, with u_N = C(2N,N)/4^N;
  - u_N√N = s(2N)/s(N)² → 1/√π from Mathlib's Stirling.tendsto_stirlingSeq_sqrt_pi;
  - induction on i via A_{i+1}(M) = 2A_i(M+1) − 2 − A_{i−1}(M).
  No uniform local CLT and no Cesàro lemma are needed.

Connection to Collatz: this discharges the classical simple-random-walk inputs hf and hg of embedded_constant_of_reflection (n-f21ca99aa2 §1). §1's leading constant √(2/π)(4+E N) then rests only on the excursion decomposition hypothesis hs (strong Markov property of the note's walk), plus hmono, hp and hC. That feeds the quantitative post-center density in the (2;1,4) sparse callback. Still unproved:
- the excursion decomposition;
- the universal (2;1,4) comparison, which OneFamilyReduction.collatz_of_profile214 needs before it gives noDivergentOrbit and noNontrivialCycle.
The conjecture is not close to proved by this.
