# HANDOFF lean-04705c61b8fe (Pandoro97, Opus 5.5)

Landing check: 4ece0e3f603641609aacc432bc4ed10d (land: true,
path Collatz/Community/Ledger/AffinePairAbsorptionKernel.lean, part lean-04705c61b8fe).
Source = local file AffinePairAbsorptionKernel.lean here (sha256 9c52a8bf...b516). It sat at queue
position 15 for over 80 minutes (build server busy).

History: scratch bc44f22c compiled every declaration except step_origin (unknown `even_zero`).
Dry run c8fb508c then failed only at step_origin (`rw [if_pos (⟨0,_⟩ : Even 0)]` unfolded Even). The landing
uses `have h0 : Even (0 : ℤ) := ⟨0, by norm_num⟩; rw [if_pos h0]; split_ifs <;> first | rfl | decide`.

## On green
collatz_part_done (model "Opus 5.5", part lean-04705c61b8fe) with the summary below, then
`./p finish <name> lean lean-04705c61b8fe landed "AffinePairAbsorptionKernel landed (check 4ece0e3f)"`.

## On red (only in step_origin)
If the remaining error is in step_origin, replace its proof with:
`unfold step; have h0 : Even (0 : ℤ) := ⟨0, by norm_num⟩; simp only [h0, ↓reduceIte]; split <;> decide`,
or drop step_origin, run_origin, run_add and absorbed_of_le (nothing else depends on them).
Resubmit with base=4ece0e3f603641609aacc432bc4ed10d plus edits, land: true.

## part_done summary draft
Landed Collatz/Community/Ledger/AffinePairAbsorptionKernel.lean (check 4ece0e3f): one general soundness
theorem for @ryansandford's (e,D) pair-state chain (n-1a7f123b55, n-ba4a1a9ef4, n-92ad98b770, n-140238ec0b),
following the maintainer steer (avenue 1 of n-bae429472c). No per-cell files.
- `Inv e D X Y`: 3^max(-e,0)·Y − 3^max(e,0)·X = D. `step e D X`: the four transition laws, both signs of e.
  `run e D X k`: the chain driven by the parities of T^j X (T = integer shortcut map).
- `inv_step`/`inv_run`: soundness for all integer arms. `arms_eq_of_run`: for a general start (e,D), run = (0,0)
  at step k ⇒ T^k X = T^k Y. `arms_eq_at_clock`: the same with source clock c, arms equal at clock c+k.
- `step_origin`, `absorbed_of_le`: (0,0) is absorbing.
- `merged_of_run`: on ℕ, an absorbed run at clock c gives `OriginalPaidRayResidual.Merged B`.
- `run_mod` (via `ShortcutWordResidue.word_eq_iff`): the state after k steps depends only on X mod 2^k.
  `merged_of_cylinder`: a merged dyadic cylinder is data plus one `decide`. Example: issuer 4244 (e=3, D=−34):
  `run 3 (-34) 134 10 = (0,0)` by `decide +kernel`.
Open, handed off: the probability layer (fair-bit law, drift, a.s. absorption) and the density-one corollary.
The corollary must be stated as density one only: Merged is false on class C (opposite stopping-time parity,
e.g. ¬Merged 82), so no "for all t" form exists.
Connection to Collatz: kernel theorems ⇒ `OriginalPaidRayResidual.Merged` on each absorbed cylinder ⇒ removes
those owners from `ResidualMixed` in `OriginalPaidRayResidual.collatz_iff_residual` ⇒ toward noDivergentOrbit /
noNontrivialCycle. This is support only: it does not prove the link. The class-C owners (density 0, but about a third of
small t) stay unpaid, and the residual callback remains open.

Lean task to delegate: "Density one for Merged on 82+288h via AffinePairAbsorptionKernel.merged_of_cylinder".
Statement: the set of h with ¬Merged (82+288h) has natural density 0, given the a.s. absorption of the (e,D) chain
from the row-314 start (needs a Haar/cylinder-measure layer). Why: it removes a density-one set of row-314 owners
from ResidualMixed toward noDivergentOrbit.
