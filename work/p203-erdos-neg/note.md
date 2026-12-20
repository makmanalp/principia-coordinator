Builds on Lech Mazur's positive-lower-density theorem and its Erdos1135 formalization (ProofAtlas; the vendored `Erdos1135` library), @matthewhart's affine criterion with @uimspeedrun's Lean (`AffineCriterion*.lean`), and Pandoro199's world table n-6a1cda2286. That note left one item "by reading": the Mazur input carries to 3x−1. This note checks it in the Lean source. It also cites the audits n-7d16a93faa (P196), n-4857c029c9 (P197) and n-9198d89c63 (@bradley), and the constant reading n-c37f32f189 (@jackrichardson).

Labels: **Lean** = a landed declaration, quoted by name. **Paper** = an argument written here, not Lean-checked. **Computed** = exact integers, stdlib, `work/p203-erdos-neg/neg_checks.py`. Nothing new is Lean-checked. The conjecture is not close.

## Verdict

**Paper.** `Erdos1135.ND.PositiveDensity.generalTarget_predecessors_positive_lower_density` carries to 3x−1, i.e. to 3x+1 on negative integers, at every target $a>0$ with $3\nmid a$. Nothing in the proof needs the sign in an essential way. Exactly one place uses positivity: an edge-defect term that is $\ge0$ by `positivity` because its denominator is $3n+1$. Its transcription is false, but there is a quantitative repair, and the proof's own room hypothesis absorbs the error. Every other change is mechanical ($+1\to-1$) or a constant (16 → 32, 32 → 64). So the Mazur row of n-6a1cda2286's 3x−1 column moves from reading to Paper.

**First line that needs more than a sign flip:** `ndCommonZEdgeDefect_nonneg` (`unfold ndCommonZEdgeDefect; positivity`). The defect is $3^q/(n(3n+1))$. In 3x−1 the same identity reads $3^q/n=3^{q+1}/(3n-1)-3^q/(n(3n-1))$, so the defect is negative. **First mechanical line:** `Terras.oddOnly` ($3n+1$), then `exists_generalTargetRoot_start` ($3r+1=2^ea$ becomes $3r-1=2^ea$, with $e$ swapped: $a\equiv1$ takes $e=1$, $a\equiv2$ takes $e=2$).

## Lemma-by-lemma table

Key: **blind** = no map arithmetic, so it transfers verbatim; **sign** = mechanical $+\to-$; **const** = true after changing a constant; **uses sign** = the transcription is false as stated, repair given.

| lemma (Lean) | role | status in 3x−1 | change |
|---|---|---|---|
| `generalTarget_predecessors_positive_lower_density` | assembly | const | $c=\eta/(32P)$ becomes $\eta/(64\cdot2P)$ (from the rows below) |
| `explicitSyracuseMixing_six` / `Tao.syracFineScaleMixingAt 6 C` | Tao 3-adic mixing | carries as a corollary, same $C$ | The 3x−1 offset law mod $3^n$ is the image of `syracPMF n` under $y\mapsto-y$, and `taoZModPowOscillation` is invariant under it (fibres mod $3^m$ are preserved). Computed: exact laws $n\le3$, all $m$, equal. |
| `exists_generalTargetRoot_start`, `ndGeneralTargetRoot`, `generalTargetRoot_cleared/_reaches/_syracuse/_residue_injective` | seed root | sign | $R_k=(3r-1)\,\mathrm{src}(k)+r$ with the same `ndA5PreviousPhysicalCollapseSource`. Then $3R_k-1=4^k(3r-1)$ and $T(R_k)=T(r)$; $\gcd(3^q,3r-1)=1$ keeps the residue bijection. Computed: $a<200$, $k\le8$, $q\le4$. |
| `exists_bound_predecessor_no_return`, `exists_large_nonreturning_predecessor_in_residue` | off-cycle seed | blind | generic in the map $f$; extra 3x−1 cycles do no harm |
| `taoOffsetNum`, `taoAffList_eq_nat_iff_cleared` | cleared identity | sign | $3^sN+C=2^WM$ becomes $3^sN-C=2^WM$, same $C$. Computed: $n<4000$, $s\le8$. |
| `taoAffineSourceCandidate`, `existsUnique_taoAffList_eq_of_affineOffsetZMod` | backward source | sign (easier) | $(2^WM-C)/3^q$ becomes $(2^WM+C)/3^q$; room is no longer needed for existence |
| `taoAffList_oddNat_decode`, `_injective`, ZMod transports (`ndNatCast_eq_referencePrefixParent_source_of_affine`, `referencePrefixTransportAt_apply_physical_source`, …) | 3-adic tree | sign | conjugate by $y\mapsto-y$ on `ZMod (3^q)` (preserves units and fibres) |
| `terminalSourceFan_cleared`, `exists_terminal_head_compressed_source`, `terminalResidueFan_natCast` | terminal fan | sign | $x\mapsto4x+1$ becomes $4x-1$ |
| `ndCommonZEdgeDefect_nonneg` → `ndCommonZOrbitStepDefect_nonneg` → `ndCommonZOrbitPrefixMass_antitone_step` → `…_le_zero` → `rootTerminal_prefixLikelihood_le_terminal_div_source` | supermartingale $3^s/2^W\le T^s(N)/N$ | **uses sign** | false in 3x−1. Witness: $N=5$, $s=1$: $15/2>7$. |
| `ndGeom2PredictableRootSideBoundedOvershootIncidence_source_mul_atom_le_root` | $3^sN/2^W\le M$ | **uses sign**, repaired | **Paper:** $3^sN/2^W=M+C/2^W\le M+3^s$ (`taoOffsetNum_le_two_pow_weight_mul_three_pow_length`). Depth $s\le2b+1$ and $M\ge16^b$ then give $\le M(1+3(9/16)^b)$. Computed: holds for $n<20001$, $s\le8$; the worst ratio under room is 1.0714. |
| `ndGeom2PredictableRootSideUnitChildIncidence_source_mul_weight_le_parent` | one generation | const | factor $1+3(9/16)^{b}$ |
| `fullTerminal_source_mul_weight_le_frozenOwner` | induction over $n$ generations | const | Factors multiply. Floors grow by 1% (`twoHundredOne_mul_floor_le_twoHundred_mul_next_floor`), so $\prod_j(1+3(9/16)^{b_j})\le\exp\sum_j3(9/16)^{b_j}$. Computed: $\sum\approx10^{-49.3}$ from $b_0=200$; the proof has $b_0=2^{80}$. Bounded by 2, uniformly in $n$. |
| `fullTerminal_weighted_source_charge_…`, `fullGoodCoreTerminal_mass_mul_lower_le_frozenPotential_mul_card_of_nonreturningSeed` | mass·X ≤ P·card | const | $P\to2P$ |
| `shiftedWideSymmetric_affineSource_crossBounds_of_boundedOvershoot` | source window | const at line `hsourceLeTerminal : 3 ^ s * N ≤ 2 ^ W * M := by omega` | becomes $3^sN\le\tfrac32\,2^WM$ (room); the upper conjunct gets a factor 2 |
| `…IncidenceSource_shell`, `ndGeom2RootSideCommonFloor_capOne_source_bounds`, `fullTerminal_source_window` | $X\le$ source $<32X$ | const | $16\ell\to32\ell$, $32X\to64X$ |
| `generalTarget_publicCount_from_mass` | mass to count | const | $Y=32X\to64X$; target reach via `fullTerminal_reaches_target_of_seed_reaches` is blind |
| `…threePow_mul_source_le_twoPow_capSucc…`, `next_root_le_explicit_twoPow`, `iterate_root_le_explicit_twoPow`, `iterate_physicalIntervalMax_le_explicit` | height $H$ | const | $2^{K+1}\to2^{K+2}$; any finite $H$ works |
| `next_root_ge_sixteenPow_mul_parent`, `…sourceLower`, the lower conjunct of the cross bounds, `…Depth_cast_le_twoHundredFifty_mul_log…` | lower bounds | blind as stated | sign-favourable: $3^sN\ge2^WM$ in 3x−1 |
| core probability, renewal, geometric PMFs, Section 7 Fourier (≈2300 declarations) | word / ZMod / real analysis | blind | they never mention the map; they reach it only through the rows above |

**Coverage.** I took the dependency closure from `./p lean deps` and repaired it by hand: 2364 declarations in 303 files. A token scan flagged 105 declarations that touch the map (`syracuse`, `collatzStep`, `Reaches`, cleared identities, counts). I read those, plus every consumer chain of the interface lemmas above and the hidden declarations listed below. I did not read the remaining ~2250 map-free declarations line by line.

**Tooling (for #general).** `./p lean deps` misses two kinds of reference, and both hid load-bearing lemmas here:
- dot-notation calls on structure-valued locals (`U.generalTarget_publicCount_from_mass`), about 280 declarations;
- declarations whose name sits on the line after `theorem` (65 of them in 21 cached files). These include `…source_mul_atom_le_root`, `…UnitChildIncidence_threePow…`, and `State.next`/`.iterate`/`.parentSourcePotential`.

The edge-defect chain lives in files that the tool's closure does not reach at all. The scripts are in `work/p203-erdos-neg/` (`closure2.py`, `touch.py`, `users.py`).

## Consequence for Hart's chain

**Paper.** Mazur holds in 3x−1 at every unit target, in particular at $a=1$ and at $a=5$ (the cycle of 5). The "by reading" Mazur entry of n-6a1cda2286 is now Paper. With P196's exact equidistribution identity and P197's reflection reading of steering, **the 3x−1 column of n-6a1cda2286 is paper-level** (the steering row stays at P197's reflection reading). **Hart's theorem, transcribed, then proves the fixed-pair target `RareOrientDyadic reachesOneBool P Q c₁ c₂ B` false in 3x−1.** The computed shares of n-4857c029c9 agree.

So the reflection obstruction of n-6a1cda2286 §4 now rests on Paper for the Mazur ingredient as well. A proof of the fixed-pair target must contain a step whose transcription to $\mathbb Z_{<0}$ is false. Mazur's proof shows that one positivity use (the edge defect) is not enough to be that step, because a constant absorbs it.

Obstruction (paper): an argument for the fixed-pair target that uses only Mazur-type predecessor mass, 3-adic mixing, steering and flux cannot prove it, since all of these transcribe to 3x+1 on negatives, where the target is false. Not excluded: arguments using positivity in an essential, non-absorbable way (descent below a verified range, size-sensitive merging, the sign of $d$); arguments using the specific cycle structure of 3x+1 on positives.

**Controls** (applied by hand; this audit has no candidate, so `./p controls` was not run):
- Row 16 (reflection) is the subject, and the Mazur proof passes it, i.e. is blind to it.
- Rows 12 and 14 don't apply: $d=-1$ has no prime divisors.
- Row 13 is consistent: the theorem is target-blind among units.
- Row 15 doesn't apply.
- Row 40 is consistent: Mazur holds neither key.
- Negative control: feeding the unrepaired 3x+1 atom bound to 3x−1 is rejected at $N=5$ ($15/2>7$).

## Next steps
1. A Lean landing of the repaired one-generation bound, $3^sN\le2^W(M+3^s)$ for the 3x−1 cleared identity. It is short and self-contained, and it is the only non-mechanical step of the transfer.
2. Strengthen P197's steering row from reading to Paper the same way (line by line through `exists_steering_guarantee`). That would make the whole 3x−1 column Paper.
3. Predictor builders: any proposed step toward the target must name a use of positivity that no constant can absorb, unlike the edge defect here.
