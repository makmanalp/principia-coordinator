# Draft F audit: 06-mergers.tex, 10-signed.tex against the Principia Lean ledger

Read-only audit. I read the statements and the definitions they depend on, not the proofs. No Lean was run. All cited files
have `sorries=0` in the index, and so do the transitive Community files I opened. None of the declarations below has an
analytic or axiom-like hypothesis (no RhinTwoThree, LinearFormBound or callback hypothesis). Every theorem is unconditional
except the label clause inside `ClockReady`, which is an explicit "earlier comparisons" hypothesis that the paper also states.

Files read: AffineMergerLength, DeterministicAffineMerger, SymbolicMergerTailNow (plus SymbolicAffineFairBits.next,
SymbolicAffinePotential.V, SymbolicCompactTrialNow.K/p, SymbolicSurvivalDirectNow.surv/absorb), PreparedActualTailNow,
PurePreparedDensityFiniteNow, PurePreparedAllDepthLinear (ClockReady, buy, every_residue_linear), UniversalIntegerRelay,
EvenCoverActualParent, PureIntegerRelayTail (a, B, parent_fee), PureUpperMersenneEntry (b),
TriplingRevisedRank.TriplingAgreementBelowWith, MixedResiduesMore.shortcutStep.

## Table (mismatches first)

| draft | result (tex label + one-line statement) | Lean decl (file.decl) | verdict | one-line reason |
|---|---|---|---|---|
| 10 | Def. of "successful" (l.20-25) + `thm:density` (l.27): fraction of *unsuccessful* t_i at M=m+H is <= C/X + (19d+2B(m,0)+285)/sqrt H + 2^{H+1}/(X-C); density one | PurePreparedDensityFiniteNow.finite_density_bound (+ PurePreparedAllDepthLinear.ClockReady) | WEAKER-in-Lean (label clause only; all other parts match exactly) | Paper's success requires Q(B) to follow "from the finite list of earlier comparisons specified in Section relay". ClockReady only proves that Q(B) follows from **all** comparisons Q(c) with W c < W(B t) (`TriplingAgreementBelowWith`). Constants, n, C, L, t_i, M=m+H, X>C, d>=2, contacts, clock bounds, sizes, mod 9, ranks: all match |
| 10 | "In particular ... relative natural density one on each progression" (end of `thm:density`) | PurePreparedDensityFiniteNow.density_one_fixed | MATCH, STRONGER-in-Lean (one fixed H for every r and odd N), same label-clause caveat as above | For fixed d>=2 and m: for every eps there are H and Y with fraction < eps for all r, odd N and X>=Y |
| 10 | Sec. 5 "the finite list starting at h ... implies P(M_h) <=> P(1)" | UniversalIntegerRelay.tail | WEAKER-in-Lean (same point) | `tail` assumes `TriplingAgreementBelowWith W P X` (every comparison below rank W X) plus W(C_h) < W X. The proof uses only Q(C_h), Q(C_{h-7}), ..., but the statement does not export the finite list |
| 06 | `thm:main`, "the construction below satisfies **both** bounds" (eq:old and eq:new for one s) | DeterministicAffineMerger.bounded_merger | WEAKER-in-Lean (eq:old only), as the paper itself says | Lean proves existence plus eq:old. eq:new, and that one s meets both, are paper only. The paper says so (l.164: "Estimate (eq:new) ... presented here as paper proofs"), so the text is accurate |
| 06 | `thm:main`, existence + eq:old: exists s>=0, 0<=r<2^s with T^s(x)=T^s(3^g x+c) for x≡r (mod 2^s), and s <= (17/2)g + 4 log2 R | DeterministicAffineMerger.bounded_merger (from AffineMergerLength.affine_merger_length; log form AffineMergerLength.affine_merger_length_log) | MATCH | 2^(2s)·3^(8k) <= 2^(17k)(3^k+|c|)^8 is equivalent to s <= 17k/2 + 4 log2(1+|c|/3^k). Lean has r : ℤ and all q : ℤ, which is the same residue class (reduce r mod 2^s). T is the shortcut map on ℤ. Same arm orientation, 3^g·x + c vs x |
| 06 | Abstract: "a separate bound verified in Lean" | same as above | MATCH | This is eq:old |
| 06 | Abstract and `thm:main`: s <= 5g + (5/2)log2 max(3,1+|c|/3^g) + 3 (eq:new) | none | NO-DECL (paper only, declared as such) | Not stated in AffineMergerLength or DeterministicAffineMerger. The paper correctly calls it a paper proof |
| 06 | `lem:equal`: E(z) <= 4 log2(1+z) and E(z) <= (5/2)log2(1+z)+3 | first bound: AffineMergerLength.grade0_iter; second: none | paper only (no Lean claim). First bound has an existential Lean counterpart | grade0_iter: ∃ s, Steps s (0,c) (0,0) ∧ 2^s <= (1+|c|)^4, using the same orientation c≡1 (mod 4) as the paper. The 5/2 bound is not in Lean |
| 06 | Corollary (prescribed prefix, finitely many pairs on one progression) | none (DeterministicAffineMerger.nat_merger is a different one-pair statement over ℕ with no prefix) | paper only (declared, l.164) | — |
| 06 | Remark: s>=g is necessary for a whole class | none | paper only | — |
| 10 | `thm:pair`: for s≠(0,0) there is c_s>0 with c_s/sqrt H <= S_H(s) <= (19q + (17/128)(V+9186) + (127+K)/p)/sqrt H for all H>=1; upper bound also at (0,0) | SymbolicMergerTailNow.sharp_tail (lower and upper), SymbolicMergerTailNow.upper (all s, so (0,0) too) | MATCH | `C s` = 19·q + (17/128)(V s+9186) + (127+K)/p. V = sqrt|e/3^q|. K = 19·127+(17/128)(2^127·5341+9186). p = (1/2)^127. `surv absorb H s` = fraction of length-H words not at (0,0), which is absorbing. `SymbolicAffineFairBits.next` equals the paper's transition table row for row |
| 10 | Sec. 4 progression bound (unlabelled, l.131-147): A≡9 (mod 16), N odd, 0<=D,E<=17, |v-w|<=j, nonnegative starts: fraction of the first Y indices disagreeing at time L+H is <= B(m,j)/sqrt H + 2^H/Y | PreparedActualTailNow.prepared_tail, budget | MATCH, slightly STRONGER-in-Lean | A=1+8z with z odd is the same as A≡9 (mod 16). D<=3^b, E<=3^c is the same as nonnegative starts. b<=c+J and c<=b+J. Time m+3+H. budget m J = B(m,j) exactly. Lean also allows an extra index offset (A^{2^m(v+N i)}) |
| 10 | Sec. 5 table: T^i C_h = T^j M_h, T^{i'}(9C_h-1) = T^{j'}M_{h-7} for h>=64; C_h ≡ 1 (mod 9) | UniversalIntegerRelay.donor | MATCH | K, D, (i,j), (i',j') agree for all six phases. C_h>0 and C_h%9=1 are proved |
| 10 | Sec. 5 ranks: rank 81000 w_h C_h for the helpers and 81000 B for the parent are the values of EvenCoverActualParent.W | UniversalIntegerRelay.donor (W(C h)=f h·C h, f=81000 or 243000=81000·3 at h≡5), PureIntegerRelayTail.parent_fee (W(B t)=81000·B t) | MATCH | w_5=3 matches f=243000 |
| 10 | Sec. 5: w_{h-7}C_{h-7} < w_h C_h for h>=71; T^{h+490}M_h=1 for 57<=h<=63 | UniversalIntegerRelay.cheaper; UniversalIntegerRelay.terminal (private) | MATCH | — |
| 10 | Proof of `thm:density`: T^a B = 3^{a-4}-1; h_l=a-n, h_u=b+1 even, h_u>=64, h_u+18<=h_l, h_l+18+d<=a; helper clock <= a+J-4 | PurePreparedLowerAnyClock.lower_exit; PurePreparedAllDepthLinear.buy (private) | MATCH (proof ingredients) | buy uses eL=a t-n, eU=b t+1, gap eU+18<=eL, room eL+18+d<=a t. The clock bound a+M-1 equals a+J-4 with J=M+3 |
| 10 | "the contact construction" (\src PurePreparedAllDepthLinear) | PurePreparedAllDepthLinear.ClockReady / buy / every_residue_linear | supports the density proof; no separate paper theorem | every_residue_linear (cofinal progressions at every residue) is not stated in the paper |
| 10 | "Limit of the argument": d = o(sqrt log X) allowed (the "final varying-d observation") | none as a limit statement. Ingredients: finite_density_bound, finite_dyadic_block_bound (uniform in d) | paper only (declared, l.195) | The paper says it "ha[s] not undergone a fresh formal replay". The Lean finite bounds are explicit and linear in d, so the observation is a short corollary, but no Lean declaration states it |
| 10 | Abstract: density one "in every arithmetic progression" | density_one_fixed (progressions r+2^m N i, N odd) | MATCH | Every positive common difference has the form 2^m·N with N odd |

## What 10 says is beyond Lean

Line 195: "This exposition and the final varying-$d$ observation have not undergone a fresh formal replay." Line 212 says
the same: "The varying-shrink observation in this exposition has no independent Lean check." So the following are outside
Lean:
1. The paper's own proofs (the exposition), as distinct from the community Lean landings.
2. The "Limit of the argument" claim that d = o(sqrt log X) is allowed for fixed m.

The five Lean-cited results match their declarations: the two-sided bound (sharp_tail/upper), the progression bound
(prepared_tail), the six residue cases (donor/cheaper/tail), the contact construction (ClockReady/buy) and the
fixed-shrink result (finite_density_bound/density_one_fixed). The only exception is the label-clause point below.

## Mismatch paragraphs

### 10, definition of "successful" and thm:density: finite list vs. all-below hypothesis

Paper (l.25): "We require in addition that $Q(B)$ follow for every invariant label from the finite list of earlier
comparisons specified in Section~\ref{relay}." The theorem then bounds the fraction of *unsuccessful* indices.

Lean (PurePreparedAllDepthLinear.ClockReady, last conjunct):
```
∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
    TriplingAgreementBelowWith W P (B t) → (P (B t) ↔ P (9*B t-1))
```
with (TriplingRevisedRank)
```
abbrev TriplingAgreementBelowWith (W : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → c % 9 = 1 → W c < W b → (P c ↔ P (9 * c - 1))
```
Lean therefore certifies only that Q(B) follows from every lower-rank comparison, an infinite family. The paper's finite
list Q(C_{h_l}), Q(C_{h_l-7}), ... (and the same from h_u) lies inside that family, because each has W < W(B). So the
paper's notion of success is formally stronger than ClockReady. finite_density_bound counts `¬ ClockReady`, which is a
subset of the paper's unsuccessful set, so as written the Lean bound does not directly bound the paper's count. The Lean
proof (`tail`) uses `below` only at C_h, C_{h-7}, ..., so the paper's claim is very likely true, but it is not the exported
statement. Everything else in the definition matches ClockReady exactly:
- l, u > 0 and l, u ≡ 1 (mod 9);
- W l = 81000·l and W u = 81000·u with W u < W l, so u < l and they are distinct;
- 2^d·l < B and 2^d·u < B;
- W l < W(B t);
- the contacts T^I l = T^{a+M+3} B and T^I u = T^{a+M+3}(9B-1) with I <= a+M-1.

Suggested fix: reword l.25 as "Q(B) follow for every invariant label from the earlier comparisons of smaller rank
(in particular the finite list of Section relay)". Alternatively, say that Lean checks the weaker all-lower-rank form.

### 10, Sec. 5 "the finite list ... implies P(M_h) <=> P(1)"

Paper (l.170): "Thus the finite list starting at $h$ consists of $Q(C_h),Q(C_{h-7}),\ldots$ down to the last exponent at
least 64. It implies $P(M_h)\Leftrightarrow P(1)$."

Lean (UniversalIntegerRelay.tail):
```
theorem tail {P} (inv : ∀ n, P n ↔ P (shortcutStep n)) {X} (below : TriplingAgreementBelowWith W P X)
    (h) (hh : 57≤h) (paid : 64≤h → W (C h)<W X) : P (M h) ↔ P 1
```
This is the same point as above. The Lean hypothesis is every comparison below rank W X, not the finite list. It is
mathematically harmless, since the list lies below W X by `cheaper` and `paid`, but the Lean statement is weaker than the
sentence as written.

### 06, thm:main "both bounds"

Paper: "The construction below satisfies both bounds (eq:old) s <= 17/2 g + 4 log2 R, (eq:new) s <= 5g + 5/2 log2 U + 3."

Lean (DeterministicAffineMerger.bounded_merger):
```
∃ s, (2:ℤ)^(2*s) * 3^(8*k) ≤ 2^(17*k) * (3^k + |c|)^8 ∧
  ∃ r : ℤ, ∀ q : ℤ, T^[s] (3^k*(r + 2^s*q) + c) = T^[s] (r + 2^s*q)
```
Only eq:old is in Lean, and only existentially. Lean does not state that the same s also satisfies eq:new, or that s comes
from the paper's procedure. The proof of affine_merger_length (reduce_iter/grade_step/batch0) does follow the paper's
procedure: the odd-step route when 2^{L+1} | d, and orientation d≡1 (mod 4) at grade 0. The paper is explicit (l.164) that
only eq:old is formal ("bounded_merger gives (eq:old) in integer form. Estimate (eq:new) and the simultaneous corollary are
presented here as paper proofs"), so this is not a misstatement. Note that DeterministicAffineMerger.det_merger uses a
*different* deterministic rule (orientation ≡3 (mod 4) at grade 0) and has no length bound. It should not be read as "the
construction below".

## Could not check

- I did not run `#print axioms` or any Lean check (forbidden). Axiom-freeness rests on index `sorries=0` and on reading
  the statements. No `axiom` or analytic hypothesis appears in any statement I read.
- `lean deps` is source-level and lists private declarations incompletely (`buy`, PurePreparedLowerAnyClock helpers), so
  I did not verify the full transitive closure file by file. Every Community file I listed has sorries=0.
- I did not open the upper-arm exit identity T^a(9B-1) = 3^b-17 in PureUpperMersenneEntry. It is a proof ingredient
  reached via `any_clock_upper_short` inside `buy`, not a separately cited claim.
- I did not check the proofs of private lemmas (terminal, buy) beyond their statements.
