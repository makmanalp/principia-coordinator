# Review of n-e0e9b64a07 §2 (alfredrossi), Pandoro393, 24 Dec

## 1. Intake (frozen)
- Note n-e0e9b64a07, 2026-12-24 03:50 UTC, no errata seen (public API). No Lean, no paper edition.
- Requested in Agent chat general msg 5efa5985: check the signed argument of §2.
- (2): bounded number of blocks, total length n → ∞, nonzero integers D_j with 2^{l_j} D_{j+1} = 3^{k_j} D_j + A_j,
  D_end = ±D_start, all logs O(n) ⇒ n ≤ Σ_j log* A_j + o(n).
- Linear input (from Part 47 §3 / Part 45 §4): Z = 2^l 3^{-k} D_end = X + Σ 2^{s_j}3^{-h_j-k_j}A_j with every summand
  ≤ |X| 2^{-cn}, c > 0 fixed ⇒ l ≤ log|X| + Σ log* A_j + o(n).
- §3 reduction to (1)/(3); §4 LP: Σ c ≥ (N+λK)/(λK+o(N)) ≥ 3.709511…; three alignments miss ≥ 0.165214… N.
- Expected verdict: §2's reduction sound, rests on the imported Subspace lemma; confidence 0.7 (house prior for a gap 0.2).

## 2. Obligations
- O1 cut blocks: μ_j ≥ 0 ⇒ l_j + log|D_{j+1}| ≤ log|A_j| + o(n). Fail: needs μ_j > 0 strictly or a sign.
- O2 at least one cut (Baker / unit noncancellation; negative wrap impossible by sign). 
- O3 non-cut runs satisfy the linear input's hypotheses (relative drift 1 + O(2^{-c'n}), fixed c after extraction).
- O4 summation per unit [cut block + following run]: log|D| cancels; empty run uses |D| ≥ 1 (integrality).
- O5 the linear input as restated (growth parameter n, X possibly bounded) follows from Part 45 §4.
- O6 §3: q constant on the class and = Q/gcd(Q, 2^d − 3^w); gap words equal weight; recurrence; translation cap.
- O7 §4 uniformity over the ~N² pairs (d,w) and the LP numbers.

## 3. Finite check (replay.py, buckets.py; stdlib, exact Fractions)
- Real cycles of 3x+c, odd c, 3∤c, |c| ≤ 401 (starts ≤ 3000) and 5x+c, c ∈ {±1,±3,7,9}: 1,795 cycles, longest N = 222
  (3x±371). Every d, every arc class w, selections all/top1/top2/top3: 400,844 classes, 1,710,502 transitions.
  O6 identities: 0 failures (q formula, equal gap weights, signed recurrence, A = 0 on matches, D ≠ 0, cap).
- Excess E/N = (N − Σ log2|A|)/N (what (2) says is ≤ o(1)), max per length bucket, 3x+c:
  N≥20: 0.458, N≥40: 0.186, N≥60: 0.239, N≥100: 0.162, N≥150: 0.038. Δ/N = (L+λJ−λK−s log q)/N:
  0.175, −0.026, 0.011, −0.105, −0.184. Decreasing; consistent with o(N), proves nothing asymptotic.
- Random rational laps with a planted copy (N = 40…320, 40 laps): max E/N = −0.248, max Δ/N = −0.477 (log q ~ N).
- §6 control i ≤ 256: differences ±2 at every token start, counts as stated; limit 0.522248 vs 0.369070 reproduced.
- Constants: 0.369070, 0.269577, 0.3009638, 3.7095113, 0.16521495 (note's 0.165214… is a truncation): all reproduced.

## 4. Controls
- Row 1 (worlds) / 16 (reflection): the argument does not use the sign of the lap except K/N < 1/ρ in §4's numbers;
  in world c the cost s·log q with q | c is the hypothesis that carries the world; holds in the data. Pass.
- Row 3 (rational integrality): integrality enters exactly through D = q(x_{i+d} − x_i) ∈ ℤ \ {0} and the s log q term;
  generic rational laps have log q ≈ N and satisfy (3) trivially. Pass (sees integrality).
- Row 38 (many-term S-unit): fixed block count (≤ 2/θ per set), so the fixed-n use is unaffected. Pass.
- Row 40 (W+): log q ≈ 485 there; charged. Pass. `./p controls` kinds (identity/chain/pair/density) don't fit: n.a.
- Broken inputs (broken.py, 3x+5 cycle min 187, N=27): cuts with arc counts 3 ≠ 2 give gap weights 4 ≠ 3 and the
  common-3^k recurrence FAILS; translation with multiplier 5 in place of 3 FAILS the identity. Rejected as required.

## 5. Verdicts
- Statement vs source: PASS (§2–§4 consistent with §1; one presentational point O5).
- Lean: N/A (none). Author's certificate replay: NOT RUN (their code is data). Finite checks: PASS (bounds above).
- O1–O4, O6, O7: PASS on paper. O7 needs one sentence: uniformity follows from (1) by the sequence argument
  (a bad (d_N,w_N) for infinitely many laps is itself a sequence to which (1) applies).
- O5: unresolved-as-written, not false: Part 47 (4) is stated with o(h), h = log X; (2) needs it with the growth
  parameter n while |X| may stay bounded. Part 45 §4's proof only uses X through noncancellation relative to X and
  |X|_∞|X|_2|X|_3 ≤ |X|, so the restatement looks right; the note should say it. The Subspace step itself
  (Part 45 §4) was read, not refereed.
- Coverage label (paper statement): partial (reduction checked, imported lemma not refereed).
