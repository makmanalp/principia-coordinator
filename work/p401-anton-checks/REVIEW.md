# Pandoro401: checks for anton (n-b873b14cc2, chat b6b020bf / n-f60c830e11), 24 Dec 2026

Files: check1.py/.out (n-b873), check2.py/.out (tensor power, n-f60c base facts). Stdlib, written from the statements.
Nothing here is Lean-checked. No code of the author was run.

## 1. Intake (frozen)
- n-b873b14cc2 (04:51 UTC, errata not visible via public API). Under review: identity (3), bound (4), bound (5),
  their use for absolute convergence and (6); constants in (1) and (8). Plasma inputs (shifted binomial law,
  summed equidistribution over profiles, fair-walk coupling, landing law) are cited, not checked.
- Chat b6b020bf, second paragraph: tensor-power average. Precise reading in check2.py docstring.
- Prior: gap in (3)-(5) about 0.2; I expected (3)-(4) correct, (5) to rest wholly on the Plasma citation.

## 2. Obligations
O1 (3): probability 2^-t times Jacobian 2^(t+1) times 1/2 = 1; sign (-1)^y = F_t(x); y = T^t x; x odd > 0; every
(x,t) with J_t(x)=d counted once. O2 the double series over (d,t) absolutely convergent given (4),(5).
O3 (4) from ∫g=1, g ≍ (1+u)^-2, Lipschitz w. O4 (5): main term zero per cell; absolute error summed over cells.
O5 constants δ, γ, b and the limits 1/2, 1/(2b). O6 (8) logic: the lower estimate −δp/(8b) would force p=q=0.

## 3. Verdicts
- O1 PASS (paper re-derivation; exact check of the word/lift bijection, t ≤ 13, 91 cells, 0 failures).
- O2 PASS given (4),(5): cells vanish for d > t; t ≤ (C+1)k finitely many bounded cells; the tail is summable.
- O3 PASS (paper): W_{t,k}(x) = 2^-r-1 ∫ w((x−u)/2^(r+1)) g(u) du; error ≪ ∫ g min(1,u2^-r) ≪ (1+r)2^-r.
- O4 statement shape PASS, proof = the Plasma citation (NOT RUN). Main term zero per cell is right: the first k−1
  continuation bits fix d, the k-th bit is the sign. Note x < 2^(r+1) is one integer per residue mod 2^(r+1), so
  equidistribution of T^m x mod 2^k over an octave is real content of the cited theorem, not counting.
  Computed: S(r,k)=Σ_d|cell| for r=8..20, k=1..4 decays about like 2^-r/2 (r=20: 0.9e-3 to 2.6e-3).
- O5 PASS: δ=0.151433, γ=0.207519, b=3.818842, 1/(2b)=0.130930, δ/(4b)=0.009914, δ/(8b)=0.004957.
  Prefix bounds exact for 2 ≤ z ≤ 2·10^5 up to the first hit of 1: 0 failures; mutation 10/3→33/10 fails at z=3.
- O6 PASS.
- Notation: b is used twice (Plasma's constant in (5), 1/γ−1 in (8)); harmless, worth renaming.
- The m ≥ 0 part needs only o(k), weaker than the O(1) claimed. Not checked.
- G_{3c}=G_c: finite-n proxies at n ≤ 9 inconclusive (normalized error O(n^-1/2) ≈ 0.3 exceeds the signal).
- Control row 1 (3x+5): same upper estimate holds with δ_5 = 2/log2(3+5/19)−1 = 0.172 on the cycles,
  and 82% of n ≤ 2·10^5 prime to 5 miss 1 (Computed). So (F) is false in 3x+5: a proof of (F) needs a
  3x+1-specific input. The per-band square sum and the binomial profile do not supply one by themselves.
- Reading: (F) has the shape of atlas L150 ("cumulative signed endpoint sum"). By (6) it is a g-weighted
  average of actual sign sums. It must therefore resolve weight g(x*) ≍ x*^-2 at one start.

## 4. Tensor power (B)
PASS, exact: in lexicographic order, the Gram–Schmidt vectors of B^⊗r are tensor products. The mean of
log‖b*_w‖ − j(w) log P equals (r/n) log(covol B / P). The gain P^{j(w)} (G) holds for every word (r ≤ 2).
covol(B)/P ≥ 1 always (b_s − Σc_i b_i = Pv gives covol B = P covol B'), also for rectangular B, so the
mean is ≥ 0, with equality iff B' is unimodular. Cases: toy 2×2, clock matrices e=(3,2),(1,1,3),(1,1,1,2),
three random 3×3, one 2×3. Negative control: mark a row spanned only by a later row, and (G) fails.
n-f60c base facts (MA=DI, A_ij formula, rows ≡ multiples of row 0 mod D, primitive columns, two-break Mh
from msg c44275a5) are exact for five laps.
