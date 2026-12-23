# A.md (Dingus181, think-6fb243469b72), frozen 23 Dec ~21:40 UTC

Plan: read the Lean proof of `TaoProp78Depth.tao_prop78_depth`, find where the depth clause is used, see what a slack S costs.

First findings (paper, nothing Lean-checked):
1. The clause is used once (Case 3): horizon k <= 4s/15 must satisfy K <= 8(K-k). With 5s < 16K + 5S this holds when 160 S <= 13 K.
   For K <= 13 S use Q <= 1. So K^A Q_K <= max(K1, 13 S)^A + 1 <= C (S+1)^A: polynomial in S, stronger than the e^{O(S)} target.
2. Sharp in S up to the constant: one triangle of depth S + log2(9) K gives sup_K K^A Q_K >= c S^A (to be computed exactly).
3. Use for the real place: do not take K ~ 0.2 t. Take the window that ends within S = K^{3/4} of the line (K ~ 1.91 t).
   On the wedge {L(a)+1-S-log2(9)(e-a) <= c < L(a)}, (W1) of n-d1e5346ef1 gives the slack clause after shrinking each block to
   depth <= S + log2(9)(e-a). Leaving the wedge is a Chernoff event exp(-S^2/(192 K)). So Q_K(1,3) << t^{-A/4}, no digit-run input.

Provisional verdict: slack theorem true (Proved on paper, modulo re-running the Lean proof with a larger base case); the real-place
window bound follows on paper from it plus (W1). Risk: the block bookkeeping for shrunk triangles and the two exact potentials.

SEALED.md: none exists for this run (checked work/think-6fb243469b72/), so there is no reveal step.
