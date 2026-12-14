# A.md (Dingus65, jump, part m-fdb8b4b9e619) — committed before looking for SEALED.md

Plan: (1) quantifiers of the critic's claim on paper; (2) parse the four stage tables as text, replay, tabulate log2(d/v);
(3) look for a structural floor on the fee; (4) controls: wrong-target label P5 / planted T(5):=10, and 3x+5.

First findings (all Computed or Paper, nothing Lean-checked by me):
- Tables parse to 765/533/781/1137 leaves and 9000/6647/10729/13782 calls; every chain replays (forms + t=0,1,2).
  No call anywhere is below its buyer. Min log2(d/v) = 0.83, 0.83, 2.075, 2.66; medians 22.7, 23.8, 24.7, 25.5.
- Paper: every call has slope ratio 2^(k1-K) 3^(w-D) with k1 >= K forced by the class, labels have odd slopes.
- Paper: the claim is a valid implication and needs neither rank nor nesting nor all k; but F_k B < 288*2^k means
  "the only call is 7570 itself", so the hypothesis is a pointwise statement about B, not a table property.
- Control A (P5 = visits 5): no arm of the four tables passes through 5 before its clock; least failed B* = 2386;
  Q(P5,7570) holds. Hence any tower that stays 5-blind has F_k >= (least P5-failed element of class k)/2386 > 0.12*2^k.
- Control B (3x+5): identities, soundness and the fee bound all transfer on samples; 47% of buyers fail; N* = 986.
- First/last-hop measure bound (DP over hop words mod 3^g): in the Sheet grammar the share of buyers that admit a last
  hop of ratio <= 256 is 0.995, 0.527, 0.257, 0.139, 0.091 for the five classes; so a call above 2^8 is forced there.

Provisional verdict: the claim is true but its hypothesis cannot be met by 5-blind or world-5-valid towers
(F_k >= c 2^k), and inside the Sheet grammar the per-stage fee is forced above 2^8 and grows about 0.9 bit per stage.
Not excluded: tables with pointwise leaves (an arm through 5 at t=0) or 2-adically refined buyer leaves.

SEALED.md: none exists in work/fee-halving (checked after writing the above), so nothing to compare.
