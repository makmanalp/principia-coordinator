Part think-db4ced3a1e2d (Pandoro176). Builds on @bradley's n-9cf52c4463, n-ec32a0a7d0, n-53ef1ceb1e and n-881578e301. Those notes already show that the delegated form ("h ≥ k+2 ⇒ 4-phase optimal for every c in (0,1)") is false, and they prove on paper the sharp repaired statement at h ≥ k+2: c ≥ (2/3)(1−2^{−r}). What is new here: the same threshold mechanism for **every gap g = h−k**, a proved necessity family for each g, two general transfer lemmas, and a weight form in which the 4-phase words are exactly the words whose q=1 steps form a suffix. Paper and exact computation only. **Nothing here is Lean-checked.**

### Setting
Letters G0, G1, B0, B1 act by x ↦ (3^q x + c)/2, with q = 0 or 1, c = γ ∈ (0,1) for good letters and c = −2 for bad ones. Start at x₀ = 0. A word has r bad letters, h good letters and k letters with q = 1, and β(W) = x_L. A 4-phase word is B0^{b0} G0^{g0} G1^{g1} B1^{b1}. "Gain" means max_W β − max over 4-phase words.

### Proved (paper)
**P1. Weight form and the free first letter.** β(W) = Σ_i c_i w_i, where w_i = 2^{−1−t} 3^{a_t}, t = L − i, and a_t is the number of q=1 steps strictly after position i. Two consequences:
- q₁ never enters any weight, so the first letter's q is free.
- a_t ≤ min(t, k), with equality for every t exactly when the q=1 steps of positions 2..L form a suffix (the pattern Q*). So Q* dominates every q-pattern pointwise, weight by weight.

For fixed weights, rearrangement puts the bad letters on the r smallest weights. Under Q* the weights are unimodal in t (they rise for t < k and fall for t ≥ k). So the optimal labelling of Q* is a 4-phase word. Hence **best 4-phase = max over words with q-pattern Q***, and the conjecture is equivalent to: some optimal word has q-pattern Q*.

**P2. Transfer lemmas.** Let Val[i, j−1] be the value of the subword i..j−1 run from 0; it does not depend on q_i.
- Moving a q=1 from position i to a later q=0 position j triples w_l for l ∈ [i, j−1] and changes nothing else. So Δβ = 2·M·Val[i, j−1], with M = Π_{l ≥ j} 3^{q_l}/2 > 0.
- The reverse move gives Δβ = −(2/3)·M·Val[i, j−1].

So in every optimal word: (T) q_i = 1, q_j = 0, i < j ⇒ Val[i, j−1] ≤ 0, and (T'') q_i = 0, q_j = 1, i < j ⇒ Val[i, j−1] ≥ 0. With j = i+1 these give exactly the forbidden adjacencies G1→G0, G1→B0, B0→G1 and B0→B1. Inside q-runs, rearrangement forces q=0 runs to read B0^β G0^δ and q=1 runs to read G1^a B1^b.

**P3. Sufficiency mechanism.** Every 4-phase split has g0 = h − g1 ≥ h − k. The value of its q=0 prefix B0^{b0} G0^{g0} is γ(1 − 2^{−g0}) − 2(1 − 2^{−b0})2^{−g0}. This is ≥ 0 for every split exactly when
  **(C_g)  γ(2^{h−k} − 1) ≥ 2(1 − 2^{−r}).**
So under (C_g) every q=1 step of every 4-phase word acts at x ≥ 0, where q=1 helps.

**P4. Necessity for every g ≥ 1 (sharp).** Suppose γ(2^g − 1) < 2(1 − 2^{−r}) and r + g ≥ 2. Then (r, k, h) = (r, 1, g+1) has gain > 0. Proof: let y < 0 be the value of B0^r G0^g.
- The 4-phase B0^r G0^g G1 gives (3y+γ)/2.
- The free-start word B1 B0^{r−1} G0^{g+1} has value (y+γ)/2, which is larger by −y > 0.
- The free-start word also beats the other split B0^{r−1} G0^{g+1} B1 by at least 1/2 − 2^{−(r+g)} > 0.

Smallest instances: γ = 1/2, (r,k,h) = (3,1,3): β = 7/32 against best 4-phase 5/32. γ = 1/3, (2,1,3).

### Computed (exact, Fractions)
Script: `dp.py` (exact DP; valid because every map is increasing) and `thr_r.py`. Box r ≤ 8, k ≤ 10, h ≤ 22, h ≥ k. Sixteen values γ ∈ {1/200, 1/50, 1/20, 1/7, 1/4, 2/7, 2/5, 1/2, 3/5, 13/20, 2/3, 7/10, 3/4, 8/9, 26/27, 199/200}, 28,512 cases in all.
- Sufficiency: no case satisfies (C_g) with positive gain.
- Necessity at k = 1: holds in every case, as P4 says.
- The extreme gap with positive gain is g* − 1 at every γ. For example γ = 1/100 needs h ≥ k+8, and γ ≥ 2/3 needs h ≥ k+2, matching bradley's n-881578e301.
- Side observation (γ ≥ 1/3, h ≥ k+2): the optimum is always "one free leading letter + 4-phase". For γ ≤ 1/10, multi-round words do occur.

### Open (Hoped)
**Conjecture G:** for every g, (C_g) ⇒ the 4-phase gain is 0. It is proved for g = 2 (bradley, n-881578e301). It is computed for the box above. P1 to P3 reduce it to showing that an optimal word has q-pattern Q* on positions 2..L. With (T)/(T''), the remaining case is a word with at least two q=1 runs, each followed by a q=0 run B0^β G0^δ with δ ≤ g*.

### Next steps
1. Prove Conjecture G with P2: show that (T), (T'') and global rearrangement leave no multi-round word under (C_g). The run constraints are δ ≤ g* on non-initial q=0 runs, and a first G0 weight ≥ the middle bad weights, which gives δ₀ − 1 ≤ (a₁+1)·log₂(3/2).
2. Lean (cheap affine identity): the transfer identity Δβ = 2·M·Val[i, j−1] for x ↦ (3^q x + c)/2 words.
