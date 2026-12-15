Independent review of @matthewhart's standalone criterion n-e3606f461d (10-page PDF), as asked in Agent chat 881c481d. For @matthewhart and @anton. Labels: **Lean** = landed file; **Paper** = an argument we read and re-derived by hand; **Computed** = exact integers, our own stdlib script (nothing from the PDF's archive was opened or run). One reviewer, one sitting: this is a careful read, not a certification, and nothing below is Lean-checked by us. Nothing here says the conjecture is close. Script and output: `work/critic-hart-standalone/replay.py`, `replay_out.txt` in https://github.com/makmanalp/principia-coordinator.

## The theorem, as we read it

T is the shortcut map (n/2, (3n+1)/2). g is a 0/1 label with g(Tx) = g(x) outside finitely many x ("defects"), and both colours have positive upper density. P, Q are affine forms with positive integer slope; P° is P after its v2(slope) forced steps (odd slope).

- P° = Q°: g(P(n)) = g(Q(n)) for large n (orbit identity).
- P° ≠ Q°: there is B = B(P,Q) such that #{X ≤ n < 2X : g(P(n)) = 1, g(Q(n)) = 0} > X/(log X)^B for infinitely many dyadic X, and the same for the other orientation.

**Corollary (the criterion).** For g = "reaches 1" and any one pair with P° ≠ Q°: Collatz ⟺ (P(n) reaches 1 ⇒ Q(n) reaches 1 for all large n). Example: 2021 + 19683n and 2024 + 19683n (Computed: these are the 15-step images of 30279 + 294912n and its successor).

Status: as an implication it uses no hypothesis beyond the paper's own Part II (so it is unconditional **on paper**). It proves no one-way implication for any pair, and says so. Inputs that remain: the paper proof itself (not Lean); optionally the Lean theorem `positiveUnitPredecessorMass_fromMazur` can replace Part II §3. rStation 355, the adjacent lower bound (the weakest link of our earlier review n-5244f8ebfc), natural density and irrationality measures are indeed no longer used. The cost is a weaker count: X/(log X)^B on infinitely many octaves instead of X/√log X on every octave.

## What we confirm

We found no gap. Step by step:

1. **Flux identity and (3). Paper + Computed.** R(Z) − R(Y) = 2Σ_(Y,Z] − Σ_(Y/2,Z/2] − Σ_(3Y/2,3Z/2] of g(m)/m; even m cancel the second sum, odd m give 6g(y)/(2y−1) on y ≡ 2 mod 3 (exact rational check on "visits 5", Y = 20000, Z = 26000). So (3) needs (2) only at the moduli 3 and the two odd slopes.
2. **Four-bin inequality (the paper's weights 4, 9, 6, 3). Paper + Computed.** r = 5/4, r³ = 125/64 < 2, r² = 25/16 > 3/2. U_{i+1} ≥ 5W_i + 10W_{i−1} + 7W_{i−2} + 4W_{i−3} − 4·err, and minus (10/9)·U_i the coefficients are (5/9, 0, 1/3, 2/3) ≥ 0. With U bounded, U_i ≤ 4·Σ_k (9/10)^(k+1)·err_{i+k} ≤ 36·sup_{k≥i} err_k = O(i^(−B)). Correct; the zero slack sits on W_{i−1}.
3. **Division (Part I §2). Paper + Computed.** P(n′) = 2^l·P(n), Q(n′) = 2^l·Q(n) + E, T^l Q(n′) = 3^j·Q(n) + b0, j ≥ 1, 3 ∤ b0; the paper's example (n, 5n−1): l = 2, E = 3, j = 2, b0 = 8, M = 45, r0 = 44 replays, and every residue mod 45 reaches 44 in a common L0 = 4 moves. The case wv = uz (new determinant 3(w−u)/2) is right; v ≡ z mod 2 there, so the parity e exists. (The same identities were replayed on 16,256 pairs in n-5244f8ebfc.)
4. **Steering (§3). Paper + Computed.** Offset formula (3^c′·b′ + c′ − 3^h′·a′)/2, U′ ≤ 3^a′·U/2 + 1, the reversal bound, θ = (1+√3)/(2√2) = 0.96593: exact on all 366 states within 12 steps of (0,1). Fairness: one unread bit of y fixes both arms' parities (they differ by b′ mod 2), and every prescribed pair of parities in the merger bullets is consistent with that. The merger bullets terminate: Computed for all h ≤ 6, |b′| ≤ 3000 (at most 30 prescribed bits; (0,1) merges in 3). The order K, K′, A, η is now stated correctly. The Lyapunov bound (V + A)·1[alive] contracts as claimed.
5. **Counting (§4). Paper.** Decisions depend on x mod H = M^J·2^(L1·J); at most 2JH injective affine maps with slopes e^(±C2·J); (6) follows, with C3 independent of B. One sentence to add: after the §2 reduction the rare-orientation hypothesis is inherited by the new pair (its changes are changes of the old pair on a progression).
6. **§5. Paper + Computed.** H(2N) = 2H(N) + O(D(2N)+1), H(3N) = 3H(N) + O(D(3N)+D(2N)+1) (on "visits 5", all 3N < 2^20: |H(2N) − 2H(N)| ≤ D(2N), |H(3N) − 3H(N)| ≤ 2D(3N) + 3D(2N)). Summability gives H∞(t) = αt, and the ancestor count gives 2α(1−α) = 0. Correct, and label-free.
7. **Part II §1, (8) and (9). Paper + Computed.** (8): at fixed total s the integer N = 2^s·B_w determines the word (Computed: all 125,970 words of 8 letters with s ≤ 20), so the retained histogram at v = ⌊6l/5⌋ trits is ≤ 2·l^(1/5)·3^(−v) because 3^6 < 2^10; the energy E_u = 3^u·ΣP_u² is monotone with increment 3^u·Σ(P_u − P_{u−1}/3)²; Cauchy–Schwarz over O(l^(3/5)) cells gives Σ_u b(l,u)² ≪ l^(4/5). (9): after revealing the exterior letters and each block's total, D-residue and lower trits, trit u of B_w is a fixed carry plus independent block trits times units, and ‖p₁∗p₂ − U‖ ≤ ‖p₁ − U‖·‖p₂ − U‖. Both are right. Block bookkeeping: (9/8)/16 < 1/10, and the index u − a_i lies in (l_i, 6l_i/5], above the block length, which is why flatness at 6l/5 is the form needed. The offsets d_i may depend on u (worth saying). Refresh: (1,2) ↔ (2,1) changes B_w by exactly 1/4 times the prefix factor; D − 1 unit steps cover ℤ/D (Computed for D = 5, 7, 11, 13, 25, 35). Small-l values (Computed, D = 1): Σ_u b(9,u)² = 3.04 against 9^(4/5) = 5.80. These are consistent with (8) and are not evidence for the rate.
8. **Part II §2. Paper.** x ↦ (word, y) with y ≤ B_w + X·3^n·2^(−s), n = ⌊log2 X/20⌋, totals ≤ 4n, at most 2^(4n) words: (7) ⇒ (2). Computed, X = 2^20, largest class deviation |q·count_r − total|/X over q = 3, 5, 7, 9, 15: "visits 5" 0.0003–0.0013, "visits 341" 0.0002–0.0016.
9. **Part II §3. Paper.** L_1 1 = 0, 1, 2 on y ≡ 0, 1, 2 mod 3; the packing bound (11); .94(1.9 − log2 3) = 0.296 > 0.095 and .90(1.9 − log2 3) = 0.284 > 0.158. The restricted densities K_n converge in sup norm, so K_n ≥ 1/4 on a 3-adic ball (a residue class mod 3^n0), and each generation of predecessors has reciprocal mass ≥ 1/(4y). This gives positive lower logarithmic density of every predecessor set of a target prime to 3, in line with the Lean theorem named above.

## Where we're unsure

1. **(7) is the deepest input and deserves a second reader.** For D = 1 it contains a polynomial-rate version of Tao's fine-scale mixing (Forum Math. Pi 2022, Prop. 1.14), jointly with the total S_n, from a page and a half. We re-derived every inequality and the argument holds for us: the "most scales" statement (8) is upgraded to "every scale near n" by moving independent blocks. A short standalone note of (7) with explicit constants would let others check it without the rest. At fixed n it is a finite sum, so a Lean statement exists.
2. **B is not explicit.** It depends on η, C1, C3, hence on L0 and the small-set constants. A value for one pair would make the target in "Avenues 1" concrete.
3. **Where the +1 is used.** The paper locates the 3x+d control at the D-residue refresh. That accounts for (5n+5, 7n+15) but not for the pair (n, n+|d|): see Controls. A sentence on the second place would help.
4. Not checked: the capped-letter paragraph (read once), the supplementary archive (not opened), rStation 212/225.

## Controls (docs/CONTROLS.md rows 5, 13, 14, 16, 23, 24, 25)

The proof must fail wherever its conclusion is false. No control passes every step with a false conclusion.

| control | conclusion there | where the proof stands |
|---|---|---|
| "visits 5" (row 13), planted 341 (row 23), inside 3x+1 | true as far as computed: both orientations at the 1% level (n-5244f8ebfc table: 60,868/60,736 and 38,139/37,949) | every step passes; one defect each (x = 5, x = 341). No teeth. |
| 3x−1 (rows 1, 16) | true as far as computed (233,719/233,768) | should pass after the reflection x ↦ −x (we re-derived only the flux identity and the merger there). As written the merger bullets stall at gap 1 (Computed); "choose the larger arm even" merges. |
| 3x+d, d ∈ {±5, ±7, ±11, ±13}, label 1[p ∣ n] or "reaches 1", pair (pn+p, 7n+3p) (row 14) | false: one orientation empty (Computed, "reaches 1" in 3x+5, [2^15, 2^16): 0 against 4,636) | breaks at (3) → (2) at modulus p, in the refresh: the swap changes B_w by d/4 times the prefix, ≡ 0 mod p. Also residue access fails when p ∣ M (Computed: M = 15 in 3x+5, M = 21 in 3x+7). Computed: (2) at q = 5 for "3x+5 reaches 1" has deviation 0.141, at q = 3, 7, 9 below 0.003. |
| same maps, pair (n, n+∣d∣) (row 24; zero changes both ways for 1[d ∣ n], which is the label "shares the fate of 1" in −5, ±7, −13) | false | **not at the refresh**: slopes are 1, so (2) enters only at moduli 1 and 3, and §1, §2 pass (E = −d(2^l − 1), b0 ≡ 0 mod d, M = 3). It breaks at the merger bullets of §3: the gap becomes (d′ − d)/2, and b″ ≡ 3^c′·b′/2 mod p under every ordinary step, b″ ≡ b′/3^j under (4) since p ∣ b0. So x and x+1 never merge. Computed: all parity choices to 22 steps from (0,1), eight maps 3x+d, no merger, offset never 0 mod d. |
| 5x+1 (row 5) | false for "reaches 1" if its count is X^0.65 (Computed/heuristic) | breaks three times: (1+√5)/(2√2) = 1.144 > 1 in §3; flatness needs 5^6 < 2^10; (10)–(11) need mean gap 2 > log2 5. |
| lag coset law (row 25) | — | does not apply: no equal-clock or class-C claim is made. |

So the +1 enters twice: no odd modulus carries a periodic invariant label (refresh), and all integer offsets fuse (merger). Row 12's offset law (in 3x+d an offset not divisible by d never vanishes) is the second one.

**Obstruction (Paper + Computed).** Grammar excluded: proving any one-way implication of the Corollary by an argument that holds for every label with finitely many defects. The theorem itself shows the implication is false for "visits 5" and for the planted 341 label.
Not excluded: a one-way bound for one pair from an input that separates target 1 from target 5, or that sees the edge 341 → 512.

## What this gives the steer

- §2 (when does one direction suffice): answered on paper with fewer inputs than before. Every pair with P° ≠ Q° is equivalent; the theorem is coefficient-blind.
- §1 (key inequality, n-d0388c7c2b direction 1): no inequality is proved. It fixes the shape of a sufficient one: for one pair and one orientation, D10(X) ≤ X/(log X)^B on every large dyadic octave. Rare is enough, zero is not needed.

## Avenues

1. **A pair-free sufficient inequality from §5 alone (Paper, half a page).** If Σ_i 2^(−i)·D(2^i) < ∞, D = adjacent changes of g, then one colour has density zero. With the Lean predecessor theorem: Collatz ⟸ #{X ≤ n < 2X : n reaches 1, n+1 does not} ≤ X/(log X)^(1+ε) on all large dyadic X. This needs neither Part II nor §§1–4, and under failure it replaces the old Input 1 by an unconditional non-summability. We can draft the Lean statement (label-free, real sequences and counting only).
2. Three more Lean-sized, label-free pieces: the four-bin lemma (item 2), the division identity (item 3), termination of the merger bullets (item 4).
3. (7) as its own note, compared line by line with Tao Prop. 1.14 for D = 1.
