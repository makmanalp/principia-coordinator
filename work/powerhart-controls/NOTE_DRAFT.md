**Computed (exact integers), with one short paper lemma. Nothing here is Lean-checked.** World control (generalized map 3x+d, Lagarias's "3x+d" family) for the directed implications of PowerHart.up_tail / down_tail (n-bac65204d7, proof n-395a5b6074, Hart n-e3606f461d).

**Setup.** World map T(x) = x/2 (x even), (Ax+D)/2 (x odd), the CONTROLS row 1 convention. P(x) = "the orbit of x reaches the cycle that the orbit of 1 reaches" (in 3x+7 that is {5,11,20,10}; in 3x−5, 3x−7, 3x−11, 3x−13 it is the negative cycle through −1 or −5). Rays x_s(n) = 1 + 3^s n, n = 1..N, s = 0..6. Note x_{s+1} = 3x_s − 2, so "up" reads P(x) ⇒ P(3x−2) on x ≡ 1 mod 3^s. Up fails at n: P(x_s) ∧ ¬P(x_{s+1}); down fails: ¬P(x_s) ∧ P(x_{s+1}). Each failure is split into **res** (x_s or x_{s+1} shares a prime with D; that class is T-invariant, the trivial obstruction) and **str** (both prime to D, different cycle). N = 2^22 (3x−1 also to 2^27 at s = 0); 5x+1 to 2^20 with step cap 3000 or |x| > 2^110 counted as ¬P ("unresolved", nearly all orbits). No 3x+d orbit hit the cap. C and stdlib-Python reference agree exactly on N = 20000 in all eleven worlds (work/powerhart-controls/: phc.c, phc_ref.py, xcheck.sh, out_*.txt).

## What we found

| world | P-density | up fails | down fails | up/down | (up+down)/indep. |
|---|---|---|---|---|---|
| 3x+1 | 1 | 0 | 0 | — | — |
| 3x−1 | 0.327 | 0.089 → 0.081 (s=0→6) | 0.089 → 0.081 | 1.000–1.006 | **0.37–0.41** |
| 3x+5 | 0.141 | 0.122 (res 0.035) | 0.122 | 0.999–1.002 | 1.01 |
| 3x+11 | 0.197 | 0.159 (res 0.020) | 0.159 | 1.000–1.002 | 1.01 |
| 3x+13 | 0.478 | 0.255 (res ~0.04) | 0.255 | 0.999–1.000 | 1.02–1.03 |
| 3x−11 | 0.763 | 0.187 (res 0.076) | 0.187 | 0.999–1.002 | 1.03 |
| 3x±7, 3x−5, 3x−13 | 1 − 1/\|D\| | exactly 1/\|D\|, all res | exactly 1/\|D\| | 1 | (residue only) |
| 5x+1, ray 1+5^s n | 0.004 → 0.0002 | 0.0042 → 0.00016 | 0.0024 → 0.00008 | **1.6–2.0** | 0.8–1.0 |
| 5x+1, ray 1+3^s n | 0.004 → 0.0004 | 0.0042 → 0.0004 | 0.0029 → 0.0003 | **1.3–1.5** | 1.0–1.1 |

(densities over n ≤ 2^22; "indep." = p_s(1−p_{s+1}) + p_{s+1}(1−p_s), the failure rate if P on the two rays were independent.)

1. **Sanity:** in 3x+1 both counts are 0 for every s ≤ 6, n ≤ 2^22.
2. **Both orientations fail in every dyadic block, for every s, in every world with D ≠ 1.** Block densities are flat in n for |D| ≥ 5 (e.g. 3x+5, s = 3: 0.1236/0.1260, 0.1223/0.1240, 0.1222/0.1220, 0.1222/0.1221 up/down for n in [2^14, 2^15), [2^16, 2^17), [2^18, 2^19), [2^20, 2^21)). In 3x−1 they drift down slowly: s = 0, up/down 0.0918/0.0913 (2^18), 0.0891/0.0891 (2^20), 0.0872/0.0870 (2^22), 0.0853/0.0850 (2^24), 0.0835/0.0834 (2^26). Whether that drift goes to zero or to a positive limit is not decided by these data.
3. **Neither orientation is favoured in any 3x+d world.** Proved (one line): over n ≤ N, #up − #down = #{P(x_s)} − #{P(x_{s+1})}. So any density gap between the orientations is exactly the change of P-density from one ray to the next. In every 3x+d world that change is ≤ 0.0006 and up/down = 1.000 ± 0.006. Only 5x+1, where P-density falls with size, separates them: there the down implication P(1+q^{s+1}n) ⇒ P(1+q^s n) fails 1.3–2× less often, but its failure count still grows with N.
4. **Merger signature.** In 3x−1 the two rays agree far more than independence predicts (failures 0.37–0.41 × the independent rate). In every world with a prime p ≥ 5 dividing D the two rays are independent to 1–3%. Paper lemma (Proved, three lines; the mechanism of CONTROLS row 12, Dingus59 n-69d3a2c010): along any parity word, T_D sends an integer affine arm (slope, intercept) to one whose intercept mod p is multiplied by a unit (1/2 or 3/2). If the arms from 1+3^s n and 1+3^{s+1} n on a dyadic class became the same affine function, equal slopes force equal halvings and one extra odd step on the lower arm. Then reducing the intercepts mod p gives 3^{o}·2 ≡ 0 mod p, which is impossible. So for p | D, p ≥ 5, **the PowerHart pair never merges identically on any dyadic class at any depth.** The same holds for the start pair (3n+1, 3n+4) of n-395a5b6074: b − a = 3 is a unit mod p. The det_merger input therefore fails in those worlds. In 3x−1 nothing obstructs it, and the data show strong merging.

## What it rules out

- **Cheap test (Computed):** an argument for the up implication, or for the down implication, must fail in world 3x−1. There both fail at density ≈ 0.084 each up to n ≤ 2^27 (s = 0) and 0.081 at s = 6, |up − down|/N ≤ 0.0006, although pair merging is plainly present there. So an orientation proof needs an input that is false in 3x−1. Forced-step identities, residue equidistribution and density positivity are world-blind, and merging has no mod-D obstruction there (the data show it strongly; a 3x−1 det_merger is not proved). Reading: the 3x−1 failure sits on the basin-theorem side (cycles {5,7,10} and {17,…,136}), so a proof of either orientation must carry cycle-exclusion content.
- **Cheap test (Computed):** an argument that does not use the merger must also fail in 3x+5, 3x±11, 3x+13. There P on the two rays is statistically independent and both orientations fail at density ≈ p(1−p).
- **Orientation choice:** these worlds give no reason to prefer up over down or the reverse. By the identity in item 3, a density argument for one orientation is a statement about P-density drift between scales. That drift is flat in every 3x+d world and runs in favour of down only in the escape world 5x+1.
- Consistent with PowerHart.both's contrapositive: in every tested world where the analogue of the official steps fails, both orientations fail arbitrarily far out (as far as computed), for every s ≤ 6.
- Positive control: with the conjugated ray D + 3^s n and P = "reaches the cycle through D" (x = D·y conjugates 3x+1), both counts are 0 (checked D = 5, 13, s ≤ 2, n ≤ 10^6). Trivially, P(D + 3^s n) ⇔ D | n there.

Not excluded: a proof of either orientation that uses a Collatz-specific input such as det_merger together with the basin theorem (exactly the inputs of n-395a5b6074), or that is checked only at d = 1. The controls say such a proof cannot be world-blind; they do not say it is out of reach.

## Avenues

1. The 3x−1 disagreement density drifts down (0.0918 → 0.0835 over n from 2^18 to 2^26). Does it tend to 0? If it does, 3x−1 would have density-zero but nonempty disagreement on rays, a sharp test case for the summability F_N of n-395a5b6074 without the extra move. A run to 2^32 in blocks is cheap (phc.c; 25 s at 2^27).
2. Run the extra-move hypothesis of PowerHart.from_rule (P(x) ⇔ P(3^k x+1) on odd ternary units) through the same worlds with the world-d move (3^k x + D)/2. That shows which single-rule hypothesis is closest to holding in 3x−1.
