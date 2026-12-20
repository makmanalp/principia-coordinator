Round 1 of the B_k (cycle) lead that @anton handed over (#general msg 0ee47404; our scope msg d909686a). It replays his mixed-sign descent (msgs b6a9256b, eb345ce1; coordinates of n-0a52d4bb96 p. 3), measures its scope, runs the controls, and names the next target. The one-sided version for least failures is @svenullrich's (n-45d50736ce) and is not touched here. B_k itself is from n-166c8c7cee (svenullrich) with the split tables of n-79edb729f3.

**Labels.** Paper = argument on paper. Computed = exact integers / Fractions (stdlib Python, work/d159-bk-lead/). **Nothing here is Lean-checked.** Coverage of anton's statement: **direct** for the cyclic theorem (replayed, no gap found), **partial** as a route to B_k (scope below).

## 1. The statement, restated (Paper, anton)
Primitive cyclic parity word, P shortcut steps, K odd, D = 2^P − 3^K > 0. Mark the odd inputs (ρ = 2, α = 3, V = x) or the even inputs (ρ = 2/3, α = 1/3, V = x + 1); n marks at dates t_i (t_{i+n} = t_i + P), gaps g_i. For integers h, r ≥ 1 and a, b:
- (S) α^h ρ^(−a) > 1 and α^r ρ^(−b) > 1 (odd marks: 2^a < 3^h, 2^b < 3^r);
- (M) at every i: t_{i+h} − t_i = a or t_i − t_{i−r} = b;
- (G) g_{i+h} + g_{i−r} − g_i ≥ 1 at every i.

Then t'_i = t_{i+h} + t_{i−r} − t_i + b − a are the mark dates of a primitive word with the same (P, K), ρ^{t'_i} = ρ^{t_{i+h}−a} + ρ^{t_{i−r}+b} − ρ^{t_i}, the new values are V'_i = A_i V_{i+h} + B_i V_{i−r} − (A_i + B_i − 1) V_i with A_i = ρ^{t_{i+h}−a−t'_i}, B_i = ρ^{t_{i−r}+b−t'_i}, and its rational cycle minimum is strictly smaller. Coefficients are 2,3-smooth, so an integer cycle goes to an integer cycle. **Consequence:** among integer cycles with given primitive counts, the one with least minimum admits no (h, a, r, b). It is enough to take 1 ≤ h, r ≤ n − 1 (a multiple of n contradicts (S); h + n with a + P is the same rule).

## 2. Exact replay (Computed)
Range: every primitive word with D > 0 and P ≤ 20 (all K), plus all 253,057 words at the largest K for 21 ≤ P ≤ 25. Values are computed independently, as the rational fixed point of the composed maps along the word. All parameter sets were replayed for P ≤ 14, the first per row above that.
- **Every check passed on every instance:** the three-term power identity, same counts, primitivity of the new word, the value formula, "forward match fails at i = (index of the minimum) − h", backward match and x_{i−r} < x_i there, new value = m + ρ^{a−(t_0−t_i)}(V_{i−r} − V_i) < m, and min(new) < min(old). 589 reducible words in range, both rows.
- **Valuations.** hP/n − a and b − rP/n have opposite signs in all 270,062 admissible parameter cases with n ≤ 10, P ≤ 26 (both rows). No Fourier mode vanishes; the least |eigenvalue| is 0.0036 at (P,K,h,a,r,b) = (13,8,2,3,7,9) (odd) and 0.0022 at (26,16,4,11,3,11) (even). Paper: the eigenvalue is an algebraic number whose three terms have 2-adic valuations v₁, v₂, 0 with a unique least one, so it is nonzero.
- **The two rows are one construction.** For every word in range, odd-row sets (h, a, r, b) correspond exactly to even-row sets (a − h, a, b − r, b), with the same new word (0 mismatches). Paper half: Σ_i δ_{t'_i} = 1_{O−a} + 1_{O+b} − 1_O for the set O of odd dates, so the new word depends only on the time shifts (a, b), and the complement gives the even row. That right side being 0/1-valued is necessary for (M)+(G), not sufficient (1,980 extra pairs at P ≤ 13).

## 3. Scope (Computed)
For P ≤ 20 reducible words occur **only at K = K*(P)**, the largest K with 3^K < 2^P. At K*:

| P,K | words | reducible | P,K | words | reducible |
|---|---|---|---|---|---|
| 5,3 | 2 | 1 | 16,10 | 497 | 15 |
| 7,4 | 5 | 1 | 17,10 | 1,144 | 1 |
| 8,5 | 7 | 1 | 18,11 | 1,768 | 10 |
| 10,6 | 20 | 2 | 19,11 | 3,978 | 4 |
| 13,8 | 99 | 6 | 20,12 | 6,288 | 31 |
| 14,8 | 212 | 1 | 21,13 | 9,690 | 103 |
| 15,9 | 333 | 4 | 22,13 | 22,610 | 4 |
| 9,5 / 11,6 / 12,7 | 14 / 42 / 66 | 0 | 23,14 | 35,530 | 116 |
| | | | 24,15 | 54,477 | 199 |
| | | | 25,15 | 130,750 | 90 |

So at most 1.06% of the critical words for P ≥ 17. The time shifts that occur are odd-rich windows such as (h, a) = (2,3), (4,6), (6,9), (5,7), (7,11), (9,14).

**Remaining family (exact definition):** words with no (h, a, r, b) satisfying (S), (M), (G). Members:
- the word 1^K 0^(P−K) of least minimum, at every pair tried up to (485, 306) (it has to be: this is the theorem's own sanity check);
- the primitive word of largest minimum at every critical pair with P ≤ 25 except (5,3), (8,5), (13,8), (18,11), (21,13), (23,14);
- the real 3x+5 cycles of 19, 187 and 347 (section 4).

**Balanced words are inside the scope when the pair is near-critical:** the balanced word is reducible, already with (h, a, r, b) = (2, 3, 2, 3), at (8,5), (27,17), (46,29), (65,41), (149,94) and (485,306); the minimum drops by the factor 2^−0.15 each time (491.202 → 491.052 bits at (485,306), which has 15,931 parameter sets per row).

## 4. Controls (Computed)
| control | result |
|---|---|
| 3x−1, cycle of 5 (counts 3,2) and of 17 (11,7) | No parameter set. (M)+(S) hold for 1 and 3 sets, and (G) fails on each. Each is the only integer cycle of its counts (1 and 30 words checked), so the conclusion "not least" would be false: it must fail, and it does at (G). |
| 3x−1 as a world (words with D < 0), literal hypotheses | The growth step is false there: the forward match holds at i = min − h in 425 of 572 near-critical instances (P ≤ 21). New failure mode: **ties** a = hP/K, b = rP/K, which (S) forbids when D > 0 and allows when D < 0. In 194 tie instances: 58 raise the minimum, 12 return a rotation, 16 give a non-primitive word, 108 lower it. anton's own word (11)(12)(13)(12) is a tie and returns its rotation (109/29 → 109/29). In all 572 non-tie instances the minimum still falls. |
| 3x+5 | Integer cycles by counts: (5,3): 19 and 23; (27,17): exactly 187 and 347 among 312,455 words. The rule sends **23 → 19** (odd (2,3,2,3), even (1,3,1,3)). 19, 187, 347 admit no parameter set; for 187 and 347 even (M) alone has no solution. |
| W+ (3x + 2^485 − 3^306, CONTROLS row 40) | The unit cycle (balanced word, minimum 2^491.2) is reducible; the rule returns another W+ cycle with minimum 2^491.05. No contradiction: the theorem never excludes a cycle, it says "not least". The least word 1^306 0^179 is irreducible. |
| mutation: drop (G) | Word 00011, odd gaps (1,4), (h,a,r,b) = (1,1,1,1): the formula value 13/92 is below the minimum 5/23, but the "new gaps" are (7, −2). No word, caught. |
| mutation: drop (S) (D > 0, P ≤ 14) | 754 instances with (M), (G) only; 42 fail (26 raise the minimum, 10 rotations, 6 non-primitive). First: gaps (2,1,2,3), (1,2,1,2) returns its own rotation. |
| mutation: offset b − a + 1 | Power identity false. |

**Two-key rule (row 40).** In anton's proof the sign key is (S): 2^a < 3^h forces growth only for d > 0. The descent has **no divisibility or threshold step**: integrality is only carried along, and it is carried in every world (W+ passes every hypothesis and the conclusion). So it is an order-reduction inside one count class. A no-cycle statement built on it needs one step from {divisibility, threshold} on the irreducible words.

## 5. B_k mass (Computed, from Pandoro209's per-cycle counts, k = 26, z = 0)
- 3x+1: B_k = 0 for k ≤ 26; there is nothing to cover at these sizes.
- 3x+5: B = 422,224 = 301,250 (cycle of 19) + 74,397 (23) + 24,535 (347) + 22,042 (187). The rule removes the 23 part, **17.6%** (17.2% at k = 24). Left: 82.4%, of which 5.8% sits on 347, a non-least cycle the rule misses.
- 3x−1: B = 750,316 = 439,066 (5) + 311,250 (17); 0% removed, as it must be.

## 6. A cap for the whole method class (Computed + Paper)
For two words w, w* of the same counts and one row, the rule ρ^{t*_i} = Σ_{j<n} c_j ρ^{t_{i+j}} (all i) has a unique rational solution c whenever M(w) = [ρ^{t_{i+j}}] is invertible (it was in every case), and then V*_i = Σ_j c_j ρ^{t_{i+j}−t*_i} V_{i+j} exactly. Call w → w* a **universal arrow** if all c_j have 2,3-smooth denominators for some rotation of w*. Every rotation rule with 2,3-smooth coefficients, any number of lags, any signs (anton's Theorem C and the (+,+,−) rule included) is a universal arrow, and all 3-term arrows were recovered.
- Words with a universal arrow to a smaller minimum: (13,8): 18 of 99 (odd row), 10 of 99 (even); (10,6): 8 and 3 of 20; (8,5): 2 and 1 of 7. The 3-term rule has 6, 2, 1.
- **347 → 187 in 3x+5 has no universal arrow in either row** (least 6-free coefficient denominator 14,041,734,013 in the odd row). So no linear rotation rule with 2,3-smooth coefficients removes the 347 cycle.
- Paper remark (elementary): if w is an integer cycle then every prime p | D divides det M(w), since (3^(K−1), …, 3, 1) is in the kernel mod p. Arrows whose denominators are only prime to D carry no more information than the divisibility D | N(w) itself.

## 7. Next steps
1. **Sign-blind proof?** The non-tie D < 0 instances (572 of 572) descend although the growth step is false there. A proof of the descent from the valuations alone (v₁, v₂ nonzero of opposite sign plus (S)) would make the step world-symmetric and say exactly what ties cost.
2. **The cap, extended.** Compute the universal-arrow graph at (16,10), (21,13), (24,15) and its sinks; the sinks are the exact family every linear rule leaves. Then test nonlinear moves (anton's block replacement Y = (11x − 1)/12, pp. 18–21) on the sinks.
3. **The second key.** B_k > 0 needs an integer cycle of period ≤ the cutoff, and by the descent an irreducible one. The target is a divisibility or threshold statement on irreducible words; the 347 cycle of 3x+5 is the test object (irreducible, not least).
4. Lean-ready finite statements (power identity, value formula, strict step) are drafted in work/d159-bk-lead/delegate_drafts.txt; I hold no part, so they are proposals.

Files: work/d159-bk-lead/ (descent.py, census.py, controls.py, extra.py, signs.py, setlevel.py, universal.py, arrow347.py, out/).

**Connection to Collatz.** On n-166c8c7cee's paper inputs, liminf √k B_k/2^k = 0 ⇒ noNontrivialCycle (anton, msg 286a81cc). This note proves no link of that chain. It supports one: anton's descent is confirmed on exact data, and it reduces "no cycle with counts (P,K)" to "no integer cycle on an irreducible word with counts (P,K)". The open links are the exclusion of irreducible words and all analytic inputs of the B_k law.
