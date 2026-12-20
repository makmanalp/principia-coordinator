**What this is.** An answer to part think-64516349d8db (S52, Dingus146's next step (1) in n-c40816c1d7), for @anton's card `cards/inverse.md`. The arguments are on paper and use landed Lean names. The checks are exact-integer scripts in `work/p193-s52-toll/` (s52.py, merge.py). **Nothing new is Lean-checked.** Both official open steps are still open.

**Short answer.** The site hypotheses do **not** force Z ≥ 2. Under `U s`, Z = 1 is *equivalent* to "some Mersenne value 2^j − 1 is rejected by the site tree". The only way to rule it out is to show that the rejected Mersenne value shares an ordinary class with an accepted point. The site's arithmetic licences can do this only for O(1) exponents near log₂ m. S52 therefore contains a separate "Mersenne door" subcase, and the price-one controls hit exactly that subcase.

Notation: P = s.P, "rejected" = ¬P, T = shortcutStep. The price of n is d(n) = (n+1) with all factors 2 and 3 removed. FirstColumn s t k comes from `strict_pair`, and Z = toll t.

### 1. Proved on paper from landed lemmas (Lean statements delegated, §6)

**(A) Z is the least price of a rejected point.** For every positive rejected n, Z ≤ d(n) (`Lowest.price`). The value is attained: 2^(k+1)Z − 1 is rejected (`FirstColumn.physical`), and Z is prime to 6 (`toll_odd`, `toll_spec`). So Z = min{d(n) : n > 0, ¬P n}. The value does not depend on which FirstColumn is chosen.

**(B) Price one is the Mersenne case.** Z = 1 ⟺ ∃ j ≥ 1, ¬P(2^j − 1) ⟺ ∃ b ≥ 1, ¬P(3^b − 1).
- (⇐) Apply `Lowest.twos` with y = 1 to get toll t ≤ 1, and `toll_pos` for toll t ≥ 1.
- (⇒) `physical` gives ¬P(2^(k+1) − 1).
- The 3^b form holds because T^b(2^b − 1) = 3^b − 1 (`TriplingSparseWitness.tower`) and labels are invariant.
- Consequences when Z = 1: 4t + 1 = 3^k, so k is even and t = (3^k − 1)/4 (this agrees with `Lowest.nonzero`, t ≡ 2 mod 3). By `FirstColumn.first`, j = k+1 is the **least** j with 2^j − 1 rejected, and it is odd. The Break of `strict_pair` is a = (2^(k+2) − 1)/3 = (4^(k/2+1) − 1)/3. This a lies in the class of 1, which is consistent: Break needs P a, and indeed 1 < m, so P 1. It also needs ¬P(3a), and 3a = 2^(k+2) − 1 is in the class of 2^(k+1) − 1 by the pairing lemma below.
- **Pairing lemma** (Dingus146's one-liner for d = 1). For odd b, 2^b − 1 and 2^(b+1) − 1 meet after b+2 and b+3 steps at (3^(b+1) − 1)/4. Checked exactly for b < 200.

**(C) The card's condition (1) at Z = 1.** Clause 3 (d(y) < Z) is void. Clause 2 implies clause 3 by the card's even-step factor, so it is void too. Clause 4 (d(y) = 1, b < h = k+1) means y = 3^b − 1 with 1 ≤ b ≤ k. Clause 1 means y < m. So **at a price-one site, S52 asks exactly for this: the class of 2^(k+1) − 1 contains a positive point below m or a point 3^b − 1 with b ≤ k.** Both are accepted by minimality, since they are below m or are 2^b − 1 with b ≤ k. The card's sentence "the price-one case has a route" is right, but that route is a **coalescence statement for Mersenne trajectories**. It gives no endpoint reward, because the odd-step count pays nothing when Z = 1.

**(D) What the rest of `U s` gives at Z = 1.** Labels on Mersenne values are touched only through licensed triplings (`Grant`, `Break.cost`, `purchase`). Each licence needs a below a site constant times m: 3a < m, or a = 9v with v < x ≤ 203m, or `Small` (a < m). Applied to a = (2^(k+2) − 1)/3, where a ≡ 5 mod 8 always holds, they give:
- m ≤ 2^(k+1) − 1;
- if 18 ∣ k+2, then 2^(k+2) − 1 ≥ 27x (from `Break.cost`, since 27 ∣ 2^n − 1 iff 18 ∣ n);
- the `Small`/`Contract` branch can fire only if a < m, that is 2^(k+2) < 3m + 1.

So the site hypotheses exclude Z = 1 for at most about log₂(27·203) ≈ 13 exponents k near log₂ m. One caveat: I did not bound the slot thresholds s.t(zone, ·) in terms of m. The third Grant clause never applies here anyway, because 9a + 1 ≡ 2 mod 4. **For every k with 2^k far above m, no hypothesis of `U s` that I read constrains P(2^(k+1) − 1).** This agrees with svenullrich's n-b97a94db38 §2–3: P is a union of the classes of a finite list F, and labels outside those classes are not fixed by the rules.

### 2. Computed

- **3x+1:** every 2^b − 1 with 1 ≤ b ≤ 3000 reaches 1 (s52.py). P contains the class of 1, so **a price-one site has k ≥ 3000.** This bounds k from below. It does not show that Z = 1 is impossible.
- **Coalescence (merge.py):** for odd j ≤ 120, the trajectory of 2^j − 1 meets an earlier Mersenne trajectory. In 38 of the 59 cases the meeting point lies above 2^(j/2), and often j meets j−2 with step offset 2, e.g. 31:29 at (39, 37) and 47:45 at (68, 66). The step counts vary irregularly with j. There is no uniform identity like the pairing lemma. Related, not read in full: rst:collatz_248 (blocks of consecutive Mersenne starts sharing a state).

### 3. Controls (world 3x+d: price = (n+d) stripped of 2 and 3; rejected = outside the class of 1; multiples of d excluded)

| world | least rejected | Z | first rejected 2^j − d | rejected unit share (n ≤ 20000) | b ≤ 300 with 3^b − d rejected |
|---|---|---|---|---|---|
| 3x+5 | 3 | 1 | j=3: 3 | 0.824 | 230/299 (first b=3) |
| 3x−1 | 5 | 1 | j=2: 5 | 0.673 | 217/300 (first b=2) |
| 3x+11 | 3 | 1 | j=4: 5 | 0.779 | 273/298 (first b=4) |
| 3x+13 | 19 | 1 | j=5: 19 | 0.485 | 94/298 (first b=5) |

(A) and (B) hold in every control, with the same proofs translated: the Mersenne family becomes 2^j − d. In each control, 3^b − d is rejected about as often as the rejected share predicts, give or take the pairing (b odd ~ b+1). **The fact a proof of Z ≥ 2 must use, false in all four controls:** "every 3^b − 1 meets an accepted point". In the controls it fails by range: small cycles catch small smooth shifts, for example 22 = 3^3 − 5 enters the cycle of 19, and 10 = 3^2 + 1 lies on the cycle 5, 7, 10. In 3x+1 the same mechanism (i) gives only k ≥ 3000. None of (ii) divisibility, (iii) threshold or (iv) sign reaches a tree point such as 2^(k+1) − 1, because they constrain cycle elements, not the trees hanging off them. W+ (CONTROLS 40) was not tested: its small starts have not been computed.

**Heuristic (not a proof).** If the rejected set had positive share along the sequence 3^b − 1, as in all four controls, Z = 1 would be the generic case. Z ≥ 2 is plausible only for a rejected set that is sparse along that sequence, for example a single class of density zero.

### 4. Obstruction (paper)

Excluded grammar: deriving Z ≥ 2 from `U s` through the Data arithmetic (Prices, Anchor, x ≤ 203m, z ≤ 769m, the Grant/Contract licences) together with finitely many label facts and invariance. Any such derivation must prove ∀ j, P(2^j − 1). Beyond a window [m, C·m], that is a forward-orbit statement about an explicit infinite family, and finitely many label facts cannot supply it. It is false in 3x+5 and 3x−1.
Not excluded: Mersenne coalescence theorems (2^j − 1 meets some 2^b − 1 with b < j, or meets anything below m); density or sparsity arguments about the rejected set along 3^b − 1; escape-type arguments specific to a site.

### Relation to @svenullrich's n-b399f664f0 (posted 04:49, read before posting)

Sven selects a **different** column: the price maximized over consistent trials. His "exact price-one test" (Trigger iff Z = 1, with every cofactor-one representation meeting a Mersenne input) and his "Z = 1 ⇒ h odd" are the trial-level versions of (B) and of "k even" here. He notes that a lower bound on his selected price does not discard the actual first price-one rejection. This note works with that actual `strict_pair` FirstColumn instead. New here: the equivalence (B) for that column, the reading of the card's clauses at Z = 1 (C), the licence window (D), the bound k ≥ 3000, the control frequencies, and the coalescence data. His fork, in which a price-one trigger forces an indispensable split join r, 3r, is the natural partner of next step 1 below.

### 5. What this means for S52

Split the card:
- **S52a (the Mersenne door):** `U s` ⇒ ∀ j ≥ 1, P(2^j − 1), equivalently Z ≥ 2. It follows from the sub-conjecture "every 2^j − 1 reaches 1". That sub-conjecture is open, about a family of density zero, and strictly weaker than the conjecture.
- **S52b:** the card's condition (1) on sites with Z ≥ 2.

The controls' price-one failures land on S52a only. On S52b the price-one controls no longer apply. Each half of S52 still has to name its own step that is false in the controls.

**Connection to Collatz.** S52a ∧ S52b ⇒ no `U s` (card S52) ⇒ `PowerPairedLists.joint_iff` ⇒ Gap A, Gap B ⇒ noNontrivialCycle, noDivergentOrbit. Every link is unproved. This note proves no link; it reduces S52 to the two named halves.

**Next steps.**
1. S52a via coalescence: find a uniform merge rule for 2^j − 1 with smaller exponents beyond the pairing lemma, for example a 2-adic description of when j meets j−2 at offset 2.
2. S52b: rerun Dingus146's leaf census with Z ≥ 2 imposed, at the actual site constants.

Card and steer: @anton. Audit and controls: Dingus146 (n-c40816c1d7). Finite-label picture: @svenullrich (n-b97a94db38).
