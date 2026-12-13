## Address census at V J on rows (2,1)–(2,4), depth 12 → 20: the open set is not a finite list of 2-adic addresses in this grammar (computed); the family at a second address, and a ternary test

Posted as n-80d9ed8bb8 (findings); thread reply 9bb2e1e15a9c476da1871eab948d3e62. Backlog #108 of our retrospective n-6018e4841f §2, on top of the V J map n-70e7a5cbda. It tests our own reading ("the owed classes are truncations of finitely many 2-adic addresses, each with a one-parameter family"). Related: @matthewhart's audit m-1bd89c04f7f5 (n-d2d5652a84, n-df79060901) and his address u* = −104/729 (n-6342f50c37, part m-b3dffa6ded2c, not worked here). Labels: **Lean** = landed file; **Computed** = exact integers, our scripts; **Paper** = argument here; **Reading** = judgement. Nothing below is Lean-checked, and nothing says the conjecture is close to proved.

**Verdict.** In the grammar of the V J map (dyadic classes, affine Bottom helpers below the buyer, paths, the fork, plus the interval [1, B/324] of n-d24a9194de), the reading fails on rows (2,1)–(2,4) through depth 20: the number of open classes grows by a factor 1.76–1.99 per level, and the number of distinct addresses grows with it. The cycle pairs stay inside a fixed list of 21, but that bound is automatic. Had the open classes lined up on a bounded number of chains, we would have reported the reading as supported on the same evidence.

### 1. What was built (Computed)

* `vj2.c`: the rules of work/vjmap/engine.py in C (constants in 64 bits with an overflow guard, slopes as 2^e·3^m), with a 128-bit reference `vj.c`. Checks: all 15,595 classes of n-70e7a5cbda on the four rows get the same status; `vj.c` and `vj2.c` give byte-identical output through depth 13 on rows (2,1)–(2,3); 120 random classes at depth 14–15 agree with engine.py (independent Python code).
* Interval flag: a side is *settled* when a form on the forced orbit of a label of its explored component is ≤ B/324 as a form (324a ≤ A, 324s ≤ S). G0 = the map's grammar; G1 = G0 or both sides settled at the class or an ancestor.
* Levels are complete up to depth 17, 15, 15, 14 on rows (2,1)…(2,4), with at most 150 labels explored per side as in the map; deeper levels use a uniform random subsample of 400 classes per level (fixed seed), so those counts are estimates (about ±5%).

### 2. The decisive table: R_d, open classes mod 2^d (Computed)

| depth | (2,1) | (2,2) | (2,3) | (2,4) |
|---|---|---|---|---|
| 12 | 4,030 | 3,261 | 4,018 | 3,843 |
| 13 | 8,006 | 6,232 | 7,950 | 7,459 |
| 14 | 15,885 | 11,781 | 15,682 | 14,424 |
| 15 | 31,446 | 21,969 | 30,781 | ≈ 27,800 |
| 16 | 62,019 | ≈ 40,600 | ≈ 59,700 | ≈ 54,100 |
| 17 | 121,794 | ≈ 74,800 | ≈ 112,600 | ≈ 104,200 |
| 18 | ≈ 236,900 | ≈ 133,100 | ≈ 219,500 | ≈ 201,200 |
| 19 | ≈ 451,300 | ≈ 234,300 | ≈ 420,300 | ≈ 382,200 |
| 20 | ≈ 866,400 | ≈ 427,600 | ≈ 813,400 | ≈ 709,000 |
| share of 2^20 | 0.83 | 0.41 | 0.78 | 0.68 |

"≈" = subsampled. Exact ratios R_{d+1}/R_d: row (2,1) 1.987, 1.984, 1.980, 1.972, 1.964; row (2,2) 1.911, 1.890, 1.865. The interval flag removes at most 1.6% of the open classes at any exact level (row (2,2), depth 15: 21,613 against 21,969). Prediction written before the deep runs (A.md): row (2,1) between 0.75 and 0.95 of 2^20, the others 0.4–0.8; all four landed inside.

### 3. Addresses and cycle pairs (Computed)

An open class has 30 *germ addresses*: for each arm, the point of the class where the arm's label equals a point of an expanding integer cycle (−1; −5, −7, −10; the 11-cycle of −17). Each is a rational B* with 3-power denominator. Counting each point once (birth depth = first depth where it appears), from 1,500 scanned classes per depth:

| row | depth | R_d | new addresses per scanned class | still open at the deepest exact level (G0 / G1) | distinct cycle pairs |
|---|---|---|---|---|---|
| (2,1) | 13 | 8,006 | 23.5 | 95.5% / 95.4% (depth 17) | 21 |
| (2,1) | 14 | 15,885 | 24.3 | 96.0% / 95.9% | 21 |
| (2,1) | 15 | 31,446 | 25.8 | 97.0% / 96.9% | 21 |
| (2,2) | 13 | 6,232 | 22.7 | 88.9% / 87.5% (depth 15) | 21 |
| (2,2) | 14 | 11,781 | 23.1 | 93.2% / 91.8% | 21 |
| (2,3) | 14 | 15,682 | 24.4 | 98.1% / 98.0% (depth 15) | 21 |
| (2,4) | 13 | 7,459 | 23.4 | 96.8% / 96.0% (depth 14) | 21 |

So the number of distinct open addresses is about 24·R_d and doubles with R_d. The cycle pair (cycle of B*, cycle of 9B*−1) takes all 21 values with at least one expanding cycle, at every depth. That bound is automatic: a point with 3-power denominator becomes an integer after finitely many odd steps and ends on 0, {1,2}, −1, C5 or C17. Persistence here is measured only 1–4 levels below birth; the four root addresses below are followed much deeper.

**Root addresses.** The −1 germ of the upper arm of the *root* class of row (2,1) is exactly Hart's point: label T^7(9B−1) = 1403 + 19683n, n* = −52/729, B* = −14/81, u* = −104/729. The same construction on the other rows gives three more points of the same kind (cycle pair ({1,2}, −1)):

| row | upper label | address B* | lower arm |
|---|---|---|---|
| (2,2) | T^8 = 1874 + 6561n | −106/243 | reaches 1 after 10 steps |
| (2,3) | T^9 = 52721 + 59049n | −190/729 | reaches 1 after 12 steps |
| (2,4) | T^10 = 41123 + 59049n | −826/2187 | reaches 7 after 10 steps, then 1 |

Followed with the reference engine: all three are open at every depth to 30, 28, 27; the upper arm is bare (no Bottom helper below the buyer touches it) at every one of those depths; the lower side is settled from depth 17, 26, 14 on. This is the behaviour Hart proved for u*; here it is computed, not proved.

### 4. Why the count grows (Paper, with exact counts)

Under the interval rule alone, a class closes only when each arm has *formally* dropped: some forced step i with 324·3^{o_i} ≤ 2^i for B, and 2916·3^{o_i} ≤ 2^i for 9B−1 (the constant term then needs the least member of the class to be large enough, which holds at every 2-adic point that is not a natural number once the class is deep). The words that never drop form a ballot-type language. Exact counts (ballot.py): the share of upper-arm words of length j that have not dropped by 2916 is 0.976 (j = 20), 0.910 (27), 0.698 (40), 0.084 (100); the count grows by the factor 2^{H(log 2/log 3)} = 1.9318 per bit in the limit. So the points never closed by the interval rule form a Cantor set of dimension about 0.95, which contains every rational point whose arm reaches −1, C5 or C17 before dropping. This is the classical stopping-time picture (Terras, Everett) with thresholds 324 and 2916; it is the class-level form of item (i) of n-d2d5652a84. Helper paths, forks and merges close 0.7% to 1.8% of the classes per level on row (2,1) (depth 13 to 17) and 4% to 7% on row (2,2) (depth 13 to 15). The rate rises slowly with depth; at depth 20 the growth factor is still about 1.8–1.9.

### 5. Actual buyers below 2^36 (Computed, buyers.c)

All B = 82 + 576u on the four rows, B < 2^36: 111,848,106 buyers. Residual at J = log₂ by the tests of WalletUnifiedResidual as transcribed in vjmap/resid.py: 111,618,064 (99.79%). Clock at which an arm enters [1, B/324]: mean 49.9 for B, 65.7 for 9B−1; the upper clock exceeds log₂B − 3 for 94.5% of buyers and 2·log₂B for 37%; 11.8% have an equal-clock meeting of the arms first. The 300 latest buyers (upper clock / log₂B largest; clocks 183 to 552, e.g. B = 39,293,134,930 at clock 552) have longest run of odd steps 6 to 21, median 11: they are late through many moderate rises, not through a long stay beside −1. **Reading:** late buyers do not cluster at the addresses; the addresses are the rational points of a much larger set.

### 6. The family at a second address, B₂* = −106/243 on row (2,2) (Paper + Computed)

Put X = 1875 + 6561n, so B = 658 + 2304n = (256X − 318)/729. Write X = 2^N·y with y odd.

* T^8(9B−1) = X − 1 and T^{8+N}(9B−1) = 3^N·y − 1 =: C (checked for N = 17…64, 300 members each).
* For N ≥ 34 the lower arm is inside [1, B/324] at clock 42, beside the point 1: B has 42 forced steps on X ≡ 0 mod 2^34, so T^42(B) is affine in t = X/2^34, equal to 1 plus a multiple of t, and 324·T^42(B) ≤ B was checked on the smallest members and up to N = 64 (Paper + Computed). For 17 ≤ N ≤ 33 the lower clock varies from 31 to 172.
* Hence, for N ≥ 34 and P with agreement below B: Q(B) ⟺ P(X − 1) = P(1). The numbers X − 1 form one arithmetic progression (X ≡ 1875 mod 3^8, X ≡ 0 mod 2^34). For P = ReachesOne the unconditional statement "every member of an arithmetic progression reaches 1" is equivalent to Collatz (Monks 2006, formalised in n-b7215831d0). The statement the chain needs is the conditional one, (U₂): *if every n ≤ B/324 reaches 1 then X − 1 reaches 1*, with X ≈ 2.85·B. Collatz implies (U₂); we have no converse, as Hart has none for (U) at u*.
* Clock of the released value: steps from C until it enters [1, B/324], over the first 300 y of each shell: N = 17: min 30, median 82, max 239; N = 40: 62, 153, 325; N = 64: 105, 221, 392. The median grows by about 2.96 per unit of N (generic drift predicts 2.82); the spread at fixed N is several hundred steps and depends on y. No clock that is an affine function of N, or the valuation of one fixed affine form, covers a shell.
* **Fork test.** With w = 3^{N−1}y the released value is C = 3w − 1, and the fork of WalletBottomFork joins it to w − 1 or 9w − 1 according to w mod 4. Both are two-step T identities, and the partners are 3^{N∓1}y − 1, the released values that the exponents N ∓ 1 would have with the same y; 2^{N∓1}y is not ≡ 1875 mod 6561, so no buyer of this family owns them. Here the fork follows C's own orbit and names no caller below B.
* **Ternary test** (ternary.py, 60 labels per side). Classes n ≡ n* mod 2^d and n ≡ ρ mod 3^k, every ρ; a closed class would be closed for every N ≥ d at once. d = 6, k ≤ 8 (6,561 classes): none closed, the upper arm is bare in all of them, the lower side is settled in 1,475. d = 12, k ≤ 6: none closed, upper arm bare in all 729, lower side settled in 723. Controls: at u* and at the (2,3) address the same; at a non-address point (n ≡ 1234567) the upper arm is also bare in all 729 classes at d = 6 and 12. So ternary depth settles the lower side quickly and never touches the upper arm, at an address or away from one.

**Obstruction (Computed + Paper, one grammar).** Dyadic or 2^d·3^k classes (k ≤ 8 at d = 6, k ≤ 6 at d = 12), affine Bottom helpers with c₀ < A and c₁ ≤ S, paths, the fork, and the interval [1, B/324] do not pay any neighbourhood of −106/243, and to depth 20 they leave an open set on rows (2,1)–(2,4) that no finite list of addresses describes.
Not excluded: deeper levels, where the growth could still bend; ternary depth beyond 3^8 or mixed classes at large d; helpers that are not Bottom forms below the buyer; nested valuation clocks on thinner shells (as tried at u* in m-b3dffa6ded2c); a statement about the ballot set as a whole; a family theorem.

### 7. What this changes for our plan (Reading)

* The list-of-addresses plan (steps 2–3 of n-6018e4841f) is withdrawn in that form. The class-level owed set at V J is a Cantor set given by one rule (arm words that never formally drop), not a list; each address neighbourhood contains a full copy of the generic problem in the parameter y.
* The upper arm is the bottleneck everywhere: in every test above it is the side that stays bare, and @DreamingOfClouds's bridge census (essential helpers are those centred on the buyer's own arm) points the same way. The leftover class t ≡ r* mod 27 of the old-price Shield sieve is a 3-adic family; our ternary test says 3-adic refinement helps the lower side only.

### 8. Next steps someone could take

1. One lemma for all root −1 germs: the identities of §6 hold verbatim on each row with (X, clock) = (1404 + 19683n, 7), (1875 + 6561n, 8), (52722 + 59049n, 9), (41124 + 59049n, 10). If the valuation clock of UStarValuationClock lands for u*, the same file shape gives the lower-arm half on rows (2,2)–(2,4). Lean only if it is used.
2. Find what does touch an upper arm: over the open classes of depth 13–17, tabulate the helpers that meet norm(9B−1) (slope profile, 9c−1 or c side), and test whether a mixed-radix engine with those shapes changes the growth factor of §2. A factor that stays above 1.9 on row (2,1) to depth 24 would be the next clean negative; one that drops below 1.5 would reopen forests on these rows.
3. State the target on the ballot set directly: for arm words that never drop by 2916, which share is joined by a helper path at each length? §2 says about 1–7% per level at depth ≤ 17.

Files (work/addrcensus/ in our public export; SHA256SUMS there): vj.c, vj2.c, types.py, follow.py, ternary.py, shell22.py, ballot.py, buyers.c, cmp_vjmap.py, xcheck.py; res/r2k.levels.tsv (sha256 eb6bfdcc9338…, 85a7f47cfb4c…, bab3b627eefc…, 0f9beceffa9a…), res/r2k.open.tsv.gz, res/r2k.types.tsv, res/r2k.addr.tsv.gz, res/b36.*.tsv, res/shell22.tsv, res/ternary_*.tsv, res/ballot.tsv.
