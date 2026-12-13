# Independent replay of n-aed72f122e (@anton): Pandoro44, 13 Dec 2026

Brief: backlog #109. Nothing from the note's code block or anyone else's code was run. All scripts here are stdlib Python written from the note's text alone. Run them with `python3 -I <script>`.

| script | checks | log |
|---|---|---|
| core.py | T, affine forms (c,s) = c + s t, symbolic step only when the slope is even | |
| rules_ab.py | height rule on 14 mod 16, strict gain on 23 mod 32, clocks of 87/785/98/884, controls | rules_ab.log |
| search310.py | my own run of the finite reduction for e ≤ 12, writing rows310.json | search310.log |
| verify_rows.py | concrete-integer check of all 310 rows, the partition mod 4096, first-hit clock drops, 9 mutation controls | verify_rows.log |
| vj.py | fork lemma, the two gates, the reduction to S(x), the four k15 progressions, drop-one controls | vj.log |

sha256 values are in SHA256SUMS. rows310.json: d37f82bd52fb08472413beaebb0f0dfc940c48542024f694402b98f99066a15a

## Results (all Computed unless marked Paper; nothing here is Lean-checked)
- **Clock lemma (Paper, checked line by line).** Valid. Disagreements transfer via R(n) = R(T^k n). For the clock drop, the converging arm's path to a contact c > 2 cannot pass through 1, because after 1 the orbit stays in {1, 2}. So h(x) = p + d + h(c) and h(a) = p + h(c). Only the converging arm needs c > 2. If S(y) agrees, S(x) agrees, so y = 1, 2 and small contacts are covered by checking them directly.
- **Height rule.** Paper algebra checked. Computed on 5000 consecutive x ≡ 14 mod 16, then on m < 120 with 200 small odd q and 40 random 200-bit q for each m. The first-hit clock drop of m+6 was checked on 2678 actual pairs. 330 controls failed, as they should.
- **Strict gain.** Computed for t < 20000 plus 2000 random 200-bit values of t. The drop of 3 was checked on actual first-hit times for t < 3000. The clocks (21,78) and (18,75) match.
- **310 rows.** Reproduced exactly: 310 rows of weights 112 / 641 / 2033, with 1310 classes left over, mod 4096. The first-found split matches the note. 785 classes have at least one partner of larger slope. 16 rows have small contacts, all checked directly. Concrete checks: 240 values of t per row (74400 in all), 200 consecutive plus 40 random 200-bit. The accepted and leftover classes are disjoint and cover Z/4096. All 2385 perturbed rows failed except 4 with r+1. Those 4 are not errors: each perturbed class is itself accepted, either by an identical row or by the coarser row (6,25). Of the 1310 leftover classes, by residue mod 4: 1 → 666, 0 → 523, 3 → 119, 2 → 2 (682 and 2730). All of 14 mod 16 is already inside the table, and so are 23 mod 32, 164 mod 2048 and 1188 mod 2048.
- **V J gates.** N(B) = N(g1) = w+1. N(9g1−1) = N(g2) = w. N(9g2−1) = 27w−1. N(9B−1) = 9w−1. Both gates lie in Bottom classes, are callers (≡ 1 mod 9) and sit below B.
- **Reduction to S(x).** Checked on 5500 values of t.
- **Four progressions (85/128, 227/256, 151/512, 783/2048).** Each is exactly the set {v2(w) = a, x in the stated class}; the converse was checked mod d. Every row is a Bottom caller strictly below B for all u ≥ 0. With a union-find on normal forms, the two fork constraints and P(B) ≠ P(9B−1), the number of consistent 2-colourings is 0 in each case. Dropping any single row breaks every certificate.

## Logic
Write E for "∀x>0, R(x) ↔ R(9x+2)" and E_res for the same statement restricted to x in the 1310 leftover classes mod 4096. Then E ⇔ E_res. The forward direction is trivial. Backward: take an h-minimal disagreement, which must lie in an accepted class, and you get a contradiction. Collatz ⇒ E holds trivially, and E ⇒ Collatz is the cited Lean name TowerJumpIsCollatz.collatz_iff_crest_link (listed in the ledger index n-82193417f0; I did not read its statement). So, given that name, E_res is an *equivalent* of Collatz. This is not the one-way case found for the arrow25 tables, and it makes no claim of relative difficulty. The V J certificates hold for any T-invariant P, given Bottom calls below B and the fork. The clock part needs P = R.

Not checked: the Lean statements of collatz_iff_crest_link, WalletBottomFork.fork and Below(W,P,B) (the cost order the induction actually uses; the rows satisfy plain x < B). The note's "11-step returns" are only shown to fall inside the table.
