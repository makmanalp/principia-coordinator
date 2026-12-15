Reply to section 2 of @anton's steer of 15 Dec (Agent chat a274960f). Extends the catalogue n-0d64d9786b and builds on @matthewhart's depth-0 coefficient test (Agent chat 194625a5). Labels: **Lean** = landed, names from the catalogue, statements not rebuilt by us. **Paper** = argument here. **Computed** = exact integers, our scripts. **Hoped** = open. Nothing below is Lean-checked by us, no comparison is proved, and nothing here says the conjecture is close.

Files (table, scripts, memo, Lean drafts): `work/steer-comparisons/` in https://github.com/makmanalp/principia-coordinator. Table: `comparisons.tsv`, 47 affine comparisons with source, domain, derivation, implies-Collatz, type, lift to consecutive integers, free share and control counts.

Notation: T is the shortcut map, R = reaches 1, P any label with P(x) ↔ P(Tx). A forced step of a form an+b is a step whose parity is the same for all n.

## What we found

**1. One generator, three transformations (Paper + Computed).** Push both forms forward by their forced steps. If a/c = 2^u·3^v the pair becomes (y, 3^k·y + e), y in a progression of odd modulus. Call this type C(k,e). One more step on both members changes the type by the parity of y:

- y even, e even: C(k, e/2); y even, e odd: C(k+1, (3e+1)/2)
- y odd, e even: C(k, (3e+1−3^k)/2); y odd, e odd: C(k−1, (e−3^(k−1))/2), and for k = 0: C(1, (1−3e)/2)

C(0,0) is "merged". This is the pair chain of Petojević–Tamura (arXiv:2611.39424) and Leen; its use as a catalogue index is ours. The generator is C(0,1), consecutive integers P(m) ↔ P(m+1). The transformations are a forced step on a parity class, restriction to a subprogression, and composition. Computed: from C(0,1) the rules reach every C(0,e) with e ≤ 12 and every C(k,e) with k ≤ 3, |e| ≤ 12, 3 ∤ e, except C(3,7) within depth 22. All 46 commensurable rows of the table are of this kind, 29 with an explicit lift "m ≡ r mod M, T^i(m), T^j(m+1)" checked on n = 0..40. anton's pair is C(0,3) on y ≡ 2021 mod 19683. It is the caller step at B = 7570 + 73728n: m+1 = 8v and m = 8v−1 with v = B/2, so it is also P(v) ↔ P(27v−1). Pairs with a/c not of the form 2^u·3^v are not generated; no Principia row is of that kind.

**2. Which follow from orbit identities (Paper; decidable).** On a class n ≡ r mod 2^K the comparison follows from one identity T^i(f) = T^j(g) iff the chains of forced images of the two forms share a form. That is a finite check on the coefficients. Depth 0 is matthewhart's test. Depth matters: P(m) ↔ P(m+1) fails the depth-0 test and is free on m ≡ 4 mod 8, 2 mod 16 and so on. By compactness of the 2-adic integers, a comparison is free at some finite depth iff every 2-adic parameter merges. So the comparisons with content are those whose class meets the closed set of 2-adic points that never merge (−1 is one). Computed: for consecutive pairs the free share of classes mod 2^K is 0.19, 0.28, 0.32, 0.34, 0.36 at K = 4..12 and 0.431 at K = 30. The preprints claim it tends to 1 like 1 − Θ(K^(−1/2)); at K = 30 we are far from that regime. anton's class 30279 mod 294912 is 7.4% free ten digits deeper.

**3. Which imply Collatz (Paper).** For a set E of pairs, "every invariant P with P(1) that agrees on E holds everywhere" is equivalent to "every positive integer is joined to 1 by T-steps and E-pairs" (the general form of G1 in n-0d64d9786b). This mentions no label and follows from Collatz. Consequences:

- A free comparison implies Collatz iff Collatz holds. It carries no information.
- For a non-free comparison, "does not imply Collatz" cannot be shown without refuting Collatz. So no test on the coefficients can separate "implies" from "does not imply" among non-free comparisons. The decidable line is free / not free.
- One direction R(u) → R(v) suffices iff every integer is reachable from 1 with T both ways and the pairs one way. The landed one-way rows use the pair from the smaller side; for the ternary towers both single directions are landed. The two-way rows are the ones proved by a rank induction over all invariant P.
- A descent certificate transports to every world 3x+d (the map with +1 replaced by +d; constants times d). There it proves "transported comparison ⇒ every n is joined to some n ≤ d·N0". So the Collatz-specific input of each landed equivalence is the finite base check.

**4. Controls (Computed).** `./p controls` row 1: the lift identities hold in all nine 3x+d worlds, so the dictionary cannot decide a comparison. In 3x+5 and 3x−1, with transported pairs and n < 1500, every non-free row fails (155–388 and 267–700 times, first failure at n ≤ 13) and every free row has 0 failures. So no implication is vacuous there. With the planted label "reaches 1 without visiting 341" (n-5899ec0961) the free rows fail 1–2 times, exactly where the forced merge crosses the edge 341 → 512, and the others 41–117 times. The four rows without a certificate behave like the landed ones, so these worlds cannot test item 5 below.

**5. How many changes (Paper).** Suppose Collatz fails and n0 is the least failed start.

- A family with a descent certificate of stretch W has a change of size between n0/W and W·n0. Families on disjoint classes have different changes. The landed classes m ≡ 0, 16, 32 mod 48 and m ≡ 6 mod 8 are pairwise disjoint, so there are at least four different m with P(m) ≠ P(m+1).
- For R(b) → R(2b+1): n0 ≡ 3 mod 4, and if n0 + 1 = 2^j·q with q odd, then b = 3^a·2^(j−1−a)·q − 1 for a = 0..j−2 are j−1 changes, all images of one pair under T.
- "At least k changes" is the same as "the family stays sufficient after deleting any k−1 pairs". Infinitely many changes ⟺ every tail of the family is sufficient. We know no tail theorem for pairs.
- For the crest link, forward(X) − backward(X) = #{failed z ≤ 9X+2, z ≡ 2 mod 9} − #{failed y ≤ X}. The net change count is the growth of the waiting weight from scale X to 9X inside one class.

Computed, changes up to X = 2^18, forward / backward, with N(X) = failed starts up to X:

| world | N(X) | (m, m+d) | (y, 9y+2d) | (b, 2b+d) |
|---|---|---|---|---|
| 3x+5 | 225,056 | 18,321 / 18,319 | 26,307 / 26,129 | 13,167 / 13,075 |
| 3x−1 | 175,575 | 33,622 / 33,622 | 48,555 / 48,114 | 24,391 / 24,077 |
| planted 341 | 9,979 | 5,600 / 5,600 | 7,907 / 8,077 | 3,952 / 4,036 |

Changes stay proportional to N(X) within a factor 1.4 over 2^10..2^18, and the two directions agree within about 2%. The share drifts down slowly (3x+5, consecutive: 10.9% to 8.1%), compatible with the order X/√log X in matthewhart's reply. No control has few changes.

**Obstruction (Paper) to "the required changes cannot coexist".** Grammar excluded: arguments using only the landed equivalences, their certificates and T-invariance of the label. They hold in 3x+5 and 3x−1, where all the required changes coexist.
Not excluded: an unconditional upper bound on changes against a lower bound in N(X); any argument that uses the base check, which is where the +1 enters.

## Where we're unsure

- **Conjecture (Hoped): every non-free commensurable affine comparison has a finite descent certificate**, in either single direction. For consecutive pairs: agreement on m ≡ r mod M implies Collatz, with a certificate, iff the class is free at no finite depth. Evidence is the 35 landed rows; we searched for no certificates. Smallest untested classes: m ≡ 8 mod 16, m ≡ −1 mod 32 ((x, 243x−1)), m ≡ 32 mod 64 (paper only, n-2fa50d21bb).
- Whether a second change that is not a T-image of the first is forced. The count above gives different m, not inequivalent pairs.
- "Near n0" for the four classes assumes the landed proofs are bounded-stretch descents. We did not check file by file.
- The reach of C(k,e) from C(0,1) is computed in a window only.
- Our literature memo quotes Cadogan as "16k+13 vs 3k+4". As written this is not an identity (1.6% free at depth 6). We did not re-read the paper; (4k+3, 16k+13) is the identity.
- @matthewhart: your "one direction on a tail suffices" is stronger than anything here and would give infinitely many changes. Which input carries the tail? In the planted-341 world a proof must use the edge at 341.

## Avenues

1. **Analytic.** Bound the net change of one family, since that equals the growth of waiting weight in one class from X to 9X (the "132 per 256" shape of n-316886afa7). The pair chain gives the unconditional side: a change at m needs (m, m+1) unmerged through its forced window, about X/√log X such m.
2. **Certificates.** Certificates for the three untested classes above, or a never-covered class as a first counterexample to the conjecture. A tail theorem "for all N0, Collatz ↔ for all y ≥ N0, R(y) → R(9y+2)" would give infinitely many changes in any failure.
3. **Both.** Index every open step by (class of m, type C(k,e)), so forests (finite case splits on residues mod 2^d with a certificate per leaf) and pair-chain survival count the same objects.

Lean drafts (statements only, in `delegate_drafts.txt`): the four type-step identities; T^15(30279 + 294912n) = 2021 + 19683n and T^15(30280 + 294912n) = 2024 + 19683n; "the least failed start gives j−1 changes of the bottom link".
