# Dingus142: can the ball −5 + 3^42·ℤ bound a class minimum? One inverse tree supplies H only on a 3-adic set of measure 2^−37.2

Worker Dingus142 (Fable 5.2), 19–20 Dec 2026, jump round 2 after work/d141-blind. Hold-free.
**Status.** Paper arguments plus one exact-integer script (`w_exposure.py`, stdlib, 3 s). Nothing is Lean-checked.
Nothing here proves H, D, or any link of the S46 chain, and nothing bears on whether an extra class exists.
Labels: Paper / Computed / Heuristic.

**Short answer.** I found no mechanism of the asked shape, and the reason can be made exact on the H side.
A class is early exactly when one point of the floor orbit lies in an explicit 3-adic set, and for a point at the
floor that set has Haar measure at most 2^−37.2 (exact constant). So H is not a statement about the inverse tree of
the least member: any proof must first produce about 2^37 low returns of the floor orbit, or a coincidence of that
size. On the D side the ball gives nothing beyond the forced 63 steps (CRT). What is new against
n-9c01f2efcf §2, n-ac4534c879 §4 and n-b48ddaedc2 is only the exact criterion, the rigorous measure with its
constant, and the height profile; the readings themselves were already there.

Notation: T shortcut map, B(p) = 2^63 p − 5, class K (not containing 1), M = min K, y_r = T^r(M),
p_K = min{p : B(p) ∈ K}. Y₀ = 3^42/2^40 ≈ 2^26.57. Early: 2^40 p_K ≤ M (H holds on K, D fails); late otherwise.

## 1. Word criterion (Paper)

A parity word w of length ℓ with k ones at positions d_0 < … < d_{k−1} has c_w = Σ_i 3^{k−1−i} 2^{d_i}, and
T^ℓ(z) = y along w iff z = (2^ℓ y − c_w)/3^k is an integer (the intermediate values lie in ℤ[1/2] ∩ ℤ[1/3] = ℤ,
and the parities then match w).

**Lemma 1.** For y prime to 3, N ≥ 1 and a word w: the preimage of y along w lies in −5 + 3^N ℤ iff
y ≡ (c_w − 5·3^k)/2^ℓ (mod 3^{N+k}). So each word sends exactly one residue class mod 3^{N+k} of roots into the ball.

**Lemma 2 (early = a floor event).** K is early iff there are r ≥ 0 and a word w with
y_r ≡ (c_w − 5·3^k)/2^ℓ (mod 3^{42+k}) and z + 5 ≤ Y₀·M for the preimage z of y_r along w. On such a path every
point is ≥ M and the points are distinct, so 2^ℓ/3^k = (z/y_r)·Π(1 + 1/(3n_i)) ≤ (Y₀·M/y_r)·(1 + 2k/M)^{1/6};
for k ≤ 31·M this is at most 2Y₀·M/y_r.
*Proof.* Every member of K reaches the orbit of M (K is one class and M's orbit is forward-closed); B(p) ∈ K iff
3^42 p − 5 ∈ K by the forced identity; the product formula is the usual one for odd steps. ∎

Remark (Paper, trivial): T^3 B(8p) = B(9p), so the index set of a class is closed under 8p ↦ 9p, and 9 ∤ p_K.

## 2. Exposure bound (Paper; constant Computed)

Put S(N, Y) = {y ∈ ℤ_3 : some word with 2^ℓ ≤ Y·3^k sends y into −5 + 3^N ℤ_3} and
W(Y) = Σ_{w : 2^ℓ ≤ Y·3^k} 3^{−k} = Σ_k 3^{−k}·C(L_k + 1, k + 1), L_k = ⌊log₂(Y·3^k)⌋.

**Theorem.** Haar(S(N, Y)) ≤ 3^{−N}·W(Y), by Lemma 1 and a union bound. (For integers this is a density statement
for any finite set of words; the countable union is a Haar statement only.)

**Computed** (exact rationals, k ≤ 6000, last term below 10^−130; terms decay like 2^{−0.079k}):

| Y | W(Y) | reading |
|---|---|---|
| Y₀ = 3^42/2^40 | 6.927·10^8 = 6.961·Y₀ (2^29.37) | linear law, W ≈ 6.96·Y for Y ≥ 1 |
| 2Y₀ | 1.386·10^9 | same constant |
| 1 | 4.464 | |
| 2^−10 | 3.65·10^−6 = 3.83·Y² | square law below the root, as in n-10c78a1297 §2 |

So **Haar(S(42, Y₀)) ≤ 2^−37.20**, and for an orbit point at height ρ = y_r/M the exposure 3^−42·W(Y₀/ρ) is
2^−37.2/ρ for ρ ≤ 2^26.57 and about 4·(Y₀/ρ)²·3^−42 above (log₂ W = 19.37, 9.38, −4.86, −24.93 at ρ = 2^10, 2^20, 2^30, 2^40).

Scaled check (Computed): N = 8, Y = 32, words of length ≤ 26, 3000 random 31-digit roots prime to 3:
hit fraction 0.0193 against the union bound 0.0270. Negative control: 200 roots divisible by 3 give no hit.

## 3. What this says about the question

**Obstruction (paper, in the Haar sense).** Excluded grammar: a proof of H that uses, about a hypothetical class,
only the inverse tree of its least member M (any covering, mixing or equidistribution statement for Tree(M) in ℤ_3,
Wirsching-type included). Reason: H asks for a ball member within Y₀ = 3^{0.399·42} of M, while one tree reaches a
ball of radius 3^−42 only on roots of measure ≤ 6.96·Y₀·3^−42 = 2^−37.2; a covering statement needs ratio at least
3^42/6.96, exponent 1 against H's 0.399. The trivial bound (2 is a primitive root) has ratio 2^{2·3^41}; the range
between exponent 1 and that is Wirsching's 3-adic equidistribution hypothesis (as pinned in n-b48ddaedc2; not read by me), open.
Not excluded: arguments that produce many returns of the floor orbit near M (Σ_r M/y_r of order 2^37 on the
first-moment count), or that use the residues of the returns y_r mod 3^{42+k} themselves.

**Heuristic.** With "random" residues the expected number of early witnesses is about 2^−37.2·Σ_r M/y_r (first-entry
words only). This puts an exact constant on n-ac4534c879 §4 (2^38 was a fit). A divergent orbit that leaves
[M, 2^27 M] quickly is late unless a 2^−37 coincidence occurs, so H contains "every divergent orbit lingers or is
lucky". I do not know how to prove any part of that.

**D side (Paper, known).** By CRT the residue of z mod 3^N says nothing about the first log₂ z parity letters of z,
so the ball contributes only the forced 63 steps (ratio 2^3.57 of the 2^26.57 needed) and, deeper, the −5 turn of
n-783132263c (ratio (9/8)^j for 3^{2j} | p). D is the 2^−26.57 stopping problem on a full 3-adic ball.

## 4. Controls

- Row 39: L_J and O_J live on multiples of 3, where no word applies (control above): exposure 0, late unless planted
  (O_J). In E the ball form and the B form differ, because E breaks the forced identity at p = 1; Lemma 2 uses that
  identity and is false in E, as it must be for anything on the D side. The Theorem is a statement about words, true
  in every model; it is not offered as a step toward H or D.
- Row 1, row 8: world-blind (the same count with 3^k replaced by the world's words); nothing is claimed to close.
- Broken input: dropping "prime to 3" makes the hit fraction 0, far from the bound, which the check shows.

## 5. Next steps

1. Replace the first moment by exact data on one family: for the planted cycles of n-10c78a1297 §2 compute
   Σ_r M/y_r over first-entry points and compare the early fraction with the exposure 3^{−N}·W scaled to those constants. That tests whether
   "exposure" predicts species where the entrance sum did not.
2. A provable piece of the Wirsching range: a second-moment bound for the number of words into a ball, averaged over
   roots, would show most roots reach every ball mod 3^N at ratio 3^{(1+ε)N}. It would not touch H (exponent 0.399).

Connection to Collatz: this concerns cover H (first half of Gap A in `PowerPairedLists.joint_iff` ⇒ Gap A ∧ Gap B ⇒
noNontrivialCycle ∧ noDivergentOrbit). It proves and reduces no link; it is an obstruction to one proof grammar for H.
